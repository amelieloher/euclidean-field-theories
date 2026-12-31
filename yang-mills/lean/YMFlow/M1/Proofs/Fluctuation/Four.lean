module

public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.SpecificLimits.Normed
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Aliases
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Torus.Torus11

/-!
# Fourier transforms of absolutely summable fields (helper of Fluctuation)

Linearity, unit fields, gradients, periodicity in `k`, the character sums over the centred cube and
the decimation identity `Σ_y a(by+d)e^{-ik·y} = b⁻⁴ Σ_z â(k_z) e^{ik_z·d}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- An absolutely summable field. -/
def L1 (A : Field ℤ ℝ) : Prop := Summable fun e => |A e|

theorem L1.slice {A : Field ℤ ℝ} (hA : L1 A) (i : Dir) : Summable fun x : Pt ℤ => |A (x, i)| :=
  hA.comp_injective (i := fun x : Pt ℤ => ((x, i) : Link ℤ)) fun _ _ h => (Prod.ext_iff.1 h).1

theorem norm_fterm (A : Field ℤ ℝ) (k : Dir → ℝ) (x : Pt ℤ) (i : Dir) :
    ‖(A (x, i) : ℂ) * star (ewave k x)‖ = |A (x, i)| := by
  simp [norm_ewave]

theorem L1.summable_fterm {A : Field ℤ ℝ} (hA : L1 A) (k : Dir → ℝ) (i : Dir) :
    Summable fun x : Pt ℤ => (A (x, i) : ℂ) * star (ewave k x) :=
  Summable.of_norm ((hA.slice i).congr fun x => (norm_fterm A k x i).symm)

theorem L1.add {A B : Field ℤ ℝ} (hA : L1 A) (hB : L1 B) : L1 (A + B) :=
  (Summable.add hA hB).of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => abs_add_le _ _

theorem L1.sub {A B : Field ℤ ℝ} (hA : L1 A) (hB : L1 B) : L1 (A - B) :=
  (Summable.add hA hB).of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => abs_sub _ _

theorem fourier_add {A B : Field ℤ ℝ} (hA : L1 A) (hB : L1 B) (k : Dir → ℝ) :
    fourierField (A + B) k = fourierField A k + fourierField B k := by
  funext i
  simp only [fourierField, Pi.add_apply, Complex.ofReal_add, add_mul]
  exact (hA.summable_fterm k i).tsum_add (hB.summable_fterm k i)

theorem fourier_unit (x0 : Pt ℤ) (i0 : Dir) (k : Dir → ℝ) :
    fourierField (unitField (x0, i0)) k = Pi.single i0 (star (ewave k x0)) := by
  funext i
  unfold fourierField
  by_cases hi : i = i0
  · subst hi
    rw [tsum_eq_single x0]
    · simp [unitField_apply]
    · intro x hx
      simp [unitField_apply, hx]
  · rw [Pi.single_apply, if_neg hi]
    exact (tsum_congr fun x => by simp [unitField_apply, hi]).trans tsum_zero

theorem fourier_unit0 (i0 : Dir) (k : Dir → ℝ) :
    fourierField (unitField ((0 : Pt ℤ), i0)) k = Pi.single i0 1 := by
  rw [fourier_unit, Lib.OneStep.ewave_zero, star_one]

/-! ## Gradients -/

/-- The transform of a function of the points. -/
def fourierPt (φ : Pt ℤ → ℝ) (k : Dir → ℝ) : ℂ := ∑' x, (φ x : ℂ) * star (ewave k x)

theorem fourier_grad (φ : Pt ℤ → ℝ) (hφ : Summable fun x => |φ x|) (k : Dir → ℝ) (i : Dir) :
    fourierField (grad φ) k i = hvec k i * fourierPt φ k := by
  have hs : Summable fun x : Pt ℤ => (φ x : ℂ) * star (ewave k x) :=
    Summable.of_norm (hφ.congr fun x => by simp [norm_ewave])
  have h1 : ∀ x : Pt ℤ, ((grad φ (x, i) : ℝ) : ℂ) * star (ewave k x) =
      (φ (x + unit i) : ℂ) * star (ewave k x) - (φ x : ℂ) * star (ewave k x) := fun x => by
    simp only [grad, Link.tgt]; push_cast; ring
  have hs' : Summable fun x : Pt ℤ => (φ (x + unit i) : ℂ) * star (ewave k x) := by
    refine Summable.of_norm ?_
    have := (hφ.comp_injective (add_left_injective (unit i)))
    exact this.congr fun x => by simp [norm_ewave]
  unfold fourierField
  simp_rw [h1]
  rw [hs'.tsum_sub hs]
  have h2 : ∑' x : Pt ℤ, (φ (x + unit i) : ℂ) * star (ewave k x) =
      ewave k (unit i) * fourierPt φ k := by
    unfold fourierPt
    rw [← tsum_mul_left, ← (Equiv.subRight (unit i)).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [sub_eq_add_neg, ewave_add, star_mul', Lib.SUChart.star_ewave k (-unit i), neg_neg]
    ring
  rw [h2, ← fourierPt, Lib.Torus.ewave_unit]
  simp only [hvec]
  ring

/-! ## Periodicity -/

theorem fourier_add_int (g : Field ℤ ℝ) (k : Dir → ℝ) (n : Pt ℤ) :
    fourierField g (k + fun α => 2 * Real.pi * (n α : ℝ)) = fourierField g k := by
  funext i
  unfold fourierField
  simp_rw [Lib.Haar.ewave_add_int]

/-! ## Character sums over the centred cube -/

theorem exp_frac_pow (b : ℕ) (m n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((n * m : ℤ) : ℂ) / b) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / b) ^ n := by
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem card_Icc_odd {b : ℕ} (hb : Odd b) :
    (Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2)).card = b := by
  obtain ⟨c, rfl⟩ := hb
  rw [Int.card_Icc]
  have : (((2 * c + 1 : ℕ) : ℤ) - 1) / 2 = c := by push_cast; omega
  rw [this]
  omega

theorem Icc_odd_eq_map {b : ℕ} (hb : Odd b) :
    Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2) =
      (Finset.range b).map ⟨fun t : ℕ => (t : ℤ) - ((b : ℤ) - 1) / 2,
        fun s t h => by simpa using h⟩ := by
  obtain ⟨c, rfl⟩ := hb
  have hc : (((2 * c + 1 : ℕ) : ℤ) - 1) / 2 = c := by push_cast; omega
  ext n
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, hc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(n + c).toNat, by omega, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    omega

/-- The one dimensional character sum: `Σ_{|n| ≤ (b-1)/2} e^{2πinm/b} = b[b ∣ m]`. -/
theorem char_sum_one {b : ℕ} (hb : Odd b) (m : ℤ) :
    ∑ n ∈ Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((n * m : ℤ) : ℂ) / b) =
      if (b : ℤ) ∣ m then (b : ℂ) else 0 := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  simp_rw [exp_frac_pow]
  set ω := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / b) with hω
  split_ifs with hm
  · obtain ⟨m', rfl⟩ := hm
    have h1 : ω = 1 := by
      rw [hω]
      have : 2 * Real.pi * Complex.I * (((b : ℤ) * m' : ℤ) : ℂ) / b = m' * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [h1, one_zpow, Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_odd hb]
  · have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hω1 : ω ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      apply hm
      refine ⟨n, ?_⟩
      have : (m : ℂ) = b * n := by
        have h2 : 2 * Real.pi * Complex.I * ((m : ℂ) / b) = 2 * Real.pi * Complex.I * n := by
          rw [← mul_div_assoc, hn]; ring
        have h3 := mul_left_cancel₀ hpi h2
        field_simp at h3
        rw [h3]
      exact_mod_cast this
    have hωb : ω ^ b = 1 := by
      rw [hω, ← Complex.exp_nat_mul]
      have : (b : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / b) = m * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [Icc_odd_eq_map hb, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h4 : ∀ t ∈ Finset.range b, ω ^ ((t : ℤ) - ((b : ℤ) - 1) / 2) =
        ω ^ (-(((b : ℤ) - 1) / 2)) * ω ^ t := fun t _ => by
      rw [sub_eq_add_neg, zpow_add₀ hω0, zpow_natCast, mul_comm]
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum]
    have h5 : (∑ t ∈ Finset.range b, ω ^ t) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hωb, sub_self]
    rw [(mul_eq_zero.1 h5).resolve_right (sub_ne_zero.2 hω1), mul_zero]

theorem fac_fineMom {b : ℕ} (hb : Odd b) (k : Dir → ℝ) (z m : Pt ℤ) (α : Dir) :
    Complex.exp (Complex.I * ((m α : ℤ) : ℂ) * ((fineMom b 1 k z α : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (m α : ℂ) * (k α : ℂ) / b) *
        Complex.exp (2 * Real.pi * Complex.I * ((z α * m α : ℤ) : ℂ) / b) := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  rw [← Complex.exp_add]
  congr 1
  simp only [fineMom, pow_one]
  push_cast
  field_simp

/-- The character sum of the fine momenta: `Σ_z e^{ik_z·m} = b⁴[b ∣ m] e^{ik·m/b}`. -/
theorem char_sum_cube {b : ℕ} (hb : Odd b) (k : Dir → ℝ) (m : Pt ℤ) :
    ∑ z ∈ centredCube b, ewave (fineMom b 1 k z) m =
      if ∀ α, (b : ℤ) ∣ m α then (b : ℂ) ^ 4 * ewave k (fun α => m α / (b : ℤ)) else 0 := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  simp_rw [Lib.Haar.ewave_eq_prod, fac_fineMom hb]
  rw [centredCube, ← Finset.prod_univ_sum (t := fun _ : Dir => Finset.Icc (-(((b : ℤ) - 1) / 2))
    (((b : ℤ) - 1) / 2)) (f := fun α n => Complex.exp (Complex.I * (m α : ℂ) * (k α : ℂ) / b) *
      Complex.exp (2 * Real.pi * Complex.I * ((n * m α : ℤ) : ℂ) / b))]
  simp_rw [← Finset.mul_sum, char_sum_one hb]
  split_ifs with hm
  · rw [Finset.prod_mul_distrib]
    have h1 : ∀ α ∈ Finset.univ, (if (b : ℤ) ∣ m α then (b : ℂ) else 0) = b := fun α _ => if_pos (hm α)
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun α _ => ?_
    congr 1
    obtain ⟨m', hm'⟩ := hm α
    rw [hm', Int.mul_ediv_cancel_left _ (by exact_mod_cast hb.pos.ne')]
    push_cast
    field_simp
  · push Not at hm
    obtain ⟨α, hα⟩ := hm
    exact Finset.prod_eq_zero (Finset.mem_univ α) (by rw [if_neg hα, mul_zero])

/-- Decimation: `Σ_y a(by+d) e^{-ik·y} = b⁻⁴ Σ_z â(k_z) e^{ik_z·d}`. -/
theorem decim {b : ℕ} (hb : Odd b) (a : Pt ℤ → ℝ) (ha : Summable fun x => |a x|) (d : Pt ℤ)
    (k : Dir → ℝ) :
    ∑' y, (a (coarseZ b y + d) : ℂ) * star (ewave k y) =
      ((b : ℂ) ^ 4)⁻¹ * ∑ z ∈ centredCube b,
        fourierPt a (fineMom b 1 k z) * ewave (fineMom b 1 k z) d := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  have e1 : ∀ q : Dir → ℝ, fourierPt a q * ewave q d = ∑' x, (a x : ℂ) * ewave q (d - x) := by
    intro q
    unfold fourierPt
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [Lib.SUChart.star_ewave, mul_assoc, ← ewave_add, sub_eq_add_neg, add_comm (-x)]
  simp_rw [e1]
  have hs : ∀ z ∈ centredCube b, Summable fun x : Pt ℤ => (a x : ℂ) * ewave (fineMom b 1 k z) (d - x) :=
    fun z _ => Summable.of_norm (ha.congr fun x => by simp [norm_ewave])
  rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
  let F : Pt ℤ → ℂ := fun x =>
    if ∀ α, (b : ℤ) ∣ (d - x) α then (a x : ℂ) * ewave k (fun α => (d - x) α / (b : ℤ)) else 0
  have e2 : ∀ x : Pt ℤ, ((b : ℂ) ^ 4)⁻¹ * ∑ z ∈ centredCube b,
      (a x : ℂ) * ewave (fineMom b 1 k z) (d - x) = F x := by
    intro x
    rw [← Finset.mul_sum, char_sum_cube hb]
    simp only [F]
    split_ifs
    · field_simp
    · simp
  simp_rw [e2]
  have hinj : Function.Injective fun y : Pt ℤ => coarseZ b y + d := by
    intro y y' h
    funext α
    have := congrFun h α
    simp only [coarseZ, Pi.add_apply, add_left_inj] at this
    exact mul_left_cancel₀ hbz this
  refine Eq.trans ?_ (hinj.tsum_eq (f := F) ?_)
  · refine tsum_congr fun y => ?_
    have h1 : ∀ α, (b : ℤ) ∣ (d - (coarseZ b y + d)) α := fun α =>
      ⟨-y α, by simp [coarseZ]⟩
    simp only [F]
    rw [if_pos h1]
    congr 1
    rw [Lib.SUChart.star_ewave]
    congr 1
    funext α
    simp only [coarseZ, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_add_cancel_right]
    rw [← mul_neg, Int.mul_ediv_cancel_left _ hbz]
  · intro x hx
    have h1 : ∀ α, (b : ℤ) ∣ (d - x) α := by
      by_contra h
      exact hx (by simp only [F]; rw [if_neg h])
    refine ⟨fun α => -((d - x) α / (b : ℤ)), ?_⟩
    funext α
    simp only [coarseZ, Pi.add_apply]
    rw [mul_neg, Int.mul_ediv_cancel' (h1 α)]
    simp

end YMFlow.M1.Fluctuation
