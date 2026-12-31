module

public import SigmaModel.Statements.Mob.Radial
public import Mathlib.Analysis.Calculus.Taylor
public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Spin.WeakDivergence.Moments
import Mathlib.Tactic.Linarith

/-!
# Radial polynomial approximation
L5186–L5191. A Taylor polynomial for the scalar radial multiplier, with a
pointwise remainder controlled by the length error and polynomial growth.
-/

public section

namespace SigmaModel.MobRadialReduction

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Near the unit sphere, the radial test admits Taylor approximation in the squared norm. -/
theorem radial_taylor {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (h : MobRadialTest Ψ ψ) (r : ℕ) :
    ∃ (c : ℕ → ℝ) (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ x : Amb n, |‖x‖ ^ 2 - 1| ≤ δ →
        ‖Ψ x - (∑ j ∈ Finset.range (r + 1), c j * (‖x‖ ^ 2 - 1) ^ j) • x‖
          ≤ C * |‖x‖ ^ 2 - 1| ^ (r + 1) * ‖x‖ := by
  obtain ⟨_, _, D, hD, hs, he⟩ := h
  let δ := D / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsub : Icc (1 - δ) (1 + δ) ⊆ Ioo (1 - D) (1 + D) := by
    intro x hx
    constructor <;> dsimp [δ] at hx ⊢ <;> linarith [hx.1, hx.2]
  have hc : ContDiffOn ℝ (r + 1 : ℕ) ψ (Icc (1 - δ) (1 + δ)) :=
    (hs.of_le (by simp)).mono hsub
  have hcont : ContinuousOn (iteratedDerivWithin (r+1) ψ (Icc (1-δ) (1+δ)))
      (Icc (1-δ) (1+δ)) :=
    hc.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let c := fun j => (j.factorial : ℝ)⁻¹ *
    iteratedDerivWithin j ψ (Icc (1-δ) (1+δ)) 1
  refine ⟨c, δ, max 0 C, hδ, le_max_left _ _, fun x hx => ?_⟩
  let t := ‖x‖ ^ 2
  have ht : t ∈ Icc (1-δ) (1+δ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    constructor <;> dsimp [t] <;> linarith
  have h1 : (1:ℝ) ∈ Icc (1-δ) (1+δ) := ⟨by linarith, by linarith⟩
  have hΨ := he x (hx.trans_lt (by dsimp [δ]; linarith))
  rw [hΨ, ← sub_smul, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  change |ψ t - ∑ j ∈ Finset.range (r+1), c j * (t-1)^j| ≤ _
  have hI : uIcc (1 : ℝ) t ⊆ Icc (1-δ) (1+δ) := by
    rcases le_total (1:ℝ) t with h | h
    · rw [uIcc_of_le h]
      exact Icc_subset_Icc h1.1 ht.2
    · rw [uIcc_comm, uIcc_of_le h]
      exact Icc_subset_Icc ht.1 h1.2
  by_cases hne : (1 : ℝ) = t
  · rw [← hne, sub_self]
    have hsum : (∑ j ∈ Finset.range (r+1), c j * (0:ℝ)^j) = ψ 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [c]
      · intro j _ hj
        simp [zero_pow hj]
      · simp
    rw [hsum, sub_self, abs_zero]
    positivity
  have hct : ContDiffOn ℝ (r + 1 : ℕ) ψ (uIcc 1 t) := hc.mono hI
  obtain ⟨z, hz, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hct
  have hz' : z ∈ Icc (1-δ) (1+δ) := hI (uIoo_subset_uIcc_self hz)
  have hdiff (j : ℕ) (y : ℝ) (hy : y ∈ Icc (1-δ) (1+δ)) :
      ContDiffAt ℝ j ψ y :=
    (hs.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds (hsub hy))
  have hd (j : ℕ) :
      iteratedDerivWithin j ψ (uIcc 1 t) 1 =
        iteratedDerivWithin j ψ (Icc (1-δ) (1+δ)) 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hdiff j 1 h1) left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hdiff j 1 h1) h1]
  rw [taylor_within_apply] at heq
  simp only [smul_eq_mul] at heq
  have hsum : (∑ j ∈ Finset.range (r+1),
       ((j.factorial : ℝ)⁻¹ * (t-1)^j) * iteratedDerivWithin j ψ (uIcc 1 t) 1) =
       ∑ j ∈ Finset.range (r+1), c j * (t-1)^j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hd j]
    dsimp [c]
    ring
  rw [hsum] at heq
  rw [heq, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (show 0 ≤ ((r+1).factorial : ℝ) by positivity)]
  have hbound := (hC z hz').trans (le_max_right 0 C)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hdiff (r+1) z hz') hz', Real.norm_eq_abs] at hbound
  exact (div_le_self (by positivity)
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (r+1)))).trans
    (mul_le_mul_of_nonneg_right hbound (by positivity))

/-- The Taylor approximation with polynomial growth of the remainder away from the sphere. -/
theorem radial_polynomial {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (h : MobRadialTest Ψ ψ) (r : ℕ) :
    ∃ (c : ℕ → ℝ) (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ x : Amb n,
        ‖Ψ x - (∑ j ∈ Finset.range (r+1), c j * (‖x‖^2-1)^j) • x‖ ≤
          C * |‖x‖-1|^(r+1) * (1+‖x‖)^d := by
  obtain ⟨c, δ, C, hδ, hC, hnear⟩ := radial_taylor h r
  obtain ⟨K, hK, d, hgrowth⟩ := h.2.1
  let A := ∑ j ∈ Finset.range (r+1), |c j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  let e := max d (2*r+1)
  refine ⟨c, max C ((K+A) / δ^(r+1)), e+r+1, le_trans hC (le_max_left _ _), ?_⟩
  intro x
  let t := ‖x‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht1 : 1 ≤ 1+t := by linarith
  have hfac : |t^2-1| = |t-1| * (1+t) := by
    rw [show t^2-1 = (t-1)*(1+t) by ring, abs_mul, abs_of_nonneg (show 0 ≤ 1+t by linarith)]
  change ‖Ψ x - (∑ j ∈ Finset.range (r+1), c j * (t^2-1)^j) • x‖ ≤ _
  by_cases hx : |t^2-1| ≤ δ
  · calc
      _ ≤ C * |t^2-1| ^(r+1)*t := hnear x hx
      _ = C * |t-1| ^(r+1) * ((1+t)^(r+1)*t) := by rw [hfac, mul_pow]; ring
      _ ≤ _ := by
        change C * |t-1|^(r+1) * ((1+t)^(r+1)*t) ≤
          max C ((K+A)/δ^(r+1)) * |t-1|^(r+1) * (1+t)^(e+r+1)
        gcongr
        · exact le_max_left _ _
        calc
          (1+t)^(r+1)*t ≤ (1+t)^(r+1)*(1+t)^e := by
            gcongr
            calc
              t ≤ 1+t := by linarith
              _ = (1+t)^1 := (pow_one _).symm
              _ ≤ _ := pow_le_pow_right₀ ht1 (by dsimp [e]; omega)
          _ = (1+t)^(e+r+1) := by rw [← pow_add]; congr 1; omega
  have habs : |t^2-1| ≤ (1+t)^2 := by
    rw [hfac, pow_two]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htaylor :
      |∑ j ∈ Finset.range (r+1), c j * (t^2-1)^j| ≤ A * (1+t)^(2*r) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul, abs_pow]
    gcongr
    calc
      |t^2-1| ^j ≤ ((1+t)^2)^j := pow_le_pow_left₀ (abs_nonneg _) habs _
      _ = (1+t)^(2*j) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ ht1 (by have := Finset.mem_range.mp hj; omega)
  have hpoly :
      ‖(∑ j ∈ Finset.range (r+1), c j * (t^2-1)^j) • x‖ ≤ A*(1+t)^e := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (A*(1+t)^(2*r))*(1+t) := by gcongr; linarith
      _ = A*(1+t)^(2*r+1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hbig : ‖Ψ x - (∑ j ∈ Finset.range (r+1), c j * (t^2-1)^j) • x‖ ≤
      (K+A)*(1+t)^e := by
    calc
      _ ≤ ‖Ψ x‖ + ‖(∑ j ∈ Finset.range (r+1), c j * (t^2-1)^j) • x‖ :=
        norm_sub_le _ _
      _ ≤ K*(1+t)^e + A*(1+t)^e := by
        gcongr
        exact (hgrowth x).trans (by gcongr; exact le_max_left _ _)
      _ = _ := by ring
  have hδpow : δ^(r+1) ≤ |t-1| ^(r+1)*(1+t)^(r+1) := by
    rw [← mul_pow, ← hfac]
    exact pow_le_pow_left₀ hδ.le (le_of_not_ge hx) _
  calc
    _ ≤ (K+A)*(1+t)^e := hbig
    _ = ((K+A)/δ^(r+1)) * (δ^(r+1) * (1+t)^e) := by
      field_simp
    _ ≤ ((K+A)/δ^(r+1)) * (|t-1| ^(r+1)*(1+t)^(r+1)*(1+t)^e) := by
      gcongr
    _ = ((K+A)/δ^(r+1))*|t-1| ^(r+1)*(1+t)^(e+r+1) := by
      rw [show e+r+1 = (r+1)+e by omega, pow_add]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The remainder may be bounded by two powers of the length error alone. -/
theorem radial_polynomial_length {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (h : MobRadialTest Ψ ψ) (r : ℕ) :
    ∃ (c : ℕ → ℝ) (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ x : Amb n,
        ‖Ψ x - (∑ j ∈ Finset.range (r+1), c j * (‖x‖^2-1)^j) • x‖ ≤
          C * (|‖x‖-1| ^(r+1) + |‖x‖-1| ^(r+1+d)) := by
  obtain ⟨c, C, d, hC, hP⟩ := radial_polynomial h r
  refine ⟨c, C*3^d, d, by positivity, fun x => (hP x).trans ?_⟩
  let u := |‖x‖-1|
  have hu : 0 ≤ u := abs_nonneg _
  have hx : ‖x‖ ≤ 1+u := by
    dsimp [u]
    linarith [le_abs_self (‖x‖-1)]
  change C*u^(r+1)*(1+‖x‖)^d ≤ _
  change _ ≤ C*3^d*(u^(r+1)+u^(r+1+d))
  by_cases h : u ≤ 1
  · have h₁ : (1+‖x‖)^d ≤ 3^d :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ C*u^(r+1)*3^d := by gcongr
      _ = C*3^d*u^(r+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (pow_nonneg hu _)) (by positivity)
  · have h₁ : (1+‖x‖)^d ≤ (3*u)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge h]) _
    calc
      _ ≤ C*u^(r+1)*(3*u)^d := by gcongr
      _ = C*3^d*u^(r+1+d) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (pow_nonneg hu _)) (by positivity)

/-- The length error at a higher moment controls its integer power at the desired moment. -/
theorem length_power {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0} {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) {d : ℕ} (hd : 0 < d)
    (h : SpinLpLe μ (p*d) f C) :
    SpinLpLe μ p (fun x => |f x|^d) (C^d) := by
  have he : eLpNorm (fun x => |f x|^d) (p : ℝ≥0∞) μ =
      eLpNorm f ((p*d : ℝ≥0) : ℝ≥0∞) μ ^ (d : ℝ) := by
    simp only [← Real.rpow_natCast, ← Real.norm_eq_abs]
    rw [eLpNorm_norm_rpow f h.1.aestronglyMeasurable (by exact_mod_cast hd)]
    push_cast
    simp
  refine ⟨?_, ?_⟩
  · change StronglyMeasurable ((fun x => |f x|)^d)
    simpa only [Real.norm_eq_abs] using h.1.norm.pow d
  · rw [he, ← Real.rpow_natCast C d,
      ← ENNReal.ofReal_rpow_of_nonneg hC (by positivity)]
    exact ENNReal.rpow_le_rpow h.2 (by positivity)

/-- L5188–L5191, the Taylor approximation before the local predictions. -/
theorem radial_polynomial_lp {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (h : MobRadialTest Ψ ψ) (r : ℕ) :
    ∃ (c : ℕ → ℝ) (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0), 1 ≤ p →
        ∀ f : Ω → Amb n, StronglyMeasurable f →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        SpinLpLe μ (p*(r+1)) (fun x => ‖f x‖-1) a →
        SpinLpLe μ (p*(r+1+d)) (fun x => ‖f x‖-1) a →
        SpinLpLe μ p
          (fun x => Ψ (f x) -
            (∑ j ∈ Finset.range (r+1), c j * (‖f x‖^2-1)^j) • f x) (C*a^(r+1)) := by
  obtain ⟨c, C, d, hC, hpoint⟩ := radial_polynomial_length h r
  refine ⟨c, 2*C, d, by positivity, ?_⟩
  intro Ω _ μ p hp f hf a ha ha1 h₁ h₂
  have h₁' := length_power ha (d := r+1) (by omega) (by simpa using h₁)
  have h₂' := length_power ha (d := r+1+d) (by omega) (by simpa using h₂)
  have hs : SpinLpLe μ p (fun x => |‖f x‖-1|^(r+1) + |‖f x‖-1|^(r+1+d))
      (a^(r+1)+a^(r+1+d)) :=
    ⟨h₁'.1.add h₂'.1, by
      refine (eLpNorm_add_le (by exact_mod_cast hp : (1:ℝ≥0∞) ≤ p)).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add h₁'.2 h₂'.2⟩
  have hs' : SpinLpLe μ p (fun x => C*(|‖f x‖-1|^(r+1) + |‖f x‖-1|^(r+1+d)))
      (C*(a^(r+1)+a^(r+1+d))) := by
    refine ⟨hs.1.const_mul _, ?_⟩
    change eLpNorm (C • (fun x => |‖f x‖-1|^(r+1) + |‖f x‖-1|^(r+1+d)))
      (p : ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hC, ENNReal.ofReal_mul hC]
    exact mul_le_mul_right hs.2 _
  have hmeas : StronglyMeasurable (fun x => Ψ (f x) -
            (∑ j ∈ Finset.range (r+1), c j * (‖f x‖^2-1)^j) • f x) := by
    apply StronglyMeasurable.sub
    · exact (h.1.comp hf.measurable).stronglyMeasurable
    · fun_prop
  refine ⟨hmeas, (SpinGrouped.lp_mono hmeas hs' (fun x => hpoint (f x))).2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have ha' : a^(r+1+d) ≤ a^(r+1) := pow_le_pow_of_le_one ha ha1 (by omega)
  nlinarith [mul_le_mul_of_nonneg_left ha' hC]

end

end SigmaModel.MobRadialReduction



