module

public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.OneStep.OneStep05

/-!
# Second moments of kernels (05:53-62)

`mom2 K = Σ_z z_1² K((0,2),(z,2))` (`x_1` is `x 0`, the direction `2` is `1 : Dir`).
* If `|K̂(k) - K̂₀(k)| ≤ C‖k‖³` and the fourth moment of the row is finite, `mom2 K = -2` (05:57).
* The moment of the periodic kernel `K^Λ` with the periodic distance differs from `mom2 K` by the tail
  `Σ_{|z_1| > P/2} z_1² |K|` (05:59-62).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

/-- The row `z ↦ K((0,2),(z,2))`. -/
def row (K : Kern) (z : Pt ℤ) : ℝ := K ((0 : Pt ℤ), (1 : Dir)) (z, 1)

/-- `Σ_z z_1² K((0,2),(z,2))`. -/
def mom2 (K : Kern) : ℝ := ∑' z : Pt ℤ, ((z 0 : ℤ) : ℝ) ^ 2 * row K z

/-! ## The periodic distance -/

theorem cabs_eq (P : ℕ+) (a : ℤ) (h : 2 * a.natAbs ≤ (P : ℕ)) :
    CoordAbs.cabs ((a : Torus P)) = a.natAbs := by
  refine le_antisymm (Lib.Misc.cabs_torus_le P a) ?_
  exact ZMod.natAbs_min_of_le_div_two (P : ℕ) a _ (ZMod.coe_valMinAbs _).symm (by omega)

theorem cabs_le_half (P : ℕ+) (a : Torus P) : 2 * CoordAbs.cabs a ≤ (P : ℕ) := by
  have := ZMod.natAbs_valMinAbs_le (n := (P : ℕ)) a
  show 2 * (ZMod.valMinAbs a).natAbs ≤ (P : ℕ)
  omega

/-! ## The second moment from the symbol -/

theorem cos_quartic (x : ℝ) : |Real.cos x - 1 + x ^ 2 / 2| ≤ 2 * x ^ 4 := by
  rcases le_or_gt |x| 1 with h | h
  · have := Real.cos_bound h
    have e : Real.cos x - 1 + x ^ 2 / 2 = Real.cos x - (1 - x ^ 2 / 2) := by ring
    rw [e]
    refine this.trans ?_
    have : |x| ^ 4 = x ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
    rw [this]
    nlinarith [sq_nonneg (x ^ 2)]
  · have h1 : 1 ≤ x ^ 2 := by nlinarith [abs_mul_abs_self x, abs_nonneg x]
    have h2 := Real.neg_one_le_cos x
    have h3 := Real.cos_le_one x
    rw [abs_le]
    constructor <;> nlinarith

theorem symbolK_entry (K : Kern) (t : ℝ) :
    K.symbolK (Pi.single 0 t) 1 1 =
      ∑' z : Pt ℤ, (row K z : ℂ) * Complex.exp (((t * (z 0 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold Kern.symbolK row
  simp only [Matrix.of_apply]
  refine tsum_congr fun z => ?_
  congr 2
  rw [Fin.sum_univ_four]
  simp [mul_comm]

theorem symbolK0_entry (t : ℝ) :
    symbolK0 (Pi.single 0 t) 1 1 = ((2 - 2 * Real.cos t : ℝ) : ℂ) := by
  unfold symbolK0 hsq hvec
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Fin.sum_univ_four]
  simp [Lib.OneStep.normSq_h]

theorem re_le_mnorm (M : Matrix Dir Dir ℂ) (i j : Dir) : |(M i j).re| ≤ mnorm M := by
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold mnorm
  exact (norm_le_pi_norm (fun j => M i j) j).trans (norm_le_pi_norm (fun i j => M i j) i)

/-- `Σ_z K((0,2),(z,2)) cos(t z_1)`. -/
def cosSum (K : Kern) (t : ℝ) : ℝ := ∑' z : Pt ℤ, row K z * Real.cos (t * (z 0 : ℝ))

theorem cosSum_bound (K : Kern) (C : ℝ)
    (hb : ∀ k : Dir → ℝ, mnorm (K.symbolK k - symbolK0 k) ≤ C * ‖k‖ ^ 3)
    (hs : Summable fun z => |row K z|) (t : ℝ) :
    |cosSum K t - (2 - 2 * Real.cos t)| ≤ |C| * |t| ^ 3 := by
  have hsc : Summable fun z : Pt ℤ => (row K z : ℂ) * Complex.exp (((t * (z 0 : ℝ) : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm ?_
    refine hs.congr fun z => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 := re_le_mnorm (K.symbolK (Pi.single 0 t) - symbolK0 (Pi.single 0 t)) 1 1
  rw [Matrix.sub_apply, symbolK_entry, symbolK0_entry, Complex.sub_re, Complex.re_tsum hsc,
    Complex.ofReal_re] at h1
  have e1 : ∀ z : Pt ℤ, ((row K z : ℂ) * Complex.exp (((t * (z 0 : ℝ) : ℝ) : ℂ) * Complex.I)).re =
      row K z * Real.cos (t * (z 0 : ℝ)) := fun z => by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [e1] at h1
  refine h1.trans ((hb _).trans ?_)
  have hn : ‖(Pi.single 0 t : Dir → ℝ)‖ = |t| := by rw [Pi.norm_single, Real.norm_eq_abs]
  rw [hn]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

/-- **The moment from the symbol** (05:57): `Σ_z z_1² K((0,2),(z,2)) = -2`. -/
theorem mom2_eq (K : Kern) (C : ℝ)
    (hb : ∀ k : Dir → ℝ, mnorm (K.symbolK k - symbolK0 k) ≤ C * ‖k‖ ^ 3)
    (hs : Summable fun z => |row K z|)
    (hs4 : Summable fun z => ((z 0 : ℤ) : ℝ) ^ 4 * |row K z|) : mom2 K = -2 := by
  set S4 := ∑' z : Pt ℤ, ((z 0 : ℤ) : ℝ) ^ 4 * |row K z|
  have hS4 : 0 ≤ S4 := tsum_nonneg fun z => by positivity
  have hs2 : Summable fun z : Pt ℤ => ((z 0 : ℤ) : ℝ) ^ 2 * row K z := by
    refine Summable.of_norm_bounded (hs.add hs4) fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have : ((z 0 : ℤ) : ℝ) ^ 2 ≤ 1 + ((z 0 : ℤ) : ℝ) ^ 4 := by nlinarith [sq_nonneg (((z 0 : ℤ) : ℝ) ^ 2 - 1)]
    nlinarith [abs_nonneg (row K z)]
  have hs0 : Summable fun z => row K z := hs.of_abs
  -- the value at `t = 0`
  have h0 : ∑' z, row K z = 0 := by
    have := cosSum_bound K C hb hs 0
    simp only [cosSum, zero_mul, Real.cos_zero, mul_one, abs_zero] at this
    norm_num at this
    exact this
  -- the expansion at `t`
  have hexp : ∀ t : ℝ, |cosSum K t + t ^ 2 / 2 * mom2 K| ≤ 2 * t ^ 4 * S4 := by
    intro t
    have hsA : Summable fun z : Pt ℤ => row K z * (Real.cos (t * (z 0 : ℝ)) - 1 + (t * (z 0 : ℝ)) ^ 2 / 2) := by
      refine Summable.of_norm_bounded (hs4.mul_left (2 * t ^ 4)) fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have := cos_quartic (t * (z 0 : ℝ))
      calc |row K z| * |Real.cos (t * (z 0 : ℝ)) - 1 + (t * (z 0 : ℝ)) ^ 2 / 2|
          ≤ |row K z| * (2 * (t * (z 0 : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = 2 * t ^ 4 * (((z 0 : ℤ) : ℝ) ^ 4 * |row K z|) := by ring
    have e : cosSum K t + t ^ 2 / 2 * mom2 K =
        ∑' z, row K z * (Real.cos (t * (z 0 : ℝ)) - 1 + (t * (z 0 : ℝ)) ^ 2 / 2) := by
      have hc : Summable fun z : Pt ℤ => row K z * Real.cos (t * (z 0 : ℝ)) := by
        refine Summable.of_norm_bounded hs fun z => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have : (fun z : Pt ℤ => row K z * (Real.cos (t * (z 0 : ℝ)) - 1 + (t * (z 0 : ℝ)) ^ 2 / 2)) =
          fun z => (row K z * Real.cos (t * (z 0 : ℝ)) - row K z) +
            t ^ 2 / 2 * (((z 0 : ℤ) : ℝ) ^ 2 * row K z) := by
        funext z; ring
      rw [this, (hc.sub hs0).tsum_add (hs2.mul_left _), hc.tsum_sub hs0, h0, tsum_mul_left]
      unfold cosSum mom2; ring
    rw [e]
    refine (norm_tsum_le_tsum_norm hsA.norm).trans ?_
    rw [show 2 * t ^ 4 * S4 = ∑' z : Pt ℤ, 2 * t ^ 4 * (((z 0 : ℤ) : ℝ) ^ 4 * |row K z|) from by
      rw [tsum_mul_left]]
    refine hsA.norm.tsum_le_tsum (fun z => ?_) (hs4.mul_left _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |row K z| * |Real.cos (t * (z 0 : ℝ)) - 1 + (t * (z 0 : ℝ)) ^ 2 / 2|
        ≤ |row K z| * (2 * (t * (z 0 : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left (cos_quartic _) (abs_nonneg _)
      _ = 2 * t ^ 4 * (((z 0 : ℤ) : ℝ) ^ 4 * |row K z|) := by ring
  -- comparison
  set a := |mom2 K / 2 + 1|
  set B := 2 * S4 + |C| + 4
  have hB : 0 < B := by positivity
  have hkey : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ B * t := by
    intro t ht ht1
    have h1 := cosSum_bound K C hb hs t
    have h2 := hexp t
    have h3 := cos_quartic t
    have ht3 : |t| ^ 3 = t ^ 3 := by rw [abs_of_pos ht]
    rw [ht3] at h1
    have e : t ^ 2 * (mom2 K / 2 + 1) = (cosSum K t + t ^ 2 / 2 * mom2 K) -
        (cosSum K t - (2 - 2 * Real.cos t)) + 2 * (Real.cos t - 1 + t ^ 2 / 2) := by ring
    have h4 : t ^ 2 * a ≤ 2 * t ^ 4 * S4 + |C| * t ^ 3 + 4 * t ^ 4 := by
      have : |t ^ 2 * (mom2 K / 2 + 1)| = t ^ 2 * a := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      rw [← this, e]
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_sub _ _).trans (add_le_add h2 h1)) ?_
      rw [abs_mul, abs_two]; linarith
    have ht2 : 0 < t ^ 2 := by positivity
    have : a ≤ 2 * t ^ 2 * S4 + |C| * t + 4 * t ^ 2 := by
      have e2 : 2 * t ^ 4 * S4 + |C| * t ^ 3 + 4 * t ^ 4 = t ^ 2 * (2 * t ^ 2 * S4 + |C| * t + 4 * t ^ 2) := by ring
      rw [e2] at h4
      exact le_of_mul_le_mul_left h4 ht2
    have hts : t ^ 2 ≤ t := by nlinarith
    nlinarith [abs_nonneg C]
  have ha : a = 0 := by
    by_contra hne
    have hpos : 0 < a := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    set t := min 1 (a / (2 * B))
    have ht : 0 < t := lt_min one_pos (by positivity)
    have h := hkey t ht (min_le_left _ _)
    have : B * t ≤ a / 2 := by
      have := min_le_right 1 (a / (2 * B))
      calc B * t ≤ B * (a / (2 * B)) := mul_le_mul_of_nonneg_left this hB.le
        _ = a / 2 := by field_simp
    linarith
  have := abs_eq_zero.1 ha
  linarith

/-! ## The periodic kernel -/

theorem liftLink_zero (P : ℕ+) : liftLink (((0 : Pt (Torus P)), (1 : Dir)) : Link (Torus P)) =
    ((0 : Pt ℤ), (1 : Dir)) := by
  unfold liftLink liftPt
  refine Prod.ext ?_ rfl
  funext k
  simp

theorem summable_dir_one {f : Link ℤ → ℝ} (hf : ∀ e : Link ℤ, e.2 ≠ 1 → f e = 0)
    (hs : Summable fun z : Pt ℤ => f (z, 1)) : Summable f := by
  have hinj : Function.Injective (fun z : Pt ℤ => ((z, 1) : Link ℤ)) := fun a b h => by
    simpa using h
  refine (hinj.summable_iff fun e he => ?_).1 hs
  refine hf e fun h1 => he ⟨e.1, ?_⟩
  exact Prod.ext rfl h1.symm

theorem tsum_dir_one {f : Link ℤ → ℝ} (hf : ∀ e : Link ℤ, e.2 ≠ 1 → f e = 0) :
    ∑' e, f e = ∑' z : Pt ℤ, f (z, 1) := by
  have hinj : Function.Injective (fun z : Pt ℤ => ((z, 1) : Link ℤ)) := fun a b h => by
    simpa using h
  refine (hinj.tsum_eq (f := f) fun e he => ?_).symm
  by_contra hne
  apply he
  refine hf e fun h1 => hne ⟨e.1, ?_⟩
  exact Prod.ext rfl h1.symm

/-- The moment of the periodic kernel is the sum over `ℤ⁴` with the periodic distance. -/
theorem per_sum (K : Kern) (P : ℕ+) (hs : Summable fun z => |row K z|) :
    ∑ x : Pt (Torus P), ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 *
        perKern P P K ((0 : Pt (Torus P)), (1 : Dir)) (x, 1) =
      ∑' z : Pt ℤ, ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 * row K z := by
  classical
  set A : Link (Torus P) → ℝ := fun f => if f.2 = 1 then ((CoordAbs.cabs (f.1 0) : ℕ) : ℝ) ^ 2 else 0
  have hA : ∀ f', periodic P A f' = if f'.2 = 1 then
      ((CoordAbs.cabs ((f'.1 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 else 0 := by
    intro f'; rfl
  have hsum : Summable fun f' : Link ℤ => K (liftLink (((0 : Pt (Torus P)), (1 : Dir)) : Link (Torus P))) f' *
      periodic P A f' := by
    rw [liftLink_zero]
    refine summable_dir_one (fun e he => by rw [hA, if_neg he, mul_zero]) ?_
    refine Summable.of_norm_bounded (hs.mul_left ((P : ℝ) ^ 2)) fun z => ?_
    rw [hA, if_pos rfl, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ ((CoordAbs.cabs (((z, (1 : Dir)) : Link ℤ).1 0 : Torus P) : ℕ) : ℝ) ^ 2 by
        positivity)]
    show |row K z| * _ ≤ _
    have h1 : ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ≤ P := by
      have := cabs_le_half P ((z 0 : ℤ) : Torus P)
      exact_mod_cast (show CoordAbs.cabs ((z 0 : ℤ) : Torus P) ≤ (P : ℕ) by omega)
    have h2 : ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 ≤ (P : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_comm ((P : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h := perKern_act P P K (((0 : Pt (Torus P)), (1 : Dir)) : Link (Torus P)) A hsum
  rw [liftLink_zero] at h
  have hl : ∑ f, perKern P P K ((0 : Pt (Torus P)), (1 : Dir)) f * A f =
      ∑ x : Pt (Torus P), ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 *
        perKern P P K ((0 : Pt (Torus P)), (1 : Dir)) (x, 1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [← hl, h, tsum_dir_one (fun e he => by rw [hA, if_neg he, mul_zero])]
  refine tsum_congr fun z => ?_
  rw [hA, if_pos rfl]
  unfold row; ring

/-- The difference between the periodic and the plain moment is a tail. -/
theorem per_tail (K : Kern) (P : ℕ+) (hs : Summable fun z => |row K z|)
    (hs2 : Summable fun z => ((z 0 : ℤ) : ℝ) ^ 2 * |row K z|) :
    |∑' z : Pt ℤ, ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 * row K z - mom2 K| ≤
      ∑' z : Pt ℤ, (if (P : ℕ) < 2 * (z 0).natAbs then ((z 0 : ℤ) : ℝ) ^ 2 * |row K z| else 0) := by
  have hb : ∀ z : Pt ℤ, |((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 - ((z 0 : ℤ) : ℝ) ^ 2| ≤
      if (P : ℕ) < 2 * (z 0).natAbs then ((z 0 : ℤ) : ℝ) ^ 2 else 0 := by
    intro z
    split_ifs with h
    · have h1 := Lib.Misc.cabs_torus_le P (z 0)
      have h2 : ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ≤ ((z 0).natAbs : ℝ) := by exact_mod_cast h1
      have h3 : ((z 0).natAbs : ℝ) ^ 2 = ((z 0 : ℤ) : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ)]
      · have : ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 ≤ ((z 0).natAbs : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        nlinarith [sq_nonneg ((z 0 : ℤ) : ℝ)]
    · rw [cabs_eq P (z 0) (by omega)]
      have h3 : ((z 0).natAbs : ℝ) ^ 2 = ((z 0 : ℤ) : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [h3, sub_self, abs_zero]
  have hs0 : Summable fun z => row K z := hs.of_abs
  have hP : Summable fun z : Pt ℤ => ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 * row K z := by
    refine Summable.of_norm_bounded hs2 fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ≤ ((z 0).natAbs : ℝ) := by
      exact_mod_cast Lib.Misc.cabs_torus_le P (z 0)
    have h3 : ((z 0).natAbs : ℝ) ^ 2 = ((z 0 : ℤ) : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have : ((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 ≤ ((z 0 : ℤ) : ℝ) ^ 2 := by
      rw [← h3]; exact pow_le_pow_left₀ (by positivity) h2 2
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hM : Summable fun z : Pt ℤ => ((z 0 : ℤ) : ℝ) ^ 2 * row K z :=
    Summable.of_norm_bounded hs2 fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hT : Summable fun z : Pt ℤ =>
      (if (P : ℕ) < 2 * (z 0).natAbs then ((z 0 : ℤ) : ℝ) ^ 2 * |row K z| else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
      (fun z => by split_ifs <;> [exact le_rfl; positivity]) hs2
  unfold mom2
  rw [← hP.tsum_sub hM]
  refine (norm_tsum_le_tsum_norm ((hP.sub hM).norm)).trans ?_
  refine (hP.sub hM).norm.tsum_le_tsum (fun z => ?_) hT
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  have := hb z
  split_ifs at this ⊢ with h
  · exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · have h0 : |((CoordAbs.cabs ((z 0 : ℤ) : Torus P) : ℕ) : ℝ) ^ 2 - ((z 0 : ℤ) : ℝ) ^ 2| = 0 :=
      le_antisymm this (abs_nonneg _)
    rw [h0, zero_mul]

/-! ## Exponentially weighted rows -/

theorem sq_le_exp (ν x : ℝ) (hν : 0 < ν) (hx : 0 ≤ x) : x ^ 2 ≤ 8 / ν ^ 2 * Real.exp (ν * x / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := ν * x / 2) (by positivity) 2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at h
  have e : x ^ 2 = 8 / ν ^ 2 * ((ν * x / 2) ^ 2 / 2) := by field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem pow4_le_exp (ν x : ℝ) (hν : 0 < ν) (hx : 0 ≤ x) : x ^ 4 ≤ 24 / ν ^ 4 * Real.exp (ν * x) := by
  have h := Real.pow_div_factorial_le_exp (x := ν * x) (by positivity) 4
  have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24] at h
  have e : x ^ 4 = 24 / ν ^ 4 * ((ν * x) ^ 4 / 24) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The consequences of an exponentially weighted row bound. -/
theorem weighted_row {K : Kern} {ν : ℝ} (hν : 0 < ν)
    (hw : Summable fun z : Pt ℤ => Real.exp (ν * ((z 0).natAbs : ℝ)) * |row K z|) :
    Summable (fun z => |row K z|) ∧ Summable (fun z => ((z 0 : ℤ) : ℝ) ^ 2 * |row K z|) ∧
      Summable (fun z => ((z 0 : ℤ) : ℝ) ^ 4 * |row K z|) := by
  have habs : ∀ z : Pt ℤ, |((z 0 : ℤ) : ℝ)| = ((z 0).natAbs : ℝ) := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) hw
    have : 1 ≤ Real.exp (ν * ((z 0).natAbs : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith [abs_nonneg (row K z)]
  · refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (hw.mul_left (8 / ν ^ 2))
    have h := sq_le_exp ν ((z 0).natAbs : ℝ) hν (by positivity)
    have h2 : Real.exp (ν * ((z 0).natAbs : ℝ) / 2) ≤ Real.exp (ν * ((z 0).natAbs : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith [show (0 : ℝ) ≤ ((z 0).natAbs : ℝ) by positivity])
    have h3 : ((z 0 : ℤ) : ℝ) ^ 2 = ((z 0).natAbs : ℝ) ^ 2 := by rw [← habs, sq_abs]
    rw [h3]
    calc ((z 0).natAbs : ℝ) ^ 2 * |row K z| ≤ 8 / ν ^ 2 * Real.exp (ν * ((z 0).natAbs : ℝ)) * |row K z| :=
          mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (abs_nonneg _)
      _ = _ := by ring
  · refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (hw.mul_left (24 / ν ^ 4))
    have h := pow4_le_exp ν ((z 0).natAbs : ℝ) hν (by positivity)
    have h3 : ((z 0 : ℤ) : ℝ) ^ 4 = ((z 0).natAbs : ℝ) ^ 4 := by
      rw [← habs, pow_abs, abs_of_nonneg (by positivity)]
    rw [h3]
    calc ((z 0).natAbs : ℝ) ^ 4 * |row K z| ≤ 24 / ν ^ 4 * Real.exp (ν * ((z 0).natAbs : ℝ)) * |row K z| :=
          mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by ring

/-- The tail of an exponentially weighted row. -/
theorem tail_le {K : Kern} {ν : ℝ} (hν : 0 < ν) (P : ℕ+)
    (hw : Summable fun z : Pt ℤ => Real.exp (ν * ((z 0).natAbs : ℝ)) * |row K z|) :
    ∑' z : Pt ℤ, (if (P : ℕ) < 2 * (z 0).natAbs then ((z 0 : ℤ) : ℝ) ^ 2 * |row K z| else 0) ≤
      8 / ν ^ 2 * Real.exp (-(ν * (P : ℝ) / 4)) *
        ∑' z : Pt ℤ, Real.exp (ν * ((z 0).natAbs : ℝ)) * |row K z| := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun z => ?_) ?_ (hw.mul_left _)
  · split_ifs with h
    · have habs : ((z 0 : ℤ) : ℝ) ^ 2 = ((z 0).natAbs : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [habs]
      have h1 := sq_le_exp ν ((z 0).natAbs : ℝ) hν (by positivity)
      have hP : (P : ℝ) < 2 * ((z 0).natAbs : ℝ) := by exact_mod_cast h
      have h2 : Real.exp (ν * ((z 0).natAbs : ℝ) / 2) ≤
          Real.exp (-(ν * (P : ℝ) / 4)) * Real.exp (ν * ((z 0).natAbs : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      calc ((z 0).natAbs : ℝ) ^ 2 * |row K z|
          ≤ 8 / ν ^ 2 * Real.exp (ν * ((z 0).natAbs : ℝ) / 2) * |row K z| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ 8 / ν ^ 2 * (Real.exp (-(ν * (P : ℝ) / 4)) * Real.exp (ν * ((z 0).natAbs : ℝ))) * |row K z| := by
            gcongr
        _ = _ := by ring
    · positivity
  · have h2 := (weighted_row hν hw).2.1
    exact Summable.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
      (fun z => by split_ifs <;> [exact le_rfl; positivity]) h2

end YMFlow.M2.Proofs.TorusMoment
