module

public import YMFlow.M456.Proofs.GaussianEnergy.Moments
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.L2Space
import YMFlow.Lib.Gaussian.PK1

/-!
# x.gaussianenergy, helper: quadratic functions of a centred Gaussian field

For a centred Gaussian field with covariance `Γ` whose variances are at most `M`, and an absolutely summable
matrix `q`: the series `Q_q = Σ_{x,y} X_x q(x,y) X_y` converges absolutely almost surely and in `L²` (13:307,
"the components of $A$ have bounded fourth moments"), `E[Q_q] = Σ q(x,y)Γ(x,y)`, and for symmetric `q, q'`
`E[Q_q Q_{q'}] = E[Q_q]E[Q_{q'}] + 2Σ q(x,y)Γ(y,z)q'(z,w)Γ(w,x)` (Wick's formula).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)}
  {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

/-- The summand `X_x q(x,y) X_y` is in `L²`, with norm at most `|q(x,y)| (3M²)^{1/2}`. -/
theorem term_memLp (hM : Facts.Gauss.MomentStmt) (hA : IsCentredGaussianField P A Γ) {M : ℝ}
    (hd : ∀ a, Γ a a ≤ M) (q : LMat N) (xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) :
    MemLp (fun υ => coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2) 2 P ∧
    eLpNorm (fun υ => coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2) 2 P ≤
      ‖q xy.1 xy.2‖ₑ * ENNReal.ofReal ((3 * M ^ 2) ^ (2 : ℝ)⁻¹) := by
  set f : Ω₀ → ℝ := fun υ => coordOf (A υ) xy.1 * coordOf (A υ) xy.2
  have hmeas : AEStronglyMeasurable f P :=
    ((Lib.Gaussian.measurable_coordOf_field hA xy.1).mul (Lib.Gaussian.measurable_coordOf_field hA xy.2)).aestronglyMeasurable
  have h4 := Lib.Gaussian.coord_mul4_field hM hA xy.1 xy.1 xy.2 xy.2
  have hint2 : Integrable (fun υ => f υ ^ 2) P :=
    h4.1.congr (Filter.Eventually.of_forall fun υ => by simp only [f]; ring)
  have hf : MemLp f 2 P := (memLp_two_iff_integrable_sq hmeas).2 hint2
  have e : (fun υ => coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2) = q xy.1 xy.2 • f := by
    funext υ
    simp only [Pi.smul_apply, smul_eq_mul, f]
    ring
  rw [e]
  refine ⟨hf.const_smul _, ?_⟩
  rw [eLpNorm_const_smul]
  gcongr
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_
    (by norm_num))
  have hb := abs_coord_mul4_le hM hA hd xy.1 xy.1 xy.2 xy.2
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun υ => ?_))) hb
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, f]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [abs_of_nonneg (by nlinarith [sq_nonneg (coordOf (A υ) xy.1 * coordOf (A υ) xy.2)])]
  ring

/-- Clause (a): the double series converges absolutely almost surely, and its sum is in `L²`. -/
theorem quad_ae_summable_memLp (hM : Facts.Gauss.MomentStmt) (hA : IsCentredGaussianField P A Γ) {M : ℝ}
    (hd : ∀ a, Γ a a ≤ M) (q : LMat N) (hq : q.AbsSummable) :
    (∀ᵐ υ ∂P, Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
      |coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2|) ∧
    MemLp (fun υ => ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
      coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2) 2 P := by
  set F : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) → Ω₀ → ℝ :=
    fun xy υ => coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2
  have hmem : ∀ xy, MemLp (F xy) 2 P := fun xy => (term_memLp hM hA hd q xy).1
  have hq' : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ‖q xy.1 xy.2‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.2 (by simpa [Real.norm_eq_abs, LMat.AbsSummable] using hq)
  have hsum : ∑' xy, eLpNorm (F xy) 2 P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun xy => (term_memLp hM hA hd q xy).2)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hq' ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top one_le_two (fun xy => (hmem xy).1) hsum]
      with υ h
    simpa [Real.norm_eq_abs, F] using h
  · have hG : ∑' xy, ‖(hmem xy).toLp (F xy)‖ₑ ≠ ∞ := by
      simpa [Lp.enorm_toLp] using hsum
    have h1 := Lp.coeFn_tsum hG
    have h2 : ∀ᵐ υ ∂P, ∀ xy, (hmem xy).toLp (F xy) υ = F xy υ :=
      ae_all_iff.2 fun xy => (hmem xy).coeFn_toLp
    refine (Lp.memLp (∑' xy, (hmem xy).toLp (F xy))).ae_eq ?_
    filter_upwards [h1, h2] with υ h1 h2
    rw [h1]
    exact tsum_congr h2

theorem abs_cov_le (hA : IsCentredGaussianField P A Γ) {M : ℝ} (hd : ∀ a, Γ a a ≤ M)
    (x y : Link ℤ × LieIdx N) : |Γ x y| ≤ M := by
  rw [← (Lib.Gaussian.coord_mul_field hA x y).2]
  exact (abs_integral_le_integral_abs).trans (abs_coord_mul_le hA hd x y)

/-- `E[Q_q] = Σ q(x,y)Γ(x,y)`. -/
theorem integral_quadSum (hA : IsCentredGaussianField P A Γ) {M : ℝ} (hd : ∀ a, Γ a a ≤ M) (q : LMat N)
    (hq : q.AbsSummable) :
    ∫ υ, ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2 ∂P =
      ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * Γ xy.1 xy.2 := by
  have e : ∀ (xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) υ,
      coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2 =
        q xy.1 xy.2 * (coordOf (A υ) xy.1 * coordOf (A υ) xy.2) := fun xy υ => by ring
  have hint : ∀ xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
      Integrable (fun υ => coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2) P := fun xy => by
    simp_rw [e]
    exact (Lib.Gaussian.coord_mul_field hA xy.1 xy.2).1.const_mul _
  have hsum : Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
      ∫ υ, ‖coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun xy => integral_nonneg fun _ => norm_nonneg _) (fun xy => ?_)
      ((show Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |q xy.1 xy.2| from hq).mul_right M)
    simp_rw [e, norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul]
    have h := abs_coord_mul_le hA hd xy.1 xy.2
    simp_rw [abs_mul] at h
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  refine tsum_congr fun xy => ?_
  simp_rw [e]
  rw [integral_const_mul, (Lib.Gaussian.coord_mul_field hA xy.1 xy.2).2]

/-- `E[Q_q Q_{q'}] = E[Q_q] E[Q_{q'}] + 2 Σ q(x,y)Γ(y,z)q'(z,w)Γ(w,x)` for symmetric `q, q'` (Wick). -/
theorem integral_quadSum_mul (hM : Facts.Gauss.MomentStmt) (hA : IsCentredGaussianField P A Γ) {M : ℝ}
    (hd : ∀ a, Γ a a ≤ M) (q q' : LMat N) (hq : q.AbsSummable) (hq' : q'.AbsSummable) (hs' : q'.IsSymm) :
    ∫ υ, (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
          coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2) *
        (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
          coordOf (A υ) xy.1 * q' xy.1 xy.2 * coordOf (A υ) xy.2) ∂P =
      (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * Γ xy.1 xy.2) *
        (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q' xy.1 xy.2 * Γ xy.1 xy.2) +
      2 * ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
        q xyzw.1.1 xyzw.1.2 * Γ xyzw.1.2 xyzw.2.1 * q' xyzw.2.1 xyzw.2.2 * Γ xyzw.2.2 xyzw.1.1 := by
  have hsy := cov_symm_field hA
  have hΓ := abs_cov_le hA hd
  have hqa : Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |q xy.1 xy.2| := hq
  have hqa' : Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |q' xy.1 xy.2| := hq'
  have hqq := Summable.mul_of_nonneg hqa hqa' (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hae := (quad_ae_summable_memLp hM hA hd q hq).1
  have hae' := (quad_ae_summable_memLp hM hA hd q' hq').1
  rw [integral_congr_ae (g := fun υ => ∑' z : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
      coordOf (A υ) z.1.1 * q z.1.1 z.1.2 * coordOf (A υ) z.1.2 *
        (coordOf (A υ) z.2.1 * q' z.2.1 z.2.2 * coordOf (A υ) z.2.2)) (by
    filter_upwards [hae, hae'] with υ h h'
    exact tsum_mul_tsum_of_summable_norm (by simpa only [Real.norm_eq_abs] using h)
      (by simpa only [Real.norm_eq_abs] using h'))]
  have e4 : ∀ (z : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N))) υ,
      coordOf (A υ) z.1.1 * q z.1.1 z.1.2 * coordOf (A υ) z.1.2 *
        (coordOf (A υ) z.2.1 * q' z.2.1 z.2.2 * coordOf (A υ) z.2.2) =
      (q z.1.1 z.1.2 * q' z.2.1 z.2.2) *
        (coordOf (A υ) z.1.1 * coordOf (A υ) z.1.2 * coordOf (A υ) z.2.1 * coordOf (A υ) z.2.2) :=
    fun z υ => by ring
  have hint : ∀ z : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)), Integrable (fun υ =>
        coordOf (A υ) z.1.1 * q z.1.1 z.1.2 * coordOf (A υ) z.1.2 *
          (coordOf (A υ) z.2.1 * q' z.2.1 z.2.2 * coordOf (A υ) z.2.2)) P := fun z => by
    simp_rw [e4]
    exact (Lib.Gaussian.coord_mul4_field hM hA _ _ _ _).1.const_mul _
  have hsum : Summable fun z : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) => ∫ υ,
        ‖coordOf (A υ) z.1.1 * q z.1.1 z.1.2 * coordOf (A υ) z.1.2 *
          (coordOf (A υ) z.2.1 * q' z.2.1 z.2.2 * coordOf (A υ) z.2.2)‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun _ => norm_nonneg _) (fun z => ?_)
      (hqq.mul_right (3 * M ^ 2))
    have h := abs_coord_mul4_le hM hA hd z.1.1 z.1.2 z.2.1 z.2.2
    simp_rw [abs_mul] at h
    simp_rw [e4, norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [e4, integral_const_mul, (Lib.Gaussian.coord_mul4_field hM hA _ _ _ _).2]
  have hS : ∀ g : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) → ℝ, (∀ z, |g z| ≤ M ^ 2) →
      Summable fun z => q z.1.1 z.1.2 * q' z.2.1 z.2.2 * g z := fun g hg =>
    Summable.of_norm_bounded (hqq.mul_right (M ^ 2)) fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hg z) (by positivity)
  have hb : ∀ a b c d, |Γ a b * Γ c d| ≤ M ^ 2 := fun a b c d => by
    rw [abs_mul, sq]
    exact mul_le_mul (hΓ a b) (hΓ c d) (abs_nonneg _) ((abs_nonneg _).trans (hΓ a b))
  simp_rw [mul_add]
  rw [Summable.tsum_add ((hS _ fun z => hb _ _ _ _).add (hS _ fun z => hb _ _ _ _))
    (hS _ fun z => hb _ _ _ _), Summable.tsum_add (hS _ fun z => hb _ _ _ _) (hS _ fun z => hb _ _ _ _)]
  have hqΓ : ∀ r : LMat N, Summable (fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |r xy.1 xy.2|) →
      Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => ‖r xy.1 xy.2 * Γ xy.1 xy.2‖ :=
    fun r hr => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun xy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hΓ _ _) (abs_nonneg _)) (hr.mul_right M)
  have h1 : ∑' b : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
      q b.1.1 b.1.2 * q' b.2.1 b.2.2 * (Γ b.1.1 b.1.2 * Γ b.2.1 b.2.2) =
      (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * Γ xy.1 xy.2) *
        ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q' xy.1 xy.2 * Γ xy.1 xy.2 := by
    rw [tsum_mul_tsum_of_summable_norm (hqΓ q hqa) (hqΓ q' hqa')]
    exact tsum_congr fun b => by ring
  set e : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ≃
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) :=
    (Equiv.refl _).prodCongr (Equiv.prodComm _ _)
  have h2 : ∑' b : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
      q b.1.1 b.1.2 * q' b.2.1 b.2.2 * (Γ b.1.1 b.2.1 * Γ b.1.2 b.2.2) =
      ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
        q xyzw.1.1 xyzw.1.2 * Γ xyzw.1.2 xyzw.2.1 * q' xyzw.2.1 xyzw.2.2 * Γ xyzw.2.2 xyzw.1.1 := by
    refine (tsum_congr fun b => ?_).trans (e.tsum_eq fun xyzw =>
      q xyzw.1.1 xyzw.1.2 * Γ xyzw.1.2 xyzw.2.1 * q' xyzw.2.1 xyzw.2.2 * Γ xyzw.2.2 xyzw.1.1)
    simp only [e, Equiv.prodCongr_apply, Equiv.coe_refl, id, Equiv.coe_prodComm, Prod.map_fst,
      Prod.map_snd, Prod.fst_swap, Prod.snd_swap]
    rw [hs' b.2.2 b.2.1, hsy b.2.1 b.1.1]
    ring
  have h3 : ∑' b : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
      q b.1.1 b.1.2 * q' b.2.1 b.2.2 * (Γ b.1.1 b.2.2 * Γ b.1.2 b.2.1) =
      ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
        q xyzw.1.1 xyzw.1.2 * Γ xyzw.1.2 xyzw.2.1 * q' xyzw.2.1 xyzw.2.2 * Γ xyzw.2.2 xyzw.1.1 :=
    tsum_congr fun b => by rw [hsy b.2.2 b.1.1]; ring
  rw [h1, h2, h3]
  ring

/-- `t_q = Σ q(x,y)Γ(y,x)`, the mean of `Q_q`, in the form of `centredQuad`. -/
theorem integral_quadSum' {Cv : Kern} (hA : IsCentredGaussianField P A (scalarCov Cv)) {M : ℝ}
    (hd : ∀ a : Link ℤ × LieIdx N, scalarCov Cv a a ≤ M) (q : LMat N) (hq : q.AbsSummable) :
    ∫ υ, ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2 ∂P =
      ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * scalarCov Cv xy.2 xy.1 := by
  rw [integral_quadSum hA hd q hq]
  exact tsum_congr fun xy => by rw [cov_symm_field hA xy.1 xy.2]

/-- Clause (b), the covariance formula: `E[q°q'°] = ½ Σ q(x,y)Γ(y,z)q'(z,w)Γ(w,x)` for symmetric `q'`. -/
theorem integral_centredQuad_mul (hM : Facts.Gauss.MomentStmt) {Cv : Kern}
    (hA : IsCentredGaussianField P A (scalarCov Cv)) [IsProbabilityMeasure P] {M : ℝ}
    (hd : ∀ a : Link ℤ × LieIdx N, scalarCov Cv a a ≤ M) (q q' : LMat N) (hq : q.AbsSummable) (hq' : q'.AbsSummable)
    (hs' : q'.IsSymm) :
    ∫ υ, centredQuad q Cv (A υ) * centredQuad q' Cv (A υ) ∂P =
      (1 / 2) * ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
          ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
        q xyzw.1.1 xyzw.1.2 * scalarCov Cv xyzw.1.2 xyzw.2.1 *
          q' xyzw.2.1 xyzw.2.2 * scalarCov Cv xyzw.2.2 xyzw.1.1 := by
  set Q : Ω₀ → ℝ := fun υ => ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
    coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2
  set Q' : Ω₀ → ℝ := fun υ => ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
    coordOf (A υ) xy.1 * q' xy.1 xy.2 * coordOf (A υ) xy.2
  set t := ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * scalarCov Cv xy.2 xy.1
  set t' := ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q' xy.1 xy.2 * scalarCov Cv xy.2 xy.1
  have hL := (quad_ae_summable_memLp hM hA hd q hq).2
  have hL' := (quad_ae_summable_memLp hM hA hd q' hq').2
  have iQ : Integrable Q P := hL.integrable one_le_two
  have iQ' : Integrable Q' P := hL'.integrable one_le_two
  have iQQ : Integrable (fun υ => Q υ * Q' υ) P := hL.integrable_mul hL'
  have hQQ := integral_quadSum_mul hM hA hd q q' hq hq' hs'
  have ht : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * scalarCov Cv xy.1 xy.2 = t :=
    tsum_congr fun xy => by rw [cov_symm_field hA xy.1 xy.2]
  have ht' : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q' xy.1 xy.2 * scalarCov Cv xy.1 xy.2 = t' :=
    tsum_congr fun xy => by rw [cov_symm_field hA xy.1 xy.2]
  rw [ht, ht'] at hQQ
  have key : ∀ υ, centredQuad q Cv (A υ) * centredQuad q' Cv (A υ) =
      (Q υ * Q' υ - t * Q' υ - t' * Q υ + t * t') / 4 := fun υ => by
    simp only [centredQuad, Q, Q', t, t']
    ring
  have hlin : ∫ υ, (Q υ * Q' υ - t * Q' υ - t' * Q υ + t * t') ∂P =
      (∫ υ, Q υ * Q' υ ∂P) - t * (∫ υ, Q' υ ∂P) - t' * (∫ υ, Q υ ∂P) + t * t' := by
    rw [integral_add _ (integrable_const _), integral_sub _ (iQ.const_mul t'), integral_sub iQQ (iQ'.const_mul t),
      integral_const_mul, integral_const_mul, integral_const]
    · simp only [probReal_univ, smul_eq_mul, one_mul]
    · exact iQQ.sub (iQ'.const_mul t)
    · exact (iQQ.sub (iQ'.const_mul t)).sub (iQ.const_mul t')
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_div, hlin, hQQ,
    integral_quadSum' hA hd q hq, integral_quadSum' hA hd q' hq']
  ring

/-- Clause (a), the second half: `𝔮°(A) ∈ L²`. -/
theorem memLp_centredQuad (hM : Facts.Gauss.MomentStmt) {Cv : Kern}
    (hA : IsCentredGaussianField P A (scalarCov Cv)) [IsProbabilityMeasure P] {M : ℝ}
    (hd : ∀ a : Link ℤ × LieIdx N, scalarCov Cv a a ≤ M) (q : LMat N) (hq : q.AbsSummable) :
    MemLp (fun υ => centredQuad q Cv (A υ)) 2 P := by
  have h := ((quad_ae_summable_memLp hM hA hd q hq).2.sub (memLp_const
    (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), q xy.1 xy.2 * scalarCov Cv xy.2 xy.1))).const_mul
    (2⁻¹ : ℝ)
  convert h using 1
  funext υ
  simp only [centredQuad, Pi.sub_apply]
  ring

end YMFlow.M456.Proofs.GaussianEnergy
