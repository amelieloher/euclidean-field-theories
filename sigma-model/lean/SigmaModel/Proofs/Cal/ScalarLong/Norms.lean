module

public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Defs.Spin.Window
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Norm estimates used by `CalScalarLong`
For P2:L5048–5062. Lp bounds of bounded variables, of convex combinations, and vector means and
covariances bounded through their coordinates.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω F ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Ω}

omit [NormedSpace ℝ F] in
theorem euclidLp_le_of_bound [IsProbabilityMeasure μ] (p : ℝ≥0) {f : Ω → F} {C : ℝ}
    (hfm : AEStronglyMeasurable f μ) (hC : 0 ≤ C) (hf : ∀ ω, ‖f ω‖ ≤ C) :
    euclidLp μ p f ≤ C := by
  unfold euclidLp
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  refine (eLpNorm_le_of_ae_bound hfm (ae_of_all _ hf)).trans ?_
  simp

omit [NormedSpace ℝ F] in
theorem euclidLp_add_le {p : ℝ≥0} (hp : 1 ≤ p) {f g : Ω → F} (hf : MemLp f p μ)
    (hg : MemLp g p μ) : euclidLp μ p (f + g) ≤ euclidLp μ p f + euclidLp μ p g := by
  unfold euclidLp
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) ?_
  exact eLpNorm_add_le (by exact_mod_cast hp)

theorem euclidLp_const_smul (p : ℝ≥0) (c : ℝ) (f : Ω → F) :
    euclidLp μ p (c • f) = |c| * euclidLp μ p f := by
  unfold euclidLp
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

omit [NormedSpace ℝ F] in
theorem euclidLp_mono_exponent [IsProbabilityMeasure μ] {p q : ℝ≥0} (hpq : p ≤ q) {f : Ω → F}
    (hf : MemLp f q μ) : euclidLp μ p f ≤ euclidLp μ q f := by
  unfold euclidLp
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.coe_le_coe.mpr hpq))

/-- A convex combination keeps a common Lp bound. -/
theorem memLp_weighted [Fintype ι] {p : ℝ≥0} (hp : 1 ≤ p) (π : ι → ℝ) (hπ : ∀ x, 0 ≤ π x)
    (hsum : ∑ x, π x = 1) (f : ι → Ω → F) {A : ℝ}
    (hf : ∀ x, MemLp (f x) p μ ∧ euclidLp μ p (f x) ≤ A) :
    MemLp (fun ω => ∑ x, π x • f x ω) p μ ∧
      euclidLp μ p (fun ω => ∑ x, π x • f x ω) ≤ A := by
  have hmem : ∀ x ∈ Finset.univ, MemLp (π x • f x) p μ := fun x _ => (hf x).1.const_smul (π x)
  have he : (fun ω => ∑ x, π x • f x ω) = ∑ x, π x • f x := by
    ext ω
    simp
  rw [he]
  refine ⟨memLp_finsetSum' _ hmem, ?_⟩
  have h : ∀ s : Finset ι, euclidLp μ p (∑ x ∈ s, π x • f x) ≤ ∑ x ∈ s, π x * A := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [euclidLp]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (euclidLp_add_le hp (hmem a (Finset.mem_univ _))
        (memLp_finsetSum' _ fun x _ => hmem x (Finset.mem_univ _))).trans (add_le_add ?_ ih)
      rw [euclidLp_const_smul, abs_of_nonneg (hπ a)]
      exact mul_le_mul_of_nonneg_left (hf a).2 (hπ a)
  refine (h _).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, hsum, one_mul]

theorem abs_coord_le {n : ℕ} (v : Amb n) (c : Fin n) : |v c| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v c

theorem norm_le_of_coord {n : ℕ} (v : Amb n) {ε : ℝ} (h : ∀ c, |v c| ≤ ε) : ‖v‖ ≤ n * ε := by
  have hv := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  conv_lhs => rw [← hv]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ c ∈ Finset.univ, ‖(EuclideanSpace.basisFun (Fin n) ℝ).repr v c •
      EuclideanSpace.basisFun (Fin n) ℝ c‖ ≤ ε := fun c _ => by
    rw [norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 c, mul_one,
      EuclideanSpace.basisFun_repr, Real.norm_eq_abs]
    exact h c
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem integral_coord {n : ℕ} {X : Ω → Amb n} (hX : Integrable X μ) (c : Fin n) :
    ∫ ω, X ω c ∂μ = (∫ ω, X ω ∂μ) c :=
  (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm hX

theorem measurable_coord {n : ℕ} {X : Ω → Amb n} (hX : Measurable X) (c : Fin n) :
    Measurable (fun ω => X ω c) :=
  (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp hX

/-- A vector covariance is bounded through the coordinate covariances. -/
theorem abs_integral_inner_centered_le {n : ℕ} [IsProbabilityMeasure μ] {X Y : Ω → Amb n}
    (hX : Measurable X) (hY : Measurable Y) (hX1 : ∀ ω, ‖X ω‖ ≤ 1) (hY1 : ∀ ω, ‖Y ω‖ ≤ 1)
    {ε : ℝ} (h : ∀ c, |(∫ ω, X ω c * Y ω c ∂μ) -
      (∫ ω, X ω c ∂μ) * ∫ ω, Y ω c ∂μ| ≤ ε) :
    |∫ ω, inner ℝ (X ω - ∫ x, X x ∂μ) (Y ω - ∫ x, Y x ∂μ) ∂μ| ≤ n * ε := by
  have hXi : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ hX1)
  have hYi : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable 1 (ae_of_all _ hY1)
  have hXc : ∀ c, MemLp (fun ω => X ω c) 2 μ := fun c =>
    MemLp.of_bound (measurable_coord hX c).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact (abs_coord_le _ c).trans (hX1 ω))
  have hYc : ∀ c, MemLp (fun ω => Y ω c) 2 μ := fun c =>
    MemLp.of_bound (measurable_coord hY c).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact (abs_coord_le _ c).trans (hY1 ω))
  have hi : ∀ c, Integrable (fun ω => (X ω c - ∫ x, X x c ∂μ) * (Y ω c - ∫ x, Y x c ∂μ)) μ :=
    fun c => ((hXc c).sub (memLp_const _)).integrable_mul ((hYc c).sub (memLp_const _))
  have he : ∀ ω, inner ℝ (X ω - ∫ x, X x ∂μ) (Y ω - ∫ x, Y x ∂μ) =
      ∑ c, (X ω c - ∫ x, X x c ∂μ) * (Y ω c - ∫ x, Y x c ∂μ) := fun ω => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_coord hXi, integral_coord hYi, PiLp.sub_apply, PiLp.sub_apply,
      real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  simp_rw [he]
  rw [integral_finsetSum _ fun c _ => hi c]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ c ∈ Finset.univ,
      |∫ ω, (X ω c - ∫ x, X x c ∂μ) * (Y ω c - ∫ x, Y x c ∂μ) ∂μ| ≤ ε := fun c _ => by
    have h2 := ProbabilityTheory.covariance_eq_sub (hXc c) (hYc c)
    unfold ProbabilityTheory.covariance at h2
    rw [h2]
    exact h c
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end SigmaModel.CalScalarLong
