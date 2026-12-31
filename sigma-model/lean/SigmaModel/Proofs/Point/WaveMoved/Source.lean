module

public import SigmaModel.Proofs.Point.WaveMoved.Frame
public import SigmaModel.Proofs.Point.WaveMoved.Multiplier
public import SigmaModel.Proofs.Point.FreeHeat.Pullback
public import SigmaModel.Proofs.Loc.Score.Chart

/-! The drift change is a bounded finite-neighbour contraction (L7431–L7435). -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.WaveMoved

open Bg

noncomputable section

variable {n t w : ℕ}

local notation "Ω" => Config (Site t w) n
local notation "Vec" => EuclideanSpace ℂ (Fin n)

/-- The complex vector with the given real coordinates. -/
@[expose] def complexify (v : Amb n) : Vec := WithLp.toLp 2 fun i => (v i : ℂ)

theorem continuous_complexify : Continuous (complexify (n := n)) := by
  unfold complexify
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))

theorem norm_complexify (v : Amb n) : ‖complexify v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, complexify, Complex.norm_real, Real.norm_eq_abs]

theorem inner_complexify (v : Amb n) (a : Vec) :
    inner ℂ (complexify v) a = ∑ i, (v i : ℂ) * a i := by
  simp only [PiLp.inner_apply, complexify, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (starRingEnd ℂ) (v i : ℂ) = (v i : ℂ) from Complex.conj_ofReal _, mul_comm]

private def coeff (A : Amb n →L[ℝ] Amb n) (x y : Site t w) (q : Ω) :
    Vec →L[ℂ] ℂ :=
  innerSL ℂ (complexify (spinProj (q x) (A (q y))))

private theorem coeff_continuous (A : Amb n →L[ℝ] Amb n) (x y : Site t w) :
    Continuous (coeff A x y) := by
  unfold coeff
  apply (innerSL ℂ).continuous.comp
  apply continuous_complexify.comp
  unfold spinProj
  fun_prop

private theorem coeff_norm (A : Amb n →L[ℝ] Amb n) (x y : Site t w) (q : Ω) :
    ‖coeff A x y q‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  change ‖inner ℂ (complexify (spinProj (q x) (A (q y)))) a‖ ≤ _
  apply (norm_inner_le_norm _ _).trans
  rw [norm_complexify]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (LocScore.spinProj_norm (q x) _).trans
    (by simpa [LocScore.spinNorm] using A.le_opNorm (q y : Amb n))

variable {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

private def sourceAt (A : Amb n →L[ℝ] Amb n) (x y : Site t w) :
    FormL2 μ →L[ℂ] FunL2 μ :=
  (multiplier (coeff A x y) (coeff_continuous A x y).measurable.aestronglyMeasurable
    (.of_forall (coeff_norm A x y))).comp (FreeHeat.slice x)

private theorem sourceAt_ae (A : Amb n →L[ℝ] Amb n) (x y : Site t w) (a : FormL2 μ) :
    sourceAt A x y a =ᵐ[μ] fun q =>
      inner ℂ (complexify (spinProj (q x) (A (q y)))) (a (q, x)) := by
  unfold sourceAt
  filter_upwards [multiplier_ae (coeff A x y)
    (coeff_continuous A x y).measurable.aestronglyMeasurable
    (.of_forall (coeff_norm A x y)) (FreeHeat.slice x a), FreeHeat.slice_ae x a] with q hq ha
  exact hq.trans (congrArg (coeff A x y q) ha)

private theorem sourceAt_norm (A : Amb n →L[ℝ] Amb n) (x y : Site t w) (a : FormL2 μ) :
    ‖sourceAt A x y a‖ ≤ ‖A‖ * ‖a‖ := by
  have hs : ‖FreeHeat.slice (μ := μ) (E := Vec) x a‖ ≤ ‖a‖ := by
    have hle : μ.map (fun q => (q, x)) ≤ ENNReal.ofReal 1 • μ.prod Measure.count := by
      simpa using FreeHeat.slice_map_le (μ := μ) x
    have hm : Measurable (fun q : Ω => (q, x)) := measurable_id.prodMk measurable_const
    have he : FreeHeat.slice x a = FreeHeat.pullLp hm ENNReal.ofReal_ne_top hle a :=
      Lp.ext ((FreeHeat.slice_ae x a).trans (FreeHeat.pullLp_ae hm _ hle a).symm)
    rw [he]
    simpa using FreeHeat.pullLp_norm_le hm (by norm_num : 0 ≤ (1 : ℝ)) hle a
  apply (multiplier_norm_le _ _ _ _).trans
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

/-- The mixed exterior-interior drift block, without its factor β. -/
def sourceMap (I : Finset (Site t w)) (y : Site t w) (A : Amb n →L[ℝ] Amb n) :
    FormL2 μ →L[ℂ] FunL2 μ :=
  ∑ k : Fin 2 × Bool, if neighbour y k ∈ I then sourceAt A (neighbour y k) y else 0

theorem sourceMap_ae (I : Finset (Site t w)) (y : Site t w)
    (A : Amb n →L[ℝ] Amb n) (a : FormL2 μ) :
    sourceMap I y A a =ᵐ[μ] fun q =>
      ∑ k : Fin 2 × Bool, if neighbour y k ∈ I then
        inner ℂ (complexify (spinProj (q (neighbour y k)) (A (q y))))
          (a (q, neighbour y k)) else 0 := by
  classical
  have h (k : Fin 2 × Bool) :
      ((if neighbour y k ∈ I then sourceAt A (neighbour y k) y else 0) a :
        FunL2 μ) =ᵐ[μ] fun q => if neighbour y k ∈ I then
          inner ℂ (complexify (spinProj (q (neighbour y k)) (A (q y))))
            (a (q, neighbour y k)) else 0 := by
    by_cases hk : neighbour y k ∈ I
    · simpa [hk] using sourceAt_ae A (neighbour y k) y a
    · simp only [hk, ite_false, zero_apply]
      exact Lp.coeFn_zero ℂ 2 μ
  unfold sourceMap
  simp only [sum_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr h] with q hq
  exact Finset.sum_congr rfl fun k _ => hq k

theorem sourceMap_norm (I : Finset (Site t w)) (y : Site t w)
    (A : Amb n →L[ℝ] Amb n) (a : FormL2 μ) :
    ‖sourceMap I y A a‖ ≤ 4 * ‖A‖ * ‖a‖ := by
  classical
  unfold sourceMap
  rw [sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin 2 × Bool, ‖A‖ * ‖a‖ := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : neighbour y k ∈ I
      · simpa [hk] using sourceAt_norm A (neighbour y k) y a
      · simpa [hk] using mul_nonneg (norm_nonneg A) (norm_nonneg a)
    _ = _ := by norm_num; ring


/-- Complex orthogonal projection away from a real unit spin. -/
@[expose] def complexProj (q : Sph n) (a : Vec) : Vec :=
  a - ⟪complexify (q : Amb n), a⟫_ℂ • complexify (q : Amb n)

theorem complexProj_norm (q : Sph n) (a : Vec) : ‖complexProj q a‖ ≤ ‖a‖ := by
  let p := complexify (q : Amb n)
  let v := ⟪p, a⟫_ℂ • p
  have hp : ‖p‖ = 1 := by simp [p, norm_complexify]
  have hi : ⟪p, p⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hp]; norm_num
  have ho : ⟪p, a - v⟫_ℂ = 0 := by
    simp only [v, inner_sub_right, inner_smul_right, hi, mul_one, sub_self]
  have ho' : ⟪v, a - v⟫_ℂ = 0 := by simp [v, inner_smul_left, ho]
  have he : ‖a‖ ^ 2 = ‖a - v‖ ^ 2 + ‖v‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel a v]
    have h' : ⟪a - v, v⟫_ℂ = 0 := by rw [← inner_conj_symm, ho', map_zero]
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h'
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖a - v‖ ^ 2 ≤ ‖a‖ ^ 2
  linarith [sq_nonneg ‖v‖]

theorem complexify_spinProj (q : Sph n) (d : Amb n) :
    complexify (spinProj q d) =
      complexify d - (inner ℝ (q : Amb n) d : ℂ) • complexify q := by
  ext i
  simp [complexify, spinProj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

private theorem inner_complexify_real (b d : Amb n) :
    ⟪complexify b, complexify d⟫_ℂ = (inner ℝ b d : ℂ) := by
  rw [inner_complexify]
  simp only [complexify, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem projected_inner (q : Sph n) (d : Amb n) (a : Vec) :
    ⟪complexify (spinProj q d), a⟫_ℂ = ⟪complexify d, complexProj q a⟫_ℂ := by
  rw [complexify_spinProj, complexProj, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_complexify_real, real_inner_comm (q : Amb n) d]
  simp only [Complex.conj_ofReal]
  ring

private theorem complexify_add (b d : Amb n) : complexify (b + d) =
    complexify b + complexify d := by
  ext i
  simp only [complexify, PiLp.add_apply, Complex.ofReal_add]

private theorem complexify_smul (c : ℝ) (b : Amb n) :
    complexify (c • b) = (c : ℂ) • complexify b := by
  ext i
  simp only [complexify, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]

private theorem sourceMap_add (I : Finset (Site t w)) (y : Site t w)
    (A B : Amb n →L[ℝ] Amb n) :
    sourceMap (μ := μ) I y (A + B) = sourceMap I y A + sourceMap I y B := by
  ext a : 1
  apply Lp.ext
  filter_upwards [sourceMap_ae I y (A + B) a, sourceMap_ae I y A a, sourceMap_ae I y B a,
    Lp.coeFn_add (sourceMap I y A a) (sourceMap I y B a)] with q h₁ h₂ h₃ h₄
  change sourceMap I y (A + B) a q = ((sourceMap I y A a + sourceMap I y B a) : FunL2 μ) q
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : neighbour y k ∈ I
  · simp only [hk, ite_true, add_apply, spinProj, inner_add_right, add_smul, add_sub_add_comm,
      complexify_add, inner_add_left]
  · simp [hk]

theorem sourceMap_smul (I : Finset (Site t w)) (y : Site t w) (c : ℝ)
    (A : Amb n →L[ℝ] Amb n) :
    sourceMap (μ := μ) I y (c • A) = (c : ℂ) • sourceMap I y A := by
  ext a : 1
  apply Lp.ext
  filter_upwards [sourceMap_ae I y (c • A) a, sourceMap_ae I y A a,
    Lp.coeFn_smul (c : ℂ) (sourceMap I y A a)] with q h₁ h₂ h₃
  change sourceMap I y (c • A) a q = ((c : ℂ) • sourceMap I y A a : FunL2 μ) q
  rw [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₂, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : neighbour y k ∈ I
  · simp only [hk, ite_true, smul_apply, spinProj, real_inner_smul_right, mul_smul,
      ← smul_sub, complexify_smul, inner_smul_left, Complex.conj_ofReal]
  · simp [hk]

/-- The mixed drift contraction depends continuously and real-linearly on the infinitesimal
rotation, in the operator norm. -/
def sourceLinear (I : Finset (Site t w)) (y : Site t w) :
    (Amb n →L[ℝ] Amb n) →L[ℝ] (FormL2 μ →L[ℂ] FunL2 μ) :=
  LinearMap.mkContinuous
    { toFun := sourceMap I y
      map_add' := sourceMap_add I y
      map_smul' := fun c A => sourceMap_smul I y c A }
    4 (fun A => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (sourceMap_norm I y A))

theorem sourceLinear_apply (I : Finset (Site t w)) (y : Site t w)
    (A : Amb n →L[ℝ] Amb n) : sourceLinear (μ := μ) I y A = sourceMap I y A := by
  unfold sourceLinear
  rfl

end

end SigmaModel.WaveMoved
