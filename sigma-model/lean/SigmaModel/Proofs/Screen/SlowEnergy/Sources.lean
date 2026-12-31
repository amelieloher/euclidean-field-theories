module

public import SigmaModel.Proofs.Screen.SlowEnergy.Localisation
public import SigmaModel.Proofs.Screen.SlowEnergy.ScoreGradient

/-!
# Sources for the pair equations in ScreenSlowEnergy and ScreenSmallEnergy

The diagonal two-form test and the norms of the one-form sources, L5752–L5755 and
L5829–L5844.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenEnergy

open FormCalc Bg

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private theorem labelMul_of_class {p : ℕ} {Φ : (Fin p → ι) → ℝ}
    {V W : FormSp ℝ ν p} {v w : Config ι n → Idx ι n p → ℝ}
    (hV : IsClass V v) (hW : IsClass W w)
    (h : ∀ q I, w q I = Φ (labels I) * v q I) : IsLabelMul Φ V W := by
  filter_upwards [hV, hW] with q hv hw I
  rw [hw, hv]
  change (Real.sqrt (p.factorial : ℝ))⁻¹ * w q I =
    (Φ (labels I) : ℝ) * ((Real.sqrt (p.factorial : ℝ))⁻¹ * v q I)
  rw [h]
  ring

/-- If a cutoff kills each component of a representative, it kills the L² class. -/
theorem cutOne_eq_zero (φ : ι → ℝ) {V : FormSp ℝ ν 1}
    {v : Config ι n → Idx ι n 1 → ℝ} (hV : IsClass V v)
    (h : ∀ q I, φ (I 0).1 * v q I = 0) : cutOne φ V = 0 := by
  refine eq_of_labelMul (cutOne_ae φ V) (labelMul_of_class (w := fun _ _ => 0) hV ?_ ?_)
  · filter_upwards [Lp.coeFn_zero (Arr ℝ ι n 1) 2 ν] with q hq
    change (0 : Lp (Arr ℝ ι n 1) 2 ν) q = _
    rw [hq]
    apply WithLp.ofLp_injective 2
    funext I
    simp [arr]
  · intro q I
    exact (h q I).symm

/-- For a smooth rotation the squared cutoff of its derivative is the derivative
of the squared cutoff of the rotation itself. -/
theorem rotation_graph_cut [IsFiniteMeasure ν] (φ f w : ι → ℝ) (A : RotationMatrix n)
    (hA : A.transpose = -A) :
    let a := rotationForm f A
    let V := cls ν a.val
    let D := cls ν (a.ext w)
    WithLp.toLp 2 (V, D) ∈ extGraph ℝ ν w 1 ∧
      WithLp.toLp 2 (cutOne (fun x => φ x ^ 2) V, cutTwoSq φ D) ∈ extGraph ℝ ν w 1 := by
  dsimp only
  let a := rotationForm f A
  let b := rotationForm (fun x => φ x ^ 2 * f x) A
  obtain ⟨ha, had, hga⟩ := (SmoothFormClass.proof ℝ ι n 1 a w).2.2 ν
  obtain ⟨hb, hbd, hgb⟩ := (SmoothFormClass.proof ℝ ι n 1 b w).2.2 ν
  have e₁ : cutOne (fun x => φ x ^ 2) (cls ν a.val) = cls ν b.val := by
    apply eq_of_labelMul (cutOne_ae _ _)
    apply labelMul_of_class ha hb
    intro q I
    change (rotationForm (fun x => φ x ^ 2 * f x) A).val q I =
      φ (I 0).1 ^ 2 * (rotationForm f A).val q I
    rw [rotationForm_val _ A hA, rotationForm_val _ A hA]
    simp only [rotArr, oneArr]
    ring
  have e₂ : cutTwoSq φ (cls ν (a.ext w)) = cls ν (b.ext w) := by
    apply eq_of_labelMul (cutTwoSq_ae _ _)
    apply labelMul_of_class had hbd
    intro q J
    change (rotationForm (fun x => φ x ^ 2 * f x) A).ext w q J =
      cutoffTwo φ (labels J) ^ 2 * (rotationForm f A).ext w q J
    rw [rotationForm_ext_mul, cutoffTwo_sq]
    by_cases hJ : (J 0).1 = (J 1).1
    · simp only [labels, hJ]
      ring
    · rw [rotationForm_ext_offdiag _ _ _ _ _ hJ, mul_zero, mul_zero]
  exact ⟨hga, by rw [e₁, e₂]; exact hgb⟩

/-- The rotation profile used in both estimates. -/
@[expose] def indicatorProfile [DecidableEq ι] (D : Finset ι) (x : ι) : ℝ := if x ∈ D then 1 else 0

theorem screenRotation_eq [DecidableEq ι] (D : Finset ι) {β : ℝ} (_hβ : 0 < β)
    (s : ι → ℝ) (A : RotationMatrix n) (hA : A.transpose = -A) :
    screenRotation ν β s D A =
      cls ν (rotationForm (fun x => indicatorProfile D x / (s x / √β)) A).val := by
  rw [rotationForm_val _ A hA]
  change cls ν (rotArr (fun x => if x ∈ D then √β / s x else 0) (fun _ => A)) = _
  apply congrArg (fun f : ι → ℝ => cls ν (rotArr f (fun _ => A)))
  funext x
  by_cases hx : x ∈ D
  · rw [indicatorProfile, ite_eq_left hx, ite_eq_left hx, one_div, inv_div]
  · simp [indicatorProfile, hx]

/-- The norm of the degree-one cutoff is the weighted site energy. -/
theorem cutOne_norm_sq (φ : ι → ℝ) (V : FormSp ℝ ν 1) :
    ‖cutOne φ V‖ ^ 2 = ∑ x, φ x ^ 2 * siteEnergy V x := by
  have h := eq_of_labelMul (cutOne_ae φ V)
    (labelMul_ae (fun l => φ (l 0)) (cutoffOne_perm φ) V)
  rw [h, cutoffOne_norm_sq]

/-- Control the cutoff norm from component bounds and the total mass of the law. -/
theorem cutOne_norm_le [IsFiniteMeasure ν] {V : FormSp ℝ ν 1}
    {v : Config ι n → Idx ι n 1 → ℝ} (hV : IsClass V v) (φ B : ι → ℝ)
    (h : ∀ q I, (φ (I 0).1 * v q I) ^ 2 ≤ B (I 0).1) :
    ‖cutOne φ V‖ ^ 2 ≤ (n : ℝ) * (∑ x, B x) * (ν Set.univ).toReal := by
  rw [cutOne_norm_sq, sum_weighted_siteEnergy]
  have he :
      (∑ I : Idx ι n 1, B (I 0).1) = (n : ℝ) * ∑ x, B x := by
    rw [← sum_first (fun I : Idx ι n 1 => B (I 0).1)]
    simp [← Finset.mul_sum]
  have hi : Integrable (fun q : Config ι n => ∑ I : Idx ι n 1,
      φ (I 0).1 ^ 2 * (V.val q I) ^ 2) ν :=
    integrable_finsetSum _ fun I _ => (coordMemLp V I).integrable_sq.const_mul _
  have hconst :
      (∫ _ : Config ι n, (n : ℝ) * ∑ x, B x ∂ν) =
        (n : ℝ) * (∑ x, B x) * (ν Set.univ).toReal := by
    rw [integral_const, smul_eq_mul, measureReal_def, mul_comm]
  rw [← hconst]
  refine integral_mono_ae hi (integrable_const _) ?_
  filter_upwards [hV] with q hq
  rw [← he]
  refine Finset.sum_le_sum fun I _ => ?_
  change φ (I 0).1 ^ 2 * ((V : Config ι n → Arr ℝ ι n 1) q I) ^ 2 ≤ _
  rw [hq]
  simpa only [arr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one, RCLike.ofReal_one,
    one_mul, mul_pow] using h q I

end

end SigmaModel.ScreenEnergy
