module

public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Defs.FormCalc.Box
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Labels and measurable pairings for ScreenInterior

Multiplication on one-form labels and conditional pairings in L6015–L6022.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenInterior

open FormCalc Bg

noncomputable section

private theorem arr_one_apply {ι : Type} [Fintype ι] {n : ℕ} (W : Idx ι n 1 → ℝ)
    (I : Idx ι n 1) : arr W I = W I := by
  change (((√((1 : ℕ).factorial : ℝ))⁻¹ : ℝ) : ℝ) * W I = W I
  simp

private def labelMap {ι : Type} [Fintype ι] {n : ℕ} (χ : ι → ℝ) :
    Arr ℝ ι n 1 →L[ℝ] Arr ℝ ι n 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => arr fun I => χ (I 0).1 * v I
      map_add' := by
        intro u v
        apply PiLp.ext
        intro I
        simp only [arr_one_apply, PiLp.add_apply, mul_add]
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro I
        simp only [arr_one_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }

/-- Every real site cutoff defines a one-form multiplier. -/
theorem exists_labelMul {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (χ : ι → ℝ) (Y : FormSp ℝ ν 1) :
    ∃ Y' : FormSp ℝ ν 1, IsLabelMul (fun l => χ (l 0)) Y Y' := by
  let W (q : Config ι n) (I : Idx ι n 1) := χ (I 0).1 * Y.val q I
  have hm : MemLp (fun q => arr (W q)) 2 ν :=
    (labelMap χ).comp_memLp' (Lp.memLp Y.val)
  have hf : ∀ᵐ q ∂ν, arr (W q) ∈ fibre ℝ q 1 := by
    filter_upwards [Y.property] with q hq
    refine ⟨fun _ k l hkl => (hkl (Subsingleton.elim k l)).elim, ?_⟩
    intro I k x
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    have he (i : Fin n) : (Function.update I 0 (x, i) 0).1 = x := by simp
    simp only [arr_one_apply, W, he, mul_left_comm _ (χ x), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hq.2 I 0 x)
  refine ⟨cls ν W, ?_⟩
  filter_upwards [(FieldClass.proof ℝ ι n 1 ν).1 W hm hf] with q hq
  intro I
  change (cls ν W).val q I = W q I
  rw [show (cls ν W).val q = arr (W q) from hq, arr_one_apply]

/-- A cutoff can be moved to the source in an inner product even for projected arrays. -/
theorem label_pair {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (χ : ι → ℝ) (Y Y' : FormSp ℝ ν 1) (hY : IsLabelMul (fun l => χ (l 0)) Y Y')
    (W : Config ι n → Idx ι n 1 → ℝ) (hW : MemLp (fun q => arr (W q)) 2 ν) :
    ⟪cls ν W, Y'⟫_ℝ = ⟪cls ν (fun q I => χ (I 0).1 * W q I), Y⟫_ℝ := by
  classical
  let W' (q : Config ι n) (I : Idx ι n 1) := χ (I 0).1 * W q I
  have hW' : MemLp (fun q => arr (W' q)) 2 ν := by
    have he (q : Config ι n) : labelMap χ (arr (W q)) = arr (W' q) := by
      apply PiLp.ext
      intro I
      change arr (fun J => χ (J 0).1 * arr (W q) J) I = arr (W' q) I
      simp only [arr_one_apply, W']
    have hm := (labelMap χ).comp_memLp' hW
    rw [show (labelMap χ) ∘ (fun q => arr (W q)) = (fun q => arr (W' q)) from
      funext he] at hm
    exact hm
  have hp (V : Config ι n → Idx ι n 1 → ℝ) (hV : MemLp (fun q => arr (V q)) 2 ν)
      (Z : FormSp ℝ ν 1) :
      ⟪cls ν V, Z⟫_ℝ = ∫ q, ⟪arr (V q), Z.val q⟫_ℝ ∂ν := by
    let v := hV.toLp (fun q => arr (V q))
    have he := (formSpace ℝ ν 1).starProjection_inner_eq_zero v Z.val Z.property
    rw [inner_sub_left, sub_eq_zero] at he
    change ⟪(cls ν V).val, Z.val⟫_ℝ = _
    rw [show (cls ν V).val = (formSpace ℝ ν 1).starProjection v by
      simp only [cls, dite_eq_left hV, Submodule.starProjection_apply, v]]
    rw [← he, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hV.coeFn_toLp] with q hq
    change ⟪v q, Z.val q⟫_ℝ = _
    rw [hq]
  rw [hp W hW Y', hp W' hW' Y]
  apply integral_congr_ae
  filter_upwards [hY] with q hq
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, arr_one_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [show Y'.val q I = χ (I 0).1 * Y.val q I from hq I]
  unfold W'
  ring

/-- Pairing against a one-form supported where the cutoff vanishes gives zero. -/
theorem label_pair_zero {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (χ : ι → ℝ) (Y Y' Z : FormSp ℝ ν 1) (hY : IsLabelMul (fun l => χ (l 0) ^ 2) Y Y')
    (hZ : ∀ᵐ q ∂ν, ∀ I : Idx ι n 1, χ (I 0).1 ≠ 0 → Z.val q I = 0) :
    ⟪Y', Z⟫_ℝ = 0 := by
  change ⟪Y'.val, Z.val⟫_ℝ = 0
  rw [L2.inner_def]
  have h0 : (∫ _ : Config ι n, (0 : ℝ) ∂ν) = 0 := integral_zero _ _
  rw [← h0]
  apply integral_congr_ae
  filter_upwards [hY, hZ] with q hq hz
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  apply Finset.sum_eq_zero
  intro I _
  by_cases hi : χ (I 0).1 = 0
  · rw [show Y'.val q I = χ (I 0).1 ^ 2 * Y.val q I from hq I, hi]
    simp
  · rw [hz I hi, zero_mul]

/-- Conditional volumes form a Markov kernel on the full spin space. -/
@[expose] def conditionalKernel {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (X : Finset (Site t w)) : Kernel (Config (Site t w) n) (Config X n) := by
  refine ⟨condLaw β X, ?_⟩
  have he : Measurable (exterior X : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)
  let hex := CondLawKernel.proof n t w hn β X
  rw [show condLaw β X = hex.choose ∘ exterior X from
    funext fun η => (hex.choose_spec.2 η).symm]
  exact hex.choose.measurable.comp he

theorem conditionalKernel_apply {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (X : Finset (Site t w)) (η : Config (Site t w) n) :
    conditionalKernel hn β X η = condLaw β X η := rfl

instance {n t w : ℕ} (hn : 0 < n) (β : ℝ) (X : Finset (Site t w)) :
    IsMarkovKernel (conditionalKernel (n := n) hn β X) :=
  ⟨fun η => isProbabilityMeasure_condLaw hn β X η⟩

/-- A rotation array restricted to the conditional volume is jointly continuous. -/
theorem continuous_rotation_box {n t w : ℕ} (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    Continuous fun z : Config (Site t w) n × Config X n => arr
      (boxArr X (rotArr f (fun _ => A)) z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun I => ?_
  simp only [boxArr, rotArr, oneArr, RCLike.ofReal_real_eq_id, id_eq]
  simp_rw [glue_of_mem _ _ (I 0).1.property]
  refine continuous_const.mul (continuous_const.mul ?_)
  exact (PiLp.continuous_apply 2 _ _).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp
      (continuous_subtype_val.comp ((continuous_apply (I 0).1).comp continuous_snd)))

theorem labelMul_complement {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (χ : ι → ℝ) (Y Y' : FormSp ℝ ν 1) (hY : IsLabelMul (fun l => χ (l 0)) Y Y') :
    IsLabelMul (fun l => 1 - χ (l 0)) Y (Y - Y') := by
  filter_upwards [hY, Lp.coeFn_sub Y.val Y'.val] with q hq hs
  intro I
  change (Y.val - Y'.val) q I = (1 - χ (I 0).1) * Y.val q I
  rw [hs]
  change (Y.val q - Y'.val q) I = _
  rw [PiLp.sub_apply, show Y'.val q I = χ (I 0).1 * Y.val q I from hq I]
  ring

end

end SigmaModel.ScreenInterior
