module

public import SigmaModel.Statements.Screen.Printed
import SigmaModel.Proofs.Screen.HoleLabel.Rotation
import SigmaModel.Proofs.FormCalc.Subdivision.CostSubWeighted
import SigmaModel.Proofs.FormCalc.Subdivision.SpeedScale
import SigmaModel.Proofs.FormCalc.Cost.Box
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
# The second assertion of l.scr.local (L5777-L5783)

Subdivision with the weight on `P` (e.cost.sub), monotonicity in the speeds and scaling of the
minimum by the coefficient of each cell.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

open FormCalc ScreenHoleLabelEnergy

private theorem box_scale {n t w : ℕ} (hn : 0 < n) (β r : ℝ)
    (hβ : 0 < β) (hr : 0 < r) (E : Finset (Site t w)) (hE : E.Nonempty)
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : Site t w → ℝ) (a : ℝ) (hf : ∀ x ∈ E, f x = a) :
    minCost (fun _ : E => r / √β) (boxCls β E (rotArr f fun _ => A) η) =
      a ^ 2 * (E.card * rotCost (condLaw β E η) (β / r ^ 2) A) := by
  let U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ := rotArr (fun _ => 1) fun _ => A
  let ν := condLaw β E η
  let V := boxCls β E U η
  have hV : IsClass V (boxArr E U η) := (BoxCost.proof n t w hn β r hβ hr E hE η A hA).1
  have hw : boxArr E (rotArr f fun _ => A) η = a • boxArr E U η := by
    funext q J
    simp [U, boxArr, rotArr, oneArr, hf _ (J 0).1.property]
  have hae : IsClass (a • V) (boxArr E (rotArr f fun _ => A) η) := by
    rw [hw]
    filter_upwards [Lp.coeFn_smul a V.val, hV] with q hq hq'
    change (a • V.val) q = _
    rw [hq]
    change a • V.val q = _
    rw [show V.val q = arr (boxArr E U η q) from hq']
    apply PiLp.ext
    intro J
    simp [arr, mul_left_comm]
  have hm := FormCalc.Subdivision.class_memLp hae
  have hcls : boxCls β E (rotArr f fun _ => A) η = a • V := by
    apply Subtype.ext
    apply Lp.ext
    have hfib : ∀ᵐ q ∂ν, arr (boxArr E (rotArr f fun _ => A) η q) ∈ fibre ℝ q 1 := by
      filter_upwards [hae, (a • V).property] with q hq hfib
      rwa [← hq]
    exact ((Bg.FieldClass.proof ℝ E n 1 ν).1 _ hm hfib).trans hae.symm
  have he := (BoxCost.proof n t w hn β r hβ hr E hE η A hA).2.1
  rw [hcls, he]
  change ‖minPair (extGraph ℝ ν (fun _ => r / √β) 1) (a • V)‖ ^ 2 =
    a ^ 2 * ‖minPair (extGraph ℝ ν (fun _ => r / √β) 1) V‖ ^ 2
  unfold minPair
  rw [show WithLp.toLp 2 (a • V, (0 : FormSp ℝ ν 2)) =
    a • WithLp.toLp 2 (V, (0 : FormSp ℝ ν 2)) by
      apply WithLp.ofLp_injective 2
      simp]
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem box_rot {n t w : ℕ} {Q : Finset (Site t w)} (η : Config (Site t w) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    boxArr Q (rotArr (𝕜 := ℝ) f fun _ => A) η = rotArr (fun x : Q => f x) fun _ => A := by
  funext q I
  simp [boxArr, rotArr, oneArr, glue, (I 0).1.property]

theorem ScreenLocalCost.proof : ScreenLocalCost.Stmt := by
  classical
  intro n t w hn β h hβ hh X P η K hK hKP I _ E hdis hE s hs c f hf hz A hA ν cost
  have hβ' : 0 < √β := Real.sqrt_pos.2 hβ
  have : IsFiniteMeasure (condLaw β X η) := by
    have := isProbabilityMeasure_condLaw hn β X η
    infer_instance
  have hdens : Continuous fun q : Config X n => Real.exp (-K (ambient q)) := by
    refine Real.continuous_exp.comp (hK.continuous.neg.comp ?_)
    exact continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (hdens.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  -- one application for each choice of the amplitudes and of the speeds
  have sub (g sp : Site t w → ℝ) (hg : ∀ x, (∀ i, x ∉ E i) → g x = 0) :=
    CostSubWeighted.proof ℝ n t w hn β X η P K hK hKP I E hdis
      (fun i => ⟨(hE i).1, (hE i).2.1⟩) sp (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      (rotArr g fun _ => A) (continuous_rot A g).measurable
      (fun q J hJ => by simp [rotArr, oneArr, hg _ hJ])
      (by
        rw [box_rot]
        exact (continuous_arr (continuous_rot A fun x : X => g x)).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  simp only [one_mul] at sub
  -- the costs at the constant speed are integrable
  have hint : ∀ i, Integrable (cost i) ν := by
    intro i
    have hi := (sub (fun x => if ∃ i, x ∈ E i then 1 else 0) (fun _ => h / √β)
      (fun x hx => by simp [show ¬ ∃ i, x ∈ E i from fun ⟨i, hi⟩ => hx i hi])).1 i
    have he (q : Config X n) := box_scale hn β h hβ hh (E i) (hE i).2.2 (glue X q η) A hA
      (fun x => if ∃ i, x ∈ E i then 1 else 0) 1
      (fun x hx => by simp [show ∃ j, x ∈ E j from ⟨i, hx⟩])
    simp only [he, one_pow, one_mul] at hi
    have hc : ((E i).card : ℝ) ≠ 0 := by exact_mod_cast (hE i).2.2.card_ne_zero
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hi
  refine ⟨hint, ?_⟩
  obtain ⟨hi, hb⟩ := sub f (fun x => s x / √β) hz
  -- larger speeds cost less
  have cell (i : I) (q : Config X n) :
      h ^ 2 * minCost (fun x : E i => s x / √β) (boxCls β (E i) (rotArr f fun _ => A)
        (glue X q η)) ≤ β * (c i ^ 2 * ((E i).card * cost i q)) := by
    let μ := condLaw β (E i) (glue X q η)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_condLaw hn β (E i) (glue X q η)
    let sp := fun x : E i => s x / √β
    have hS := SpeedScale.proof ℝ (E i) n μ sp (h / √β) (by positivity)
      (fun x => div_le_div_of_nonneg_right (hs i x x.property) hβ'.le) _ _
      (rotation_multiplier μ A hA (fun _ => c i) fun x => (sp x)⁻¹)
    have h1 : boxCls β (E i) (rotArr f fun _ => A) (glue X q η) =
        cls μ (rotArr (fun x : E i => (sp x)⁻¹ * c i) fun _ => A) := by
      unfold boxCls
      rw [box_rot]
      congr 2
      funext x
      rw [hf i x x.property, inv_div, mul_comm]
    have h2 := box_scale hn β h hβ hh (E i) (hE i).2.2 (glue X q η) A hA (fun _ => c i) (c i)
      fun _ _ => rfl
    unfold boxCls at h2
    rw [box_rot] at h2
    rw [← h1, h2, div_pow, Real.sq_sqrt hβ.le, div_mul_eq_mul_div, div_le_iff₀ hβ] at hS
    linarith
  calc
    _ ≤ h ^ 2 * ∑ i, ∫ q, minCost (fun x : E i => s x / √β) (boxCls β (E i) (rotArr f fun _ => A)
        (glue X q η)) ∂ν := mul_le_mul_of_nonneg_left hb (sq_nonneg h)
    _ = ∑ i, ∫ q, h ^ 2 * minCost (fun x : E i => s x / √β) (boxCls β (E i) (rotArr f fun _ => A)
        (glue X q η)) ∂ν := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    _ ≤ ∑ i, ∫ q, β * (c i ^ 2 * ((E i).card * cost i q)) ∂ν :=
      Finset.sum_le_sum fun i _ => integral_mono ((hi i).const_mul _)
        ((((hint i).const_mul _).const_mul _).const_mul _) (cell i)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_const_mul, integral_const_mul]

end SigmaModel
