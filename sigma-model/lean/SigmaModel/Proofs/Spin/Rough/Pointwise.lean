module

public import SigmaModel.Proofs.Spin.Rough.Kinetic
public import SigmaModel.Proofs.Spin.Rough.Poly
public import SigmaModel.Proofs.Spin.Rough.Smooth
import SigmaModel.Proofs.Loc.Near.ExponentParts
import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the restored and rough actions for `SpinRoughAction`

L3267–L3274. The kinetic, polynomial, and smooth errors add after taking a single rotation
derivative. Only the smooth comparison needs the load bound on the period discrepancies.
-/

public section

open MeasureTheory
namespace SigmaModel.SpinRough

open LocNear LocScore

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

private theorem fold_main (K : StepRules) (i : ℕ) (b σ : ℝ) (κ : Lattice → ℝ) (q : Config G n) :
    spinActionFold T (spinActionMain K i σ b κ) q =
      cutEnergy T b σ κ q + truncatedPoly T K i b σ q := by
  classical
  unfold spinActionFold spinActionMain cutEnergy truncatedPoly polynomialPart polygonOrder
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, polyLength,
    show ∀ x : Site 0 0, euclNorm (toLattice x) = √(sqNorm x) from fun _ => rfl,
    map_add, T.proj_lift]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rfl

private theorem restored_parts (K : StepRules) (i : ℕ) (b u rad : ℝ) (F : TermFamily ℝ n G)
    (base q : Config G n) :
    locExponent T K i b u F true rad base q = -b * restoredKinetic T K.geom i q -
      polynomialPart T (K.poly i) b K.sym
        (fun p o d => polyShort T K u base p o d ∧ polyWithin T K rad p o d) q -
      frozenSmooth T F u (LocWithin T rad) base q := by
  rw [locExponent_parts]
  unfold kineticPart restoredKinetic
  simp only [Bool.true_or, ite_true, one_mul, true_implies]
  simp_rw [add_div]

omit [AddCommGroup G] [Fintype G] in
private theorem scalar_site_deriv (x : G) (O : Amb n →L[ℝ] Amb n)
    (q : Config G n) (f : Config G n → ℝ)
    (h : ContDiff ℝ 1 (fun t => f (locSpinFlow [(x, O)] t q))) :
    DifferentiableAt ℝ (fun t => f (siteCurve x O q t)) 0 := by
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  exact ((h.comp L.contDiff).differentiable (by decide)).differentiableAt

theorem score_pointwise (n : ℕ) (form : FormClass) (rates : ℕ → ℕ → ℝ)
    (hrates : ∀ p ∈ polyOrders, 0 < rates p.1 p.2) (A C₀ : ℝ)
    (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∃ B C c : ℝ, 0 < B ∧ 0 < C ∧ 0 < c ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
      (K : StepRules) (i : ℕ) (κ : Lattice → ℝ)
      (_hform : IsForm form κ) (_ha : CoefBound (K.poly i) rates A)
      (_hc₀ : 0 ≤ K.geom.c₀)
      (_hroot : EdgeCoef.IsRoot (fun z μ ν => K.geom.edge i (toPlane z) μ ν)
        κ K.geom.c₀ form.rate A)
      (F : TermFamily ℝ n G) (M r : ℕ) (b u δ σ rad R : ℝ)
      (_hF : F.IsRegular T 8 M u 64 δ) (_hb : 1 ≤ b) (_hσ : 1 ≤ σ)
      (_hu : 0 < u) (_hu' : u ≤ 1) (_huinv : u⁻¹ ≤ 2 * b)
      (_hδ : δ ≤ 1) (_hM : (M : ℝ) ≤ b) (_hrb : (r : ℝ) ≤ b)
      (_hr : ∀ P : Finset G, (T.load M P : ℝ) ≤ σ ^ 3 → 3 * (M * T.load M P) ≤ r)
      (_hRad : 4 + 4 * σ ^ 5 ≤ rad) (_hR : 6 + 6 * σ ^ 5 ≤ R)
      (_hload : 3 * (M : ℝ) * σ ^ 3 ≤ rad) (_hload' : 3 * (M : ℝ) * σ ^ 3 ≤ R)
      (U : Config G n → ℝ) (x : G) (O : Amb n →L[ℝ] Amb n),
      let w : LocWord G n := [(x, O)]
      (hw : w.IsUnit) →
      (hU : Measurable (locWordDeriv w U)) →
      (hUs : ∀ q, ContDiff ℝ 1 (fun t => U (locSpinFlow w t q))) →
      (hUb : ∀ q, |locWordDeriv w U q| ≤ C₀ * b) →
      let V := fun q => spinActionFold T (spinActionMain K i σ b κ) q +
        clippedSmooth T F M u (σ ^ 3) q
      let score := locWordDeriv w (fun q => U q - V q)
      StronglyMeasurable score ∧ (∀ q, |score q| ≤ B * b ^ 5) ∧
        ∀ q, (∀ e : EdgeOf G, (T.graphDist x e.1 : ℝ) ≤ R → ‖T.diff q e‖ < u) →
          |score q| ≤ |locWordDeriv w (fun z => U z + locExponent T K i b u F true rad q z) q| +
            C * (b ^ 5 * Real.exp (-c * σ ^ 3)) := by
  classical
  obtain ⟨C₁, c₁, hC₁, hc₁, hP⟩ := poly_trunc_control n rates hrates
  obtain ⟨C₂, hC₂, hFbound⟩ := clipped_deriv_bound
  obtain ⟨C₃, hC₃, hFtail⟩ := smooth_score_compare
  let B := C₀ + 4 * |form.upper| + C₁ * A + 342 * C₂
  let C := 1 + 4 * |form.upper| + C₁ * A + 2 * C₃
  let c := min form.rate (min c₁ 32)
  refine ⟨B, C, c, by dsimp [B]; positivity, by dsimp [C]; positivity,
    lt_min form.rate_pos (lt_min hc₁ (by norm_num)), ?_⟩
  intro G _ _ T K i κ hform ha hc₀ hroot F M r b u δ σ rad R hF hb hσ hu hu' huinv
    hδ hM hrb hr hRad hR hload hload' U x O w hw hU hUs hUb V score
  have hO := hw (x, O) (by simp [w])
  let V₁ := cutEnergy (n := n) T b σ κ
  let V₂ := truncatedPoly (n := n) T K i b σ
  let V₃ := clippedSmooth T F M u (σ ^ 3)
  have hV : V = fun q => V₁ q + V₂ q + V₃ q := by
    funext q
    simp only [V, fold_main, V₁, V₂, V₃]
  have hV₁ : Continuous V₁ := by
    unfold V₁ cutEnergy
    have hc (y : G) : Continuous (fun q : Config G n => (q y : Amb n)) :=
      continuous_subtype_val.comp (continuous_apply y)
    exact continuous_const.mul (continuous_finsetSum _ (fun j _ =>
      continuous_finsetSum _ fun z _ => continuous_const.mul ((hc j).inner (hc _))))
  have hV₂ : Continuous V₂ := by
    obtain ⟨_, _, _, _, h⟩ := polynomial_local n 1 rates hrates
    let J (p : ℕ × ℕ) (_ : G) (d : Fin p.2 → Site 0 0 × Site 0 0) := polyLength d ≤ σ ^ 5
    by_cases hq : Nonempty (Config G n)
    · obtain ⟨q⟩ := hq
      obtain ⟨f, a, hf, he, _⟩ := h T _ _ ha b hb K.sym J 0 le_rfl
        (fun _ _ _ _ _ => by unfold polyLength; positivity) Finset.univ q
      rw [show V₂ = (fun p => f (Bg.ambientConfig p) + a) from funext (fun p => he p (by simp))]
      exact (hf.continuous.comp LocDerivative.ambientConfig_continuous).add continuous_const
    · rw [continuous_iff_continuousAt]
      exact fun q => (hq ⟨q⟩).elim
  have hV₃ : Continuous V₃ := cont_clippedSmooth T hu hu' hF
  have hd1 (q : Config G n) := cut_energy_compare T hform (zero_le_one.trans hb) hσ q x O hO.1 hO.2
  have hd2 (q : Config G n) := hP T K i A b σ u rad R ha hb hσ hRad hR q x O hw
  have hd3 (q : Config G n) := hFbound T hu hu' hF r hr q x O hO.1 hO.2
  have hVd (q : Config G n) :
      DifferentiableAt ℝ (fun t => V (siteCurve x O q t)) 0 := by
    obtain ⟨_, _, _, he, _, _⟩ := hd1 q
    obtain ⟨d, hd, _⟩ := hd3 q
    rw [hV]
    exact (he.differentiableAt.add (scalar_site_deriv x O q V₂ (hd2 q).1)).add hd.differentiableAt
  have hVc : Continuous V := by
    rw [hV]
    exact (hV₁.add hV₂).add hV₃
  have hmV := continuous_score_measurable x hO.1 hVc hVd
  have hU' (q : Config G n) := (scalar_site_deriv x O q U (hUs q)).hasDerivAt
  have hscore (q : Config G n) : score q = locWordDeriv w U q - locWordDeriv w V q := by
    change locWordDeriv w (fun q => U q - V q) q = _
    rw [wordDeriv_singleton x O q _ ((hU' q).sub (hVd q).hasDerivAt),
      wordDeriv_singleton x O q U (hU' q), wordDeriv_singleton x O q V (hVd q).hasDerivAt]
  have heq : score = fun q => locWordDeriv w U q - locWordDeriv w V q := funext hscore
  have hδ₀ : 0 ≤ δ := by
    obtain ⟨a, _, H⟩ := hF.bound
    simpa using H x ∅
  refine ⟨by rw [heq]; exact hU.stronglyMeasurable.sub hmV, ?_, ?_⟩
  · intro q
    obtain ⟨_, e, _, he, heb, _⟩ := hd1 q
    obtain ⟨d, hd, hdb⟩ := hd3 q
    have hdV := (he.add (scalar_site_deriv x O q V₂ (hd2 q).1).hasDerivAt).add hd
    have heV := hdV.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t =>
      congrFun hV (siteCurve x O q t)))
    rw [hscore, wordDeriv_singleton x O q V heV,
      ← wordDeriv_singleton x O q V₂ (scalar_site_deriv x O q V₂ (hd2 q).1).hasDerivAt]
    have hh : (2 * (r : ℝ) + 1) ^ 2 ≤ 9 * b ^ 2 := by
      calc _ ≤ (3 * b) ^ 2 := by gcongr; linarith
           _ = _ := by ring
    have hdb' : |d| ≤ 342 * C₂ * b ^ 5 := by
      refine hdb.trans ?_
      rw [div_eq_mul_inv]
      calc
        _ ≤ C₂ * (9 * b ^ 2) * (19 * b ^ 2) * 1 * (2 * b) := by
          gcongr
          nlinarith [one_le_pow₀ (n := 2) hb]
        _ = _ := by ring
    have hb₅ : b ≤ b ^ 5 := by simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : 1 ≤ 5)
    have hkin : |e| ≤ 4 * b * |form.upper| :=
      heb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    refine ((abs_sub _ _).trans (add_le_add (hUb q) ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hkin (hd2 q).2.1)) hdb')))).trans ?_
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left hb₅ hC₀.le,
      mul_le_mul_of_nonneg_left hb₅ (show 0 ≤ 4 * |form.upper| by positivity),
      mul_le_mul_of_nonneg_left hb₅ (show 0 ≤ C₁ * A by positivity)]
  · intro q hq
    obtain ⟨d₁, e₁, hd₁, he₁, _, hkin⟩ := hd1 q
    obtain ⟨e₃, he₃, _⟩ := hd3 q
    let P := polynomialPart (n := n) T (K.poly i) b K.sym
      (fun p o d => polyShort T K u q p o d ∧ polyWithin T K rad p o d)
    let S := frozenSmooth T F u (LocWithin T rad) q
    obtain ⟨hp, hpb⟩ := (hd2 q).2.2 (fun e he => (hq e he).le)
    have hd₂ := (scalar_site_deriv x O q P hp).hasDerivAt
    have hd₃ := (frozen_along T hu hu' hF (LocWithin T rad) q x O hO.1 hO.2).hasDerivAt
    have hsb := hFtail T hu hu' hF hload hload' q x O hO.1 hO.2 hq he₃.differentiableAt
    have he₂ := (scalar_site_deriv x O q V₂ (hd2 q).1).hasDerivAt
    have hconv (z : Config G n) : b * restoredKinetic T K.geom i z = convEnergy T b κ z := by
      rw [restored_energy_eq T hform hc₀ hroot]
      unfold convEnergy
      ring
    have hpol (z : Config G n) := restored_parts T K i b u rad F q z
    have hExp : HasDerivAt (fun t => U (siteCurve x O q t) +
        locExponent T K i b u F true rad q (siteCurve x O q t))
        (deriv (fun t => U (siteCurve x O q t)) 0 - d₁ -
          deriv (fun t => P (siteCurve x O q t)) 0 -
          deriv (fun t => S (siteCurve x O q t)) 0) 0 := by
      refine ((hU' q).sub hd₁ |>.sub hd₂ |>.sub hd₃).congr_of_eventuallyEq ?_
      filter_upwards [] with t
      rw [hpol]
      simp only [Pi.sub_apply, ← hconv, P]
      ring
    have hvder := ((he₁.add he₂).add he₃).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun t => congrFun hV (siteCurve x O q t)))
    rw [hscore, wordDeriv_singleton x O q V hvder,
      wordDeriv_singleton x O q U (hU' q),
      wordDeriv_singleton x O q _ hExp]
    rw [wordDeriv_singleton x O q P hd₂, wordDeriv_singleton x O q V₂ he₂] at hpb
    change |locWordDeriv w S q - locWordDeriv w V₃ q| ≤ _ at hsb
    rw [wordDeriv_singleton x O q S hd₃, wordDeriv_singleton x O q V₃ he₃] at hsb
    have hE (a : ℝ) (ha : c ≤ a) (ha₀ : 0 ≤ a) :
        Real.exp (-a * σ ^ 5) ≤ Real.exp (-c * σ ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hp := pow_le_pow_right₀ hσ (by decide : 3 ≤ 5)
      nlinarith only [mul_le_mul_of_nonneg_left hp ha₀,
        mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans hσ) 3)]
    have hE' : Real.exp (-32 * σ ^ 3) ≤ Real.exp (-c * σ ^ 3) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))) (by positivity))
    have hK' := hkin.trans (mul_le_mul_of_nonneg_left
      (hE _ (min_le_left _ _) form.rate_pos.le) (by
        have h : 0 ≤ form.upper := by simpa using hform.decay ∅
        positivity))
    have hP' := hpb.trans (mul_le_mul_of_nonneg_left
      (hE _ ((min_le_right _ _).trans (min_le_left _ _)) hc₁.le) (by positivity))
    have hS' : |deriv (fun t => S (siteCurve x O q t)) 0 - e₃| ≤
        2 * C₃ * b ^ 3 * Real.exp (-c * σ ^ 3) := by
      refine hsb.trans ?_
      calc
        _ ≤ C₃ * b ^ 2 * 1 * (2 * b) * Real.exp (-c * σ ^ 3) := by gcongr
        _ = _ := by ring
    have hsum : |d₁ - e₁| + |deriv (fun t => P (siteCurve x O q t)) 0 -
          deriv (fun t => V₂ (siteCurve x O q t)) 0| +
          |deriv (fun t => S (siteCurve x O q t)) 0 - e₃| ≤
        C * (b ^ 5 * Real.exp (-c * σ ^ 3)) := by
      refine (add_le_add (add_le_add hK' hP') hS').trans ?_
      have hb₅ : b ≤ b ^ 5 := by simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : 1 ≤ 5)
      have hb₃ : b ^ 3 ≤ b ^ 5 := pow_le_pow_right₀ hb (by decide)
      dsimp [C]
      have hkinb := mul_le_mul_of_nonneg_right (le_abs_self form.upper) (by positivity :
        0 ≤ 4 * b * Real.exp (-c * σ ^ 3))
      nlinarith only [hkinb,
        mul_le_mul_of_nonneg_left hb₅ (by positivity :
          0 ≤ 4 * |form.upper| * Real.exp (-c * σ ^ 3)),
        mul_le_mul_of_nonneg_left hb₅ (by positivity : 0 ≤ C₁ * A * Real.exp (-c * σ ^ 3)),
        mul_le_mul_of_nonneg_left hb₃ (by positivity : 0 ≤ 2 * C₃ * Real.exp (-c * σ ^ 3)),
        show 0 ≤ b ^ 5 * Real.exp (-c * σ ^ 3) by positivity]
    have hadd (a b₁ c₁ d₁ e₁ f₁ g : ℝ) :
        |g - (a + b₁ + c₁)| ≤ |g - d₁ - e₁ - f₁| +
          (|d₁ - a| + |e₁ - b₁| + |f₁ - c₁|) := by
      rw [show g - (a + b₁ + c₁) = (g - d₁ - e₁ - f₁) +
        ((d₁ - a) + (e₁ - b₁) + (f₁ - c₁)) by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    exact (hadd _ _ _ _ _ _ _).trans (add_le_add le_rfl hsum)

end SigmaModel.SpinRough

