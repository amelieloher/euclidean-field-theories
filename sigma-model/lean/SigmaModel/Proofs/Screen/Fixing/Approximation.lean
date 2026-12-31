module

public import SigmaModel.Proofs.Screen.Fixing.Fibres
import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth approximation of exterior choices
Bounded smooth functions of spin polynomials approximate exterior indicators.
Their active derivatives vanish in the integrated graph norm of `ScreenFixDual`, L5820–L5822.
-/

public section

open MeasureTheory Filter
open scoped ENat Topology

namespace SigmaModel.ScreenFixing

open Bg FormCalc

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

variable {n t w : ℕ} {X I : Finset (Site t w)}

private def clip (r : ℝ) : ℝ := r ^ 2 / (r ^ 2 + (r - 1) ^ 2)

private theorem clip_den (r : ℝ) : 0 < r ^ 2 + (r - 1) ^ 2 := by
  nlinarith [sq_nonneg (r - 1 / 2)]

private theorem clip_smooth : ContDiff ℝ smoothOrder clip :=
  (contDiff_id.pow 2).div ((contDiff_id.pow 2).add ((contDiff_id.sub contDiff_const).pow 2))
    fun r => (clip_den r).ne'

private theorem clip_norm (r : ℝ) : ‖clip r‖ ≤ 1 := by
  rw [clip, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (clip_den r).le),
    div_le_one (clip_den r)]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem clip_indicator (P : Prop) [Decidable P] :
    clip (if P then 1 else 0) = (if P then 1 else 0) := by
  split <;> norm_num [clip]

private def coordMap (X : Finset (Site t w)) (S : Finset {x : Site t w // x ∉ I}) :
    (X → Amb n) →L[ℝ] (S × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if hx : (j.1.val : Site t w) ∈ X then
      EuclideanSpace.proj j.2 ∘L ContinuousLinearMap.proj ⟨j.1.val, hx⟩
    else 0

private def fixedCoord (X : Finset (Site t w)) (η : Config (Site t w) n)
    (S : Finset {x : Site t w // x ∉ I}) (j : S × Fin n) : ℝ :=
  if (j.1.val : Site t w) ∈ X then 0 else (η j.1.val : Amb n) j.2

private theorem coordMap_frame (S : Finset {x : Site t w // x ∉ I})
    (q : Config X n) {x : X} (hx : (x : Site t w) ∈ I) (i : Fin n) :
    coordMap X S (frame q (x, i)) = 0 := by
  classical
  funext j
  have hne : (j.1.val : Site t w) ≠ (x : Site t w) := fun h => j.1.val.2 (h ▸ hx)
  by_cases hj : (j.1.val : Site t w) ∈ X
  · have hne' : (⟨j.1.val, hj⟩ : X) ≠ x := fun h => hne (congrArg Subtype.val h)
    simp only [coordMap, ContinuousLinearMap.pi_apply, dite_eq_left hj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
    have hv : frame q (x, i) ⟨j.1.val, hj⟩ = 0 :=
      by simp [frame, ambFrame, Pi.single, Function.update, hne']
    rw [hv, map_zero]
  · simp [coordMap, hj]

private theorem polyEval_smooth {A : Type} [Fintype A] (p : MvPolynomial A ℝ) :
    ContDiff ℝ smoothOrder (fun v : A → ℝ => p.eval v) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) i).contDiff

private def ambientClip (X : Finset (Site t w)) (η : Config (Site t w) n)
    (S : Finset {x : Site t w // x ∉ I}) (p : MvPolynomial (S × Fin n) ℝ)
    (u : X → Amb n) : ℝ :=
  clip (p.eval (coordMap X S u + fixedCoord X η S))

private theorem ambientClip_smooth (η : Config (Site t w) n)
    (S : Finset {x : Site t w // x ∉ I}) (p : MvPolynomial (S × Fin n) ℝ) :
    ContDiff ℝ smoothOrder (ambientClip X η S p) :=
  (clip_smooth.comp (polyEval_smooth p)).comp ((coordMap X S).contDiff.add contDiff_const)

private theorem ambientClip_frozen (η : Config (Site t w) n)
    (S : Finset {x : Site t w // x ∉ I}) (p : MvPolynomial (S × Fin n) ℝ)
    (q : Config X n) (x : X) (hx : (x : Site t w) ∈ I) (i : Fin n) :
    fderiv ℝ (ambientClip X η S p) (ambient q) (frame q (x, i)) = 0 := by
  let A := coordMap (n := n) X S
  have hA : HasFDerivAt (fun u => A u + fixedCoord X η S) A (ambient q) :=
    A.hasFDerivAt.add_const _
  have hd := ((clip_smooth.comp (polyEval_smooth p)).differentiable (by simp)
    (A (ambient q) + fixedCoord X η S)).hasFDerivAt.comp (ambient q) hA
  change fderiv ℝ ((clip ∘ fun v => p.eval v) ∘ fun u => A u + fixedCoord X η S)
    (ambient q) (frame q (x, i)) = 0
  have hz : A (frame q (x, i)) = 0 := coordMap_frame S q hx i
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hz, map_zero]

private theorem ambientClip_value (η : Config (Site t w) n)
    (S : Finset {x : Site t w // x ∉ I}) (p : MvPolynomial (S × Fin n) ℝ) (q : Config X n) :
    ambientClip X η S p (ambient q) = clip (spinPolynomial S p (exterior I (glue X q η))) := by
  unfold ambientClip spinPolynomial
  apply congrArg clip
  apply congrArg (fun v => MvPolynomial.eval v p)
  funext j
  by_cases hj : (j.1.val : Site t w) ∈ X <;>
    simp [coordMap, fixedCoord, ambient, exterior, glue, hj]

/-- Smooth bounded approximants to a measurable exterior indicator. -/
theorem approximate_exterior_indicator (ν : Measure (Config X n)) [IsFiniteMeasure ν]
    (I : Finset (Site t w)) (η : Config (Site t w) n)
    (P : Set (ExteriorSpins I n)) (hP : MeasurableSet P) :
    ∃ b : ℕ → (X → Amb n) → ℝ,
      (∀ k, ContDiff ℝ smoothOrder (b k)) ∧
      (∀ k q, ‖b k (ambient q)‖ ≤ 1) ∧
      (∀ k q (x : X), (x : Site t w) ∈ I → ∀ i,
        fderiv ℝ (b k) (ambient q) (frame q (x, i)) = 0) ∧
      ∀ᵐ q ∂ν, Tendsto (fun k => b k (ambient q)) atTop
        (𝓝 (P.indicator (fun _ => (1 : ℝ)) (exterior I (glue X q η)))) := by
  classical
  let e := fun q : Config X n => exterior I (glue X q η)
  let m := ν.map e
  have he : Measurable e :=
    ((continuous_pi fun x => continuous_apply (x : Site t w) :
      Continuous (exterior I : Config (Site t w) n → ExteriorSpins I n)).comp
        (continuous_glue X η)).measurable
  let F := P.indicator (fun _ => (1 : ℝ))
  have hF : MemLp F 2 m := (memLp_const (1 : ℝ)).indicator hP
  have hε (k : ℕ) : 0 < (1 : ℝ) / (↑k + 1) := by positivity
  choose S p hp using fun k : ℕ =>
    PolyDense.proof {x : Site t w // x ∉ I} ℝ n m F hF _ (hε k)
  have hnorm : Tendsto
      (fun k => eLpNorm (spinPolynomial (S k) (p k) - F) 2 m) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / (↑k + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
    · exact fun _ => bot_le
    · exact fun k => (hp k).le
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hnorm
  obtain ⟨ns, _, ha⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨fun k => ambientClip X η (S (ns k)) (p (ns k)),
    fun k => ambientClip_smooth η _ _, fun k q => clip_norm _,
    fun k q x hx i => ambientClip_frozen η _ _ q x hx i, ?_⟩
  filter_upwards [ae_of_ae_map he.aemeasurable ha] with q hq
  simp only [ambientClip_value]
  have hl := (clip_smooth.continuous.tendsto (F (e q))).comp hq
  have hfix : clip (F (e q)) = F (e q) := by
    simpa [F, Set.indicator_apply] using clip_indicator (e q ∈ P)
  rw [hfix] at hl
  exact hl

end

end SigmaModel.ScreenFixing
