module

public import SigmaModel.Proofs.Cal.CancelContraction.FineTest
public import SigmaModel.Proofs.Cal.CancelContraction.LawBounds
public import SigmaModel.Proofs.Cal.CancelContraction.Generator
public import SigmaModel.Proofs.Cal.CancelContraction.IntegralErrors
public import SigmaModel.Proofs.Replace.Spread.EnergyBounds

/-!
# Differentiation and first-moment bounds for one child, P2:L4944–4956
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Bg Grad MeasureTheory

/-- The spin readout error is integrable under any probability law of spin fields. -/
theorem spin_error_integrable {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (q : Ω → Config X n)
    (hq : Measurable q) (T : X → Amb n) (x : X) :
    Integrable (fun z => ‖(q z x : Amb n) - T x‖) μ := by
  have hc : Continuous fun u : Config X n => ‖(u x : Amb n) - T x‖ := by fun_prop
  refine Integrable.of_bound (hc.measurable.comp hq).aestronglyMeasurable (1+‖T x‖) ?_
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by simp)

variable {d L R mesh : ℕ} {H β D₀ : ℝ}
local notation "sch" => Schedule.mk (d+1) L H β D₀ R mesh
variable {hs : Schedule.Valid sch} {i : Fin (Schedule.J sch)} {l m : ℕ}

/-- Derivative bound for one child before absorbing the patch powers. The harmonic term
and the velocity error use the same lift as the clipped remainder. -/
theorem child_derivative (hs : Schedule.Valid sch) (i : Fin (Schedule.J sch)) :
    let s := sch
    let g := s.grid hs true i
    ∀ {S : SmoothTests s l} {χ : PassProfile 1 2}
    {x : g.X} {W : ConditionalData g d} {T η A K b U a C CR CH c₀ : ℝ}
    (_hready : ReadyLaw W T η A K)
    (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hCR : 0 ≤ CR) (_hCH : 0 ≤ CH) (_ha : 0 ≤ a)
    (_hH : ∀ e : Sph (d+1), ‖fderiv ℝ (harmonic l) (e : Amb (d+1))‖ ≤ CH)
    (_hrot : ∀ {X : Type} [Fintype X] (G : Config X (d+1) → SpinTensor (d+1) l)
      (q : Config X (d+1)) (M : Amb (d+1) →L[ℝ] Amb (d+1)) (hM : SpinSkew M),
      DifferentiableAt ℝ (normalizedExtension G) (ambientConfig q) →
      (∀ t, G (rotConfig (rotationExpIso M hM t) q) = tensorRot (rotationExpIso M hM t) (G q)) →
      ‖fderiv ℝ (normalizedExtension G) (ambientConfig q) (fun z => M (q z))‖ ≤ CR*‖M‖*‖G q‖)
    (_hc : |S.coeff i.castSucc x| ≤ c₀)
    (_hf : FineTest hs S χ i.castSucc x m (b^(-(1/4 : ℝ))) a C)
    (_hb : 1 ≤ b) (_hbW : b/T ≤ W.b) (_hεη : b^(-(1/4 : ℝ)) ≤ η)
    (V : Config g.Y (d+1)) (_hV : V ∈ chart W.tests.τ)
    (_hshort : ∀ e, chord V e ≤ 3*b^(-(1/4 : ℝ)))
    (w : g.Y → Amb (d+1)) (_hw : Tangent V w) (_hU : 0 ≤ U) (_hwU : ∀ Y, ‖w Y‖ ≤ U)
    (_hwg : ∀ Y, ‖w Y‖ ≤ 1 + (siteDist (g.index x) Y : ℝ)),
    let ε := b^(-(1/4 : ℝ))
    let N := ((ball x m).card : ℝ)
    let k := A / g.L
    let P := fun V' => ∫ q, S.cutoff hs χ i.castSucc x m ε q ∂compactResidual W V'
    ContDiffAt ℝ 1 (normalizedExtension P) (ambientConfig V) ∧
      ‖fderiv ℝ (normalizedExtension P) (ambientConfig V) w‖ ≤
        a*k + CR*A*(12*m*ε*a) + c₀*CH*A +
          (8*C*a*k*m/ε)*(N*(K*b^(-(1/2 : ℝ)))) + (C*a+c₀*CH)*(N*(K*U*ε)) := by
  intro s g S χ x W T η A K b U a C CR CH c₀ hready hA hC hCR hCH ha hH hrot hc hf
    hb hbW hεη V hV hshort w hw hU hwU hwg ε N k P
  have : NeZero (s.sideAt true i.castSucc) := s.levelNeZero hs true i.castSucc
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans hc
  have hk : 0 ≤ k := by dsimp [k]; positivity
  obtain ⟨E, u, ν, rate, B, c, hν, hreg, hmom⟩ := hready.lift b hb hbW V hV hshort w hw U hU hwU
  have : IsProbabilityMeasure ν := hν.1
  have hV' : V ∈ chart (2*W.tests.τ) := fun e =>
    (hV e).trans_le (by linarith [hreg.tau_pos])
  have hD := coupled_derivative_tensor hreg hV' hν _ hf.cutoff_smooth
  refine ⟨hD.1, ?_⟩
  rw [hD.2.2]
  let M := meanGenerator W V w x
  obtain ⟨hM, hMA, hrel⟩ := hready.relative V w x hwg
  let q (z : EuclidCoords g.X d × Grad.SpinVelocity g d) := z.2.1
  let Z (z : EuclidCoords g.X d × Grad.SpinVelocity g d) := z.2.2
  let f z r := ‖(q r z : Amb (d+1)) - W.pred V z‖
  let e z r := ‖Z r z - meanGenerator W V w z (q r z : Amb (d+1))‖
  have hmem : x ∈ ball x m := Replace.centre_mem_ball x m
  refine norm_integral_le_local_errors hD.2.1 (ball x m) f e
    (fun z _ => spin_error_integrable q (measurable_fst.comp measurable_snd) _ z)
    (fun z _ => (hmom z).2.1) (by positivity) (by positivity)
    (fun z _ => (hmom z).1) (fun z _ => (hmom z).2.2) ?_
  filter_upwards [hν.2.2.2.1] with r hr
  have hcomm : ‖fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i.castSucc x m ε))
      (ambientConfig (q r)) (fun z => M (q r z))‖ ≤ CR*A*(12*m*ε*a) := by
    refine (hrot _ (q r) M hM ((hf.smooth (q r)).differentiableAt one_ne_zero)
      (fun t => hf.rotate _ _)).trans ?_
    gcongr
    exact hf.size (q r)
  have hbonds : ∀ j ∈ internalBonds hs i.castSucc x m,
      ‖W.pred V j.1 - W.pred V j.tip‖ ≤ ε/2 :=
    fun j _ => hready.bonds hε.le hεη V hshort j
  have hr' : ∀ z : s.LevelSite true i.castSucc,
      inner ℝ (q r z : Amb (d+1)) (Z r z) = 0 := hr
  exact hf.cutoff_pointwise ha hC hε hk hCH hc (q r) (Z r) hr' (hH (q r x))
    M (meanGenerator W V w) rfl hMA (meanGenerator_skew W V w)
    (hrel (q r)) (W.pred V) hbonds hcomm hmem

end SigmaModel.CalCancelContraction

