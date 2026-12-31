module

public import SigmaModel.Proofs.Grad.SourceBound.RemainderBound
public import SigmaModel.Proofs.Grad.SourceBound.Quadratic
public import SigmaModel.Statements.Grad.ResponseParts

/-!
# GradSourceBound at a fixed field
P2:L3146–3167. The localized source is the sum of the derivative of the
compressed quadratic and a remainder bounded at second order in the local scale.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Grad Stiff GradCompactLift MeasureTheory Finset
open scoped NNReal ENNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X} {w : g.Y → Amb (d+1)}

@[expose] def frameCost (η B S : ℝ) : ℝ := (9*B*S+1)*η⁻¹
@[expose] def kernelCost (η a B S : ℝ) : ℝ := B*Real.exp (2*a)*(2*frameCost η B S)
@[expose] def remainderCost (d : ℕ) (η B S S' J C R : ℝ) : ℝ :=
  d*(J*η⁻¹*S + (d*C*frameCost η B S*J*S'+J*frameCost η B S)*R)

private theorem frame_norm (base : Base D V E) (x : g.X) : ‖base.frameMap x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  obtain ⟨e,he⟩ := (base.frame x).2.1
  rw [base.frameMap_apply, he, e.norm_map, one_mul]

private theorem source_split (base : Base D V E)
    (hk : ∀ x, Bg.SpinSkew (frameVelocity D V w x))
    (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (z : EuclidCoords g.X d) (x : g.X) :
    let k := frameVelocity D V w
    let b : Param g d := (w, fun y => (k y).comp (base.frameMap y))
    euclidSite (euclidGrad (dotPotential D V E w) z) x =
      euclidSite (euclidGrad (base.dotRem b) z) x +
        ∑ y, quadraticKernel (D := D) base.frameMap k x y (euclidSite z y) := by
  intro k b
  have he : (gradVariation D V E w).frameDot = b.2 := by
    funext y
    apply ContinuousLinearMap.ext
    intro u
    rw [frameDot_eq base.frame, ← base.frameMap_apply]
    rfl
  have hphi : dotPotential D V E w = fun z =>
      base.dotRem b z + dotQuad (D := D) base.frameMap b.2 z := by
    unfold dotPotential
    rw [base.variation_eq, he]
    rfl
  rw [hphi, ← dotQuad_gradient base.frameMap k hk hA z x]
  ext i
  unfold euclidGrad Bg.coordDeriv
  change fderiv ℝ (fun z => base.dotRem b z + dotQuad (D := D) base.frameMap b.2 z) z
      (Pi.single (x,i) 1) = _
  rw [fderiv_fun_add ((base.dotRem_smooth b).differentiable (by simp) z)
    ((dotQuad_jets base.frameMap b.2).1.differentiable (by simp) z)]
  rfl

variable {a B γ η rS fS J C R : ℝ} {r : ℝ≥0}

structure FieldBounds (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (η a B γ rS fS J C R : ℝ) (r : ℝ≥0) where
  base : Base D V E
  legal : g.Legal
  precision : D.Precision γ B a
  pred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖
  invariant : ∀ A q, q ∈ chart D.tests.τ → D.incoming.U (rotConfig A q) = D.incoming.U q
  strength : 0 ≤ D.b
  scale : ∀ x, localScale D η V x ≤ R
  coarse : ∀ X : g.Y, ∑ Y, Real.exp (-η * siteDist X Y) ≤ rS
  fine : ∀ x : g.X, ∑ y, Real.exp (-η * siteDist (g.index x) (g.index y)) ≤ fS
  jets : TaylorBounds D V E r η J C

theorem at_field (h : FieldBounds D V E η a B γ rS fS J C R r)
    (hη : 0 < η) (ha : 8*η ≤ a) (hB : 0 < B) (hS : 0 ≤ rS) (hfS : 0 ≤ fS)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hr : 1 ≤ r) [IsProbabilityMeasure (Law D V E)]
    (hw : Tangent V w) :
    let μ := Law D V E
    let f := fun z x => euclidSite (euclidGrad (dotPotential D V E w) z) x
    let t := fun x => edgeAverage η (generator V w) (g.index x)
    let K₀ := kernelCost η a B rS
    let K₁ := remainderCost d η B rS fS J C R
    (∀ x, LpBound μ r (fun z => f z x)
        ((K₁*R+K₀*C*fS)*localScale D η V x*t x)) ∧
      ∃ K : g.X → g.X → Amb d →L[ℝ] Amb d,
        (∀ x y, ‖K x y‖ ≤ K₀*Real.exp (-(4*η)*siteDist (g.index x) (g.index y))*t x) ∧
        ∀ x, LpBound μ r (fun z => f z x-∑ y, K x y (euclidSite z y))
          (K₁*localScale D η V x^2*t x) := by
  intro μ f t K₀ K₁
  let base := h.base
  let k := frameVelocity D V w
  let K := quadraticKernel (D := D) base.frameMap k
  let F := frameCost η B rS
  let b : Param g d := (w, fun x => (k x).comp (base.frameMap x))
  have ha0 : 0 < a := by linarith only [ha,hη]
  have ht (x : g.X) : 0 ≤ t x := Grad.edgeAverage_nonneg ..
  have hF : 0 ≤ F := by dsimp only [F, frameCost]; positivity
  have hK₀ : 0 ≤ K₀ := by
    change 0 ≤ B*Real.exp (2*a)*(2*F)
    exact mul_nonneg (by positivity) (mul_nonneg zero_le_two hF)
  have hm (X : g.Y) : ∑ Y, Real.exp (-(a/2)*siteDist X Y) ≤ rS :=
    (sum_le_sum fun Y _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [ha,hη]) (Nat.cast_nonneg _))).trans (h.coarse X)
  obtain ⟨CE, _, hfr⟩ := GradFrameRule.proof a B ha0 hB
  obtain ⟨hv, hskew⟩ := hfr (a/2) (by positivity) (by linarith only [])
    g d D h.legal h.precision.2.2.2.2.2 V h.pred E base.frame w hw
  have hk (x : g.X) : Bg.SpinSkew (k x) := (hskew x).1
  have hA (x y : g.X) : g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x :=
    congrFun₂ h.precision.1 y x
  have hnear (x y : g.X) : ‖k y-generator V w (g.index x)‖ ≤
      F * Real.exp (2*η*siteDist (g.index x) (g.index y))*t x :=
    shifted_frame hB.le hS hη (by linarith only [hη,ha]) hm h.precision.2.2.2.2.2
      h.precision.2.2.2.2.1 h.pred (fun x => (base.frame x).1) hw x y
  have hsplit (z : EuclidCoords g.X d) (x : g.X) :
      f z x = euclidSite (euclidGrad (base.dotRem b) z) x +
        ∑ y, K x y (euclidSite z y) := source_split base hk hA z x
  have hkernel (x y : g.X) : ‖K x y‖ ≤
      K₀ * Real.exp (-(4*η)*siteDist (g.index x) (g.index y))*t x := by
    by_cases hxy : x = y
    · subst y
      rw [show K x x = 0 from kernel_diagonal _ _ _, norm_zero]
      exact mul_nonneg (mul_nonneg hK₀ (Real.exp_nonneg _)) (ht x)
    let H := generator V w (g.index x)
    let s := (siteDist (g.index x) (g.index y) : ℝ)
    have hh := hnear x x
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one] at hh
    have hkk : ‖k y-k x‖ ≤ (2*F)*Real.exp (2*η*s)*t x := by
      rw [show k y-k x = (k y-H)-(k x-H) by abel]
      have he : F*t x ≤ F*Real.exp (2*η*s)*t x :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hF (Real.one_le_exp (by positivity))) (ht x)
      exact (norm_sub_le _ _).trans ((add_le_add (hnear x y) (hh.trans he)).trans_eq
        (by ring))
    refine (kernel_bound base.frameMap (frame_norm base) k x y).trans ?_
    have hA' := precision_offdiag h.legal ha0.le hB.le h.precision hxy
    refine (mul_le_mul hA' hkk (norm_nonneg _) (by positivity)).trans ?_
    have hexp : Real.exp (-a*s)*Real.exp (2*η*s) ≤ Real.exp (-(4*η)*s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonneg (show 0 ≤ a-6*η by linarith only [ha,hη])
          (show 0 ≤ s from Nat.cast_nonneg _)])
    calc
      _ = (B*Real.exp (2*a)*(2*F)) * (Real.exp (-a*s)*Real.exp (2*η*s))*t x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity)) (ht x)
  have hrem (x : g.X) : LpBound μ r (fun z => euclidSite (euclidGrad (base.dotRem b) z) x)
      (K₁*localScale D η V x^2*t x) := by
    let H := generator V w (g.index x)
    let u := w - fun Y => H (V Y)
    let Ω y := turn base (k y-H) y
    have hpred (y : g.X) (e : Amb d) :
        inner ℝ (fderiv ℝ (fun s => predP D s y) base.baseParam.1 w) (E y e) =
          inner ℝ (k y (D.pred V y)) (E y e) := by
      have hh := hv.2.2.2 y e
      rw [frameDot_eq base.frame, pred_deriv_variation base w] at hh
      linarith only [hh, (hk y) (D.pred V y) (E y e),
        real_inner_comm (D.pred V y) (k y (E y e))]
    have hdec := localized_remainder base w H (generator_skew _ _) h.invariant k hk hpred
    have hu (Y : g.Y) : ‖u Y‖ ≤ η⁻¹*Real.exp (2*η*siteDist (g.index x) Y)*t x := by
      have hh := generator_control hη.le hη V w (g.index x) Y
      change ‖w Y-H (V Y : Amb (d+1))‖ ≤ _
      rw [← generator_apply hw Y, ← sub_apply]
      have hn : ‖(generator V w Y-H) (V Y : Amb (d+1))‖ ≤ ‖generator V w Y-H‖ := by
        simpa only [norm_config V Y, mul_one] using
          (generator V w Y-H).le_opNorm (V Y : Amb (d+1))
      exact hn.trans (hh.trans_eq (by rw [show η+η = 2*η by ring]; ring))
    have hΩ (y : g.X) : ‖Ω y‖ ≤
        F*Real.exp (2*η*siteDist (g.index x) (g.index y))*t x :=
      (turn_bound base _ _).trans (hnear x y)
    exact remainder_budget h.strength hη.le hJ hC hr h.jets base b x u Ω hdec hu hΩ
      (h.coarse _) (h.fine _) (inv_nonneg.mpr hη.le) hF (ht x) hfS (h.scale x)
  have hquad (x : g.X) : LpBound μ r (fun z => ∑ y, K x y (euclidSite z y))
      (K₀*C*fS*localScale D η V x*t x) := by
    let l := localScale D η V x
    have hl : 0 ≤ l := Grad.localScale_nonneg D h.strength η V x
    have hQ (y : g.X) : LpBound μ r (fun z => K x y (euclidSite z y))
        ((K₀*C*l*t x) * Real.exp (-η*siteDist (g.index x) (g.index y))) := by
      have hrr : r ≤ r+r := le_add_of_nonneg_right (by positivity)
      have h' := (h.jets.coord y).mono_exp hrr
      refine (h'.clm (K x y)).weaken ?_
      have hs := scale_shift h.strength hη.le (V := V) x y
      have hn : 0 ≤ C*localScale D η V y :=
        mul_nonneg hC (Grad.localScale_nonneg D h.strength η V y)
      have hp : 0 ≤ K₀*Real.exp (-(4*η)*siteDist (g.index x) (g.index y))*t x :=
        mul_nonneg (mul_nonneg hK₀ (Real.exp_nonneg _)) (ht x)
      refine (mul_le_mul (hkernel x y) (mul_le_mul_of_nonneg_left hs hC) hn hp).trans ?_
      let s := (siteDist (g.index x) (g.index y) : ℝ)
      have he : Real.exp (-(4*η)*s)*Real.exp (η*s) ≤ Real.exp (-η*s) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          nlinarith only [mul_nonneg hη.le (show 0 ≤ s from Nat.cast_nonneg _)])
      change _ ≤ (K₀*C*l*t x) * Real.exp (-η*s)
      rw [show K₀*Real.exp (-(4*η)*s)*t x*(C*(Real.exp (η*s)*l)) =
        (K₀*C*l*t x)*(Real.exp (-(4*η)*s)*Real.exp (η*s)) by ring]
      exact mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) (ht x))
    refine (LpBound.sum hr univ fun y _ => hQ y).weaken ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.fine x) (mul_nonneg (by positivity) (ht x))).trans_eq
      (by dsimp only [l]; ring)
  refine ⟨fun x => ?_, K, hkernel, fun x => ?_⟩
  · rw [funext fun z => hsplit z x]
    refine ((hrem x).add hr (hquad x)).weaken ?_
    have hl := Grad.localScale_nonneg D h.strength η V x
    have hR : 0 ≤ R := hl.trans (h.scale x)
    have hK₁ : 0 ≤ K₁ := by
      dsimp only [K₁, remainderCost]
      change 0 ≤ d * (J*η⁻¹*rS + (d*C*F*J*fS+J*F)*R)
      positivity
    have hh := mul_le_mul_of_nonneg_left (h.scale x) (mul_nonneg (mul_nonneg hK₁ hl) (ht x))
    nlinarith only [hh]
  · rw [funext fun z => (congrArg (fun v => v-∑ y, K x y (euclidSite z y)) (hsplit z x)).trans
      (add_sub_cancel_right _ _)]
    exact hrem x

end

end SigmaModel.GradSourceBound

