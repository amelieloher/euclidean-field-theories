module

public import SigmaModel.Proofs.Grad.SourceBound.Derivative
public import SigmaModel.Proofs.Grad.SourceBound.Lp
public import SigmaModel.Proofs.Grad.SourceBound.Sums
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# GradSourceBound, the remainder estimate
P2:L3148–3161. Apply the mixed jet bounds to the short gauge and Hölder to
the Hessian paired with the coordinate rotation.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad GradCompactLift MeasureTheory Finset
open scoped NNReal ENNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}

abbrev Law (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) :=
  euclidLaw D.b (D.W V E)

structure TaylorBounds (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (r : ℝ≥0) (η J C : ℝ) : Prop where
  fine : ∀ x u, ‖u‖ ≤ 1 →
    LpBound (Law D V E) r (fineJet D V E x u) (J * localScale D η V x ^ 3)
  mixed : ∀ x Y u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    LpBound (Law D V E) r (mixedJet D V E x Y u v)
      (J * localScale D η V x ^ 2 * Real.exp (-(4*η) * siteDist (g.index x) Y))
  hess : ∀ x y u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    LpBound (Law D V E) (r+r) (fineHessian D V E x y u v)
      (J * localScale D η V x ^ 2 * Real.exp (-(4*η) * siteDist (g.index x) (g.index y)))
  coord : ∀ y, LpBound (Law D V E) (r+r) (fun z => euclidSite z y) (C * localScale D η V y)

private theorem linear_bound {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure Ω} {r : ℝ≥0} {A : Ω → F →L[ℝ] ℝ} {C : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → LpBound μ r (fun z => A z v) C) (v : F) :
    LpBound μ r (fun z => A z v) (C*‖v‖) := by
  by_cases hv : v = 0
  · subst v
    simpa only [map_zero, norm_zero, mul_zero] using LpBound.zero (E := ℝ) μ r
  let u := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  have he : (fun z => A z v) = fun z => ‖v‖ • A z u := by
    funext z
    rw [← map_smul, show ‖v‖ • u = v from smul_inv_smul₀ hn v]
  rw [he]
  simpa only [abs_of_nonneg (norm_nonneg v), mul_comm] using (h u hu).smul ‖v‖

namespace TaylorBounds

variable {r : ℝ≥0} {η J C : ℝ} (h : TaylorBounds D V E r η J C)

include h in
theorem fine_scaled (x : g.X) (u : Amb d) :
    LpBound (Law D V E) r (fineJet D V E x u) (J * localScale D η V x ^ 3 * ‖u‖) := by
  let S := jetAmbient (conditionalRemainder D V E)
  let A (z : EuclidCoords g.X d) :=
    (fderiv ℝ S (fun Y => (V Y : Amb (d+1)),z)).comp
      ((ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) _).comp (ConditionalInterpolation.ins x))
  have he (v : Amb d) : (fun z => A z v) = fineJet D V E x v := funext fun z => jet_z _ _ _ _ _
  simpa only [he] using linear_bound (A := A) (fun v hv => by rw [he v]; exact h.fine x v hv) u

include h in
theorem mixed_scaled (x : g.X) (Y : g.Y) (u : Amb d) (hu : ‖u‖ ≤ 1) (v : Amb (d+1)) :
    LpBound (Law D V E) r (mixedJet D V E x Y u v)
      (J * localScale D η V x ^ 2 * Real.exp (-(4*η) * siteDist (g.index x) Y) * ‖v‖) := by
  let S := jetAmbient (conditionalRemainder D V E)
  let A (z : EuclidCoords g.X d) :=
    (fderiv ℝ (fderiv ℝ S) (fun Y => (V Y : Amb (d+1)),z)
      (0,ConditionalInterpolation.ins x u)).comp
        ((ContinuousLinearMap.inl ℝ _ (EuclidCoords g.X d)).comp
          (ContinuousLinearMap.single ℝ (fun _ : g.Y => Amb (d+1)) Y))
  have he (v : Amb (d+1)) : (fun z => A z v) = mixedJet D V E x Y u v :=
    funext fun z => jet_zV _ _ _ _ _ _ _
  simpa only [he] using linear_bound (A := A) (fun v hv => by
    rw [he v]
    exact h.mixed x Y u v hu hv) v

end TaylorBounds

private theorem exp_weight (η T : ℝ) :
    Real.exp (-(4*η)*T) * Real.exp (2*η*T) * Real.exp (η*T) =
      Real.exp (-η*T) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem coarse_budget {r : ℝ≥0} {η J C S U t : ℝ}
    (hη : 0 ≤ η) (hJ : 0 ≤ J) (hr : 1 ≤ r)
    (h : TaylorBounds D V E r η J C) (x : g.X) (e : Amb d) (he : ‖e‖ ≤ 1)
    (u : g.Y → Amb (d+1)) (hu : ∀ Y, ‖u Y‖ ≤ U * Real.exp (2*η*siteDist (g.index x) Y)*t)
    (hs : ∑ Y : g.Y, Real.exp (-η*siteDist (g.index x) Y) ≤ S)
    (hU : 0 ≤ U) (ht : 0 ≤ t) :
    LpBound (Law D V E) r (fun z => ∑ Y, mixedJet D V E x Y e (u Y) z)
      (J*U*S * localScale D η V x^2 * t) := by
  refine (LpBound.sum hr univ fun Y _ => h.mixed_scaled x Y e he (u Y)).weaken ?_
  let l := localScale D η V x
  have h1 (Y : g.Y) :
      J*l^2*Real.exp (-(4*η)*siteDist (g.index x) Y)*‖u Y‖ ≤
        (J*U*l^2*t)*Real.exp (-η*siteDist (g.index x) Y) := by
    refine (mul_le_mul_of_nonneg_left (hu Y) (by positivity)).trans ?_
    let T := (siteDist (g.index x) Y : ℝ)
    have hh : Real.exp (-(4*η)*T)*Real.exp (2*η*T) ≤ Real.exp (-η*T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonneg hη (show 0 ≤ T from Nat.cast_nonneg _)])
    calc
      _ = (J*U*l^2*t)*(Real.exp (-(4*η)*T)*Real.exp (2*η*T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  refine (sum_le_sum fun Y _ => h1 Y).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

private theorem hessian_budget {r : ℝ≥0} {η J C S O t : ℝ}
    (hb : 0 ≤ D.b) (hη : 0 ≤ η) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hr : 1 ≤ r)
    (h : TaylorBounds D V E r η J C) (x : g.X) (e : Amb d) (he : ‖e‖ ≤ 1)
    (Ω : g.X → Amb d →L[ℝ] Amb d)
    (hΩ : ∀ y, ‖Ω y‖ ≤ O*Real.exp (2*η*siteDist (g.index x) (g.index y))*t)
    (hs : ∑ y : g.X, Real.exp (-η*siteDist (g.index x) (g.index y)) ≤ S)
    (hO : 0 ≤ O) (ht : 0 ≤ t) :
    LpBound (Law D V E) r (fun z => ∑ y, ∑ j : Fin d, Ω y (euclidSite z y) j *
      fineHessian D V E x y e (EuclideanSpace.single j 1) z)
      (d*C*O*J*S * localScale D η V x^3 * t) := by
  let l := localScale D η V x
  have hl : 0 ≤ l := Grad.localScale_nonneg D hb η V x
  have hpiece (y : g.X) (j : Fin d) :
      LpBound (Law D V E) r (fun z => Ω y (euclidSite z y) j *
        fineHessian D V E x y e (EuclideanSpace.single j 1) z)
        ((C*O*J*l^3*t) * Real.exp (-η*siteDist (g.index x) (g.index y))) := by
    let f (z : EuclidCoords g.X d) := Ω y (euclidSite z y)
    have hy := (h.coord y).clm (Ω y)
    have hj : LpBound (Law D V E) (r+r) (fun z => f z j) (‖Ω y‖*(C*localScale D η V y)) :=
      hy.mono ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hy.mem).aestronglyMeasurable
        (fun z => by rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (f z) j)
    refine (hj.mul (h.hess x y e _ he (by simp))).weaken ?_
    have hl' : localScale D η V y ≤ Real.exp (η*siteDist (g.index x) (g.index y))*l :=
      scale_shift hb hη x y
    have hly : 0 ≤ localScale D η V y := Grad.localScale_nonneg D hb η V y
    have hh0 := mul_le_mul (hΩ y) (mul_le_mul_of_nonneg_left hl' hC)
      (mul_nonneg hC hly) (by positivity)
    refine (mul_le_mul_of_nonneg_right hh0 (by positivity)).trans_eq ?_
    have hw := exp_weight η (siteDist (g.index x) (g.index y))
    rw [← hw]
    ring
  refine (LpBound.sum hr univ fun y _ => LpBound.sum hr univ fun j _ => hpiece y j).weaken ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

theorem remainder_budget {r : ℝ≥0} {η J C S₁ S₂ U O R t : ℝ}
    (hb : 0 ≤ D.b) (hη : 0 ≤ η) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hr : 1 ≤ r)
    (h : TaylorBounds D V E r η J C)
    (base : Base D V E) (b : Param g d) (x : g.X) (u : g.Y → Amb (d+1))
    (Ω : g.X → Amb d →L[ℝ] Amb d)
    (hdecomp : ∀ z, base.dotRem b z = fderiv ℝ (shortRem D V E)
      (base.baseParam.1,z) (u, fun c => Ω c.1 (euclidSite z c.1) c.2))
    (hu : ∀ Y, ‖u Y‖ ≤ U*Real.exp (2*η*siteDist (g.index x) Y)*t)
    (hΩ : ∀ y, ‖Ω y‖ ≤ O*Real.exp (2*η*siteDist (g.index x) (g.index y))*t)
    (hs₁ : ∑ Y : g.Y, Real.exp (-η*siteDist (g.index x) Y) ≤ S₁)
    (hs₂ : ∑ y : g.X, Real.exp (-η*siteDist (g.index x) (g.index y)) ≤ S₂)
    (hU : 0 ≤ U) (hO : 0 ≤ O) (ht : 0 ≤ t) (hS₂ : 0 ≤ S₂)
    (hR : localScale D η V x ≤ R) :
    LpBound (Law D V E) r (fun z => euclidSite (euclidGrad (base.dotRem b) z) x)
      (d*(J*U*S₁ + (d*C*O*J*S₂+J*O)*R) * localScale D η V x^2 * t) := by
  let l := localScale D η V x
  have hl : 0 ≤ l := Grad.localScale_nonneg D hb η V x
  have hm : AEStronglyMeasurable (fun z => euclidSite (euclidGrad (base.dotRem b) z) x)
      (Law D V E) := by
    apply Continuous.aestronglyMeasurable
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    exact (Bg.Homotopy.jets_coordDeriv (base.dotRem_jets b) (x,i)).1.continuous
  refine (LpBound.piLp hr hm (fun i => ?_)).weaken (C := d *
    ((J*U*S₁ + (d*C*O*J*S₂+J*O)*R)*l^2*t)) (by dsimp only [l]; ring_nf; exact le_rfl)
  let e := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ ≤ 1 := by simp [e]
  have hfix : ‖Ω x e‖ ≤ O*t := by
    have hh := hΩ x
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one] at hh
    exact ((Ω x).le_opNorm e).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans hh)
  have h1 := coarse_budget hη hJ hr h x e he u hu hs₁ hU ht
  have h2 := hessian_budget hb hη hJ hC hr h x e he Ω hΩ hs₂ hO ht
  have h3 := (h.fine_scaled x (Ω x e)).weaken
    (mul_le_mul_of_nonneg_left hfix (by positivity : 0 ≤ J*l^3))
  have heq := funext (fun z => source_entries base b x u Ω hdecomp z i)
  change LpBound _ _ (Bg.coordDeriv (x,i) (base.dotRem b)) _
  rw [heq]
  refine ((h1.add hr h2).add hr h3).weaken ?_
  have hh := mul_le_mul_of_nonneg_left hR
    (show 0 ≤ (d*C*O*J*S₂+J*O)*l^2*t by positivity)
  dsimp only [l] at hh ⊢
  nlinarith only [hh]

end

end SigmaModel.GradSourceBound


