module

public import SigmaModel.Statements.Pin.History
public import SigmaModel.Proofs.Pin.Brackets.Simultaneous
public import SigmaModel.Proofs.Cost.FixedRotation.RotationAlgebra

/-! PinBracketConstants, L4350–L4355. Differentiate simultaneous conjugation at
a pair in the open region of rotation identities. -/

public section

open scoped Matrix Topology
open Classical

namespace SigmaModel.PinBrackets

open Bg Filter LocFreeMoment

noncomputable section

variable {n : ℕ}

section Pair

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
private theorem curve_inl (p : Config (X ⊕ Y) n) (b : LiftLabel X n) (t : ℝ) :
    basisCurve (Sum.inl b.1, b.2) p t ∘ Sum.inl = basisCurve b (p ∘ Sum.inl) t := by
  funext x
  by_cases h : x = b.1
  · subst x
    apply Subtype.ext
    exact (basisCurve_apply (Sum.inl b.1, b.2) p t).trans
      (basisCurve_apply b (p ∘ Sum.inl) t).symm
  · exact (basisCurve_of_ne (Sum.inl b.1, b.2) p t (fun he => h (Sum.inl.inj he))).trans
      (basisCurve_of_ne b (p ∘ Sum.inl) t h).symm

omit [Fintype X] [Fintype Y] in
private theorem curve_inr (p : Config (X ⊕ Y) n) (b : LiftLabel Y n) (t : ℝ) :
    basisCurve (Sum.inr b.1, b.2) p t ∘ Sum.inr = basisCurve b (p ∘ Sum.inr) t := by
  funext x
  by_cases h : x = b.1
  · subst x
    apply Subtype.ext
    exact (basisCurve_apply (Sum.inr b.1, b.2) p t).trans
      (basisCurve_apply b (p ∘ Sum.inr) t).symm
  · exact (basisCurve_of_ne (Sum.inr b.1, b.2) p t (fun he => h (Sum.inr.inj he))).trans
      (basisCurve_of_ne b (p ∘ Sum.inr) t h).symm

omit [Fintype X] [Fintype Y] in
private theorem curve_inl_other (p : Config (X ⊕ Y) n) (b : LiftLabel X n) (t : ℝ) :
    basisCurve (Sum.inl b.1, b.2) p t ∘ Sum.inr = p ∘ Sum.inr := by
  funext x
  exact basisCurve_of_ne _ _ _ Sum.inr_ne_inl

omit [Fintype X] [Fintype Y] in
private theorem curve_inr_other (p : Config (X ⊕ Y) n) (b : LiftLabel Y n) (t : ℝ) :
    basisCurve (Sum.inr b.1, b.2) p t ∘ Sum.inl = p ∘ Sum.inl := by
  funext x
  exact basisCurve_of_ne _ _ _ Sum.inl_ne_inr

private theorem pair_flow_deriv (U : LiftKernel X Y n) (p : Config (X ⊕ Y) n)
    (a : Bg.RotPlane n → ℝ) (f : Config X n → Config Y n → ℝ)
    (F : (X ⊕ Y → Amb n) → ℝ) (hF : DifferentiableAt ℝ F (ambientConfig p))
    (he : ∀ᶠ v in 𝓝 p, F (ambientConfig v) = f (v ∘ Sum.inl) (v ∘ Sum.inr))
    (hc : U (p ∘ Sum.inl) (p ∘ Sum.inr) *ᵥ (fun y => a y.2) = fun x => a x.2) :
    HasDerivAt (fun t => f (rotConfig (constantRotationFlow a t) (p ∘ Sum.inl))
      (rotConfig (constantRotationFlow a t) (p ∘ Sum.inr)))
      (liftAlong U (fun y => a y.2) f (p ∘ Sum.inl) (p ∘ Sum.inr)) 0 := by
  let g (v : Config (X ⊕ Y) n) := f (v ∘ Sum.inl) (v ∘ Sum.inr)
  have h := constantRotationFlow_trace_deriv a p g F hF he
  have hl (b : LiftLabel X n) :
      liftBasisDeriv (Sum.inl b.1, b.2) g p =
        liftBasisDeriv b (fun q => f q (p ∘ Sum.inr)) (p ∘ Sum.inl) := by
    have hd := basisCurve_hasDerivAt (Sum.inl b.1, b.2) p hF he
    exact (basisDeriv_of_curve b _ _ (by
      simpa only [curve_inl, curve_inl_other] using hd)).symm
  have hr (b : LiftLabel Y n) :
      liftBasisDeriv (Sum.inr b.1, b.2) g p =
        liftBasisDeriv b (f (p ∘ Sum.inl)) (p ∘ Sum.inr) := by
    have hd := basisCurve_hasDerivAt (Sum.inr b.1, b.2) p hF he
    exact (basisDeriv_of_curve b _ _ (by
      simpa only [curve_inr, curve_inr_other] using hd)).symm
  refine h.congr_deriv ?_
  unfold liftAlong
  rw [hc, Fintype.sum_prod_type, Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [show ∀ x τ, liftBasisDeriv (Sum.inl x, τ) g p =
    liftBasisDeriv (x, τ) (fun q => f q (p ∘ Sum.inr)) (p ∘ Sum.inl)
    from fun x τ => hl (x, τ),
    show ∀ y τ, liftBasisDeriv (Sum.inr y, τ) g p =
      liftBasisDeriv (y, τ) (f (p ∘ Sum.inl)) (p ∘ Sum.inr)
    from fun y τ => hr (y, τ)]

end Pair

private theorem conj_exp {G : Type} (a : Bg.RotPlane n → ℝ)
    (B : LiftLabel G n → ℝ) (b : LiftLabel G n) (t : ℝ) :
    liftConj (constantRotationFlow a t) B b =
      liftPlaneCoord b.2 (NormedSpace.exp (t • constantGenerator a) *
        liftGenerator B b.1 * NormedSpace.exp ((-t) • constantGenerator a)) := by
  rfl

private theorem conj_zero {G : Type} (a : Bg.RotPlane n → ℝ)
    (B : LiftLabel G n → ℝ) : liftConj (constantRotationFlow a 0) B = B := by
  funext b
  obtain ⟨x, τ⟩ := b
  rw [conj_exp]
  simp only [neg_zero, rotationExp_zero, one_mul, mul_one]
  exact CostFixedRotation.generator_coord B x τ

private theorem conj_deriv {G : Type} (a : Bg.RotPlane n → ℝ)
    (B : LiftLabel G n → ℝ) (b : LiftLabel G n) :
    HasDerivAt (fun t => liftConj (constantRotationFlow a t) B b)
      (pinComm (fun y => a y.2) B b) 0 := by
  have hp := hasDerivAt_exp_smul_const' (constantGenerator a) (0 : ℝ)
  have hm := hasDerivAt_exp_smul_const' (-constantGenerator a) (0 : ℝ)
  rw [rotationExp_zero, mul_one] at hp hm
  have hd := (hp.mul_const (liftGenerator B b.1)).mul hm
  simp only [rotationExp_zero, one_mul, mul_one] at hd
  have hcomm : constantGenerator a * liftGenerator B b.1 +
      liftGenerator B b.1 * -constantGenerator a =
      constantGenerator a * liftGenerator B b.1 - liftGenerator B b.1 * constantGenerator a := by
    ext1 v
    simp [mul_apply_eq_comp, sub_eq_add_neg]
  rw [hcomm] at hd
  have he := hd.clm_apply (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single b.2.1.1 1))
  simp only [map_zero, add_zero] at he
  have hcoord := (EuclideanSpace.proj b.2.1.2).hasFDerivAt.comp_hasDerivAt 0 he
  convert hcoord using 1
  · funext t
    rw [conj_exp]
    change liftPlaneCoord b.2 (_ * _ * NormedSpace.exp ((-t) • constantGenerator a)) =
      liftPlaneCoord b.2 (_ * _ * NormedSpace.exp (t • -constantGenerator a))
    have hneg : (-t) • constantGenerator a = t • (-constantGenerator a) := by
      ext1 v
      simp
    rw [hneg]
  · change liftPlaneCoord b.2 (liftGenerator (fun y : LiftLabel G n => a y.2) b.1 *
        liftGenerator B b.1 - liftGenerator B b.1 *
        liftGenerator (fun y : LiftLabel G n => a y.2) b.1) = _
    rw [liftGenerator_constant]
    rfl

section Kernel

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (U : LiftKernel X Y n) (p : Config (X ⊕ Y) n)

private abbrev LocalSmooth :=
  ∀ x b, ∃ F : (X ⊕ Y → Amb n) → ℝ,
    DifferentiableAt ℝ F (ambientConfig p) ∧
    ∀ᶠ v in 𝓝 p, F (ambientConfig v) = U (v ∘ Sum.inl) (v ∘ Sum.inr) x b

private abbrev LocalConstants :=
  ∀ᶠ v in 𝓝 p, ∀ a : Bg.RotPlane n → ℝ,
    U (v ∘ Sum.inl) (v ∘ Sum.inr) *ᵥ (fun y => a y.2) = fun x => a x.2

private theorem const_along_zero (hc : LocalConstants U p)
    (a : Bg.RotPlane n → ℝ) (B : LiftLabel Y n → ℝ) (x : LiftLabel X n) :
    liftAlong U B (fun q V => (U q V *ᵥ (fun y => a y.2)) x)
      (p ∘ Sum.inl) (p ∘ Sum.inr) = 0 := by
  have hn (b : LiftLabel (X ⊕ Y) n) :
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (U (basisCurve b p t ∘ Sum.inl) (basisCurve b p t ∘ Sum.inr) *ᵥ
          (fun y => a y.2)) x = a x.2 := by
    have h := basisCurve_continuousAt b p
    rw [ContinuousAt, basisCurve_zero] at h
    exact (h.eventually hc).mono fun t ht => congrFun (ht a) x
  have hl (b : LiftLabel X n) :
      liftBasisDeriv b (fun q => (U q (p ∘ Sum.inr) *ᵥ (fun y => a y.2)) x)
        (p ∘ Sum.inl) = 0 := by
    apply basisDeriv_of_curve
    have h := hn (Sum.inl b.1, b.2)
    simp only [curve_inl, curve_inl_other] at h
    exact (hasDerivAt_const (0 : ℝ) (a x.2)).congr_of_eventuallyEq h
  have hr (b : LiftLabel Y n) :
      liftBasisDeriv b (fun V => (U (p ∘ Sum.inl) V *ᵥ (fun y => a y.2)) x)
        (p ∘ Sum.inr) = 0 := by
    apply basisDeriv_of_curve
    have h := hn (Sum.inr b.1, b.2)
    simp only [curve_inr, curve_inr_other] at h
    exact (hasDerivAt_const (0 : ℝ) (a x.2)).congr_of_eventuallyEq h
  simp [liftAlong, hl, hr]

private theorem kernel_mul_flow (hs : LocalSmooth U p) (hc : LocalConstants U p)
    (a : Bg.RotPlane n → ℝ) (B : LiftLabel Y n → ℝ) (x : LiftLabel X n) :
    HasDerivAt (fun t =>
      (U (rotConfig (constantRotationFlow a t) (p ∘ Sum.inl))
        (rotConfig (constantRotationFlow a t) (p ∘ Sum.inr)) *ᵥ B) x)
      (liftAlong U (fun y => a y.2) (fun q V => (U q V *ᵥ B) x)
        (p ∘ Sum.inl) (p ∘ Sum.inr)) 0 := by
  choose F hF eF using hs x
  apply pair_flow_deriv U p a (fun q V => (U q V *ᵥ B) x) (fun r => ∑ b, F b r * B b)
  · exact DifferentiableAt.fun_sum fun b _ => (hF b).mul_const _
  · filter_upwards [Filter.eventually_all.mpr eF] with v hv
    exact Finset.sum_congr rfl fun b _ => by rw [hv]
  · exact hc.self_of_nhds a

private theorem kernel_conj_flow (hs : LocalSmooth U p) (hc : LocalConstants U p)
    (a : Bg.RotPlane n → ℝ) (B : LiftLabel Y n → ℝ) (x : LiftLabel X n) :
    HasDerivAt (fun t =>
      (U (rotConfig (constantRotationFlow a t) (p ∘ Sum.inl))
        (rotConfig (constantRotationFlow a t) (p ∘ Sum.inr)) *ᵥ
        liftConj (constantRotationFlow a t) B) x)
      (liftAlong U (fun y => a y.2) (fun q V => (U q V *ᵥ B) x)
        (p ∘ Sum.inl) (p ∘ Sum.inr) +
       (U (p ∘ Sum.inl) (p ∘ Sum.inr) *ᵥ pinComm (fun y => a y.2) B) x) 0 := by
  let q := p ∘ Sum.inl
  let V := p ∘ Sum.inr
  let d (b : LiftLabel Y n) := liftAlong U (fun y => a y.2) (fun q V => U q V x b) q V
  have hd (b : LiftLabel Y n) :
      HasDerivAt (fun t => U (rotConfig (constantRotationFlow a t) q)
        (rotConfig (constantRotationFlow a t) V) x b)
        (d b) 0 := by
    obtain ⟨F, hF, he⟩ := hs x b
    exact pair_flow_deriv U p a (fun q V => U q V x b) F hF he (hc.self_of_nhds a)
  have hsum : HasDerivAt (fun t =>
      (U (rotConfig (constantRotationFlow a t) q) (rotConfig (constantRotationFlow a t) V) *ᵥ B) x)
      (∑ b, d b * B b) 0 := by
    simpa only [Matrix.mulVec, dotProduct] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hd b).mul_const (B b))
  have he := hsum.unique (kernel_mul_flow U p hs hc a B x)
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun b _ => (hd b).mul (conj_deriv a B b))
  simp only [conj_zero, constantRotationFlow_config_zero, Finset.sum_add_distrib] at h
  rw [he] at h
  exact h

private theorem bracket_const_left (hs : LocalSmooth U p) (hc : LocalConstants U p)
    (he : ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) B,
      U (rotConfig r (p ∘ Sum.inl)) (rotConfig r (p ∘ Sum.inr)) *ᵥ liftConj r B =
        liftConj r (U (p ∘ Sum.inl) (p ∘ Sum.inr) *ᵥ B))
    (a : Bg.RotPlane n → ℝ) (B : LiftLabel Y n → ℝ) :
    pinBracket U (fun y => a y.2) B (p ∘ Sum.inl) (p ∘ Sum.inr) = 0 := by
  funext x
  have h := kernel_conj_flow U p hs hc a B x
  have h' := conj_deriv a (U (p ∘ Sum.inl) (p ∘ Sum.inr) *ᵥ B) x
  have eq : (fun t =>
      (U (rotConfig (constantRotationFlow a t) (p ∘ Sum.inl))
        (rotConfig (constantRotationFlow a t) (p ∘ Sum.inr)) *ᵥ
        liftConj (constantRotationFlow a t) B) x) =
      fun t => liftConj (constantRotationFlow a t) (U (p ∘ Sum.inl) (p ∘ Sum.inr) *ᵥ B) x :=
    funext fun t => congrFun (he (constantRotationFlow a t) B) x
  rw [eq] at h
  have hderiv := h.unique h'
  unfold pinBracket
  rw [const_along_zero U p hc a B x, hc.self_of_nhds a]
  change _ = (0 : ℝ)
  linarith

omit [Fintype X] [Fintype Y] in
private theorem comm_anti (A B : LiftLabel Y n → ℝ) :
    pinComm A B = -pinComm B A := by
  funext b
  simp only [pinComm, Pi.neg_apply, liftPlaneCoord, spinMatrix, sub_apply, PiLp.sub_apply]
  ring

private theorem bracket_anti (A B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) :
    pinBracket U A B q V = -pinBracket U B A q V := by
  funext x
  unfold pinBracket
  rw [comm_anti A B, Matrix.mulVec_neg, comm_anti (U q V *ᵥ A) (U q V *ᵥ B)]
  simp only [Pi.neg_apply]
  ring

end Kernel

end
end SigmaModel.PinBrackets

namespace SigmaModel

open PinBrackets

theorem PinBracketConstants.proof : PinBracketConstants.Stmt := by
  intro n X Y _ _ U p he hs a B
  have hc : LocalConstants U p := he.mono fun v hv => hv.1
  have hs' : LocalSmooth U p := fun x b => by
    obtain ⟨F, hF, heF⟩ := hs x b
    exact ⟨F, hF.differentiableAt (by simp), heF⟩
  have h := bracket_const_left U p hs' hc he.self_of_nhds.2 a B
  refine ⟨h, ?_⟩
  rw [bracket_anti U B (fun y => a y.2), h, neg_zero]

end SigmaModel


