module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Statements.Pin.History
public import SigmaModel.Proofs.Lift.OffsetZeros.Common
public import SigmaModel.Proofs.Spin.Rough.Clip

/-! The bracket's site sums, L4350–L4355 and L4528–L4531. -/

public section

namespace SigmaModel.PinZeroSums

open Bg Finset Filter
open scoped Matrix Topology

noncomputable section

variable {G H K : Type} [Fintype G] [Fintype H] [Fintype K] {n : ℕ}

/-- The generator at one site is linear in its coefficient array. -/
theorem generator_sum {G : Type} (F : K → LiftLabel G n → ℝ) (x : G) :
    liftGenerator (∑ k, F k) x = ∑ k, liftGenerator (F k) x := by
  simp only [liftGenerator, Finset.sum_apply]
  have h (a : Bg.RotPlane n) : (∑ k, F k (x,a)) • planeGenerator a =
      ∑ k, F k (x,a) • planeGenerator a := by
    ext v j
    simp only [_root_.sum_apply, smul_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, sum_mul]
  simp_rw [h]
  exact sum_comm

private def planeLinear (a : Bg.RotPlane n) : (Amb n →L[ℝ] Amb n) →ₗ[ℝ] ℝ where
  toFun := liftPlaneCoord a
  map_add' A B := by rfl
  map_smul' c A := by rfl

private theorem comm_sum {G : Type} (F : K → LiftLabel G n → ℝ)
    (B : LiftLabel G n → ℝ) :
    pinComm (∑ k, F k) B = ∑ k, pinComm (F k) B := by
  funext x
  change planeLinear x.2
    (liftGenerator (∑ k, F k) x.1 * liftGenerator B x.1 -
      liftGenerator B x.1 * liftGenerator (∑ k, F k) x.1) = _
  rw [generator_sum, sum_mul, mul_sum, ← sum_sub_distrib, map_sum]
  simp only [Finset.sum_apply]
  rfl

private theorem comm_skew {G : Type} (A B : LiftLabel G n → ℝ) :
    pinComm A B = - pinComm B A := by
  funext x
  change planeLinear x.2 (liftGenerator A x.1 * liftGenerator B x.1 -
    liftGenerator B x.1 * liftGenerator A x.1) = - planeLinear x.2
      (liftGenerator B x.1 * liftGenerator A x.1 - liftGenerator A x.1 * liftGenerator B x.1)
  simp only [map_sub]
  ring

omit [Fintype G] [Fintype H] in
private theorem basis_sum (a : Bg.RotPlane n) [Fintype H] :
    (∑ u : H, pinBasis (u,a)) = (fun y : LiftLabel H n => if y.2 = a then 1 else 0) := by
  classical
  funext y
  obtain ⟨v,b⟩ := y
  simp only [pinBasis, Finset.sum_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h : b = a <;> simp [h]

omit [Fintype G] in
private theorem mulVec_sum (U : Matrix (LiftLabel G n) (LiftLabel H n) ℝ)
    (F : K → LiftLabel H n → ℝ) :
    U *ᵥ (∑ k, F k) = ∑ k, U *ᵥ F k := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_sum]
  exact sum_comm

private theorem along_array_sum (U : LiftKernel G H n) (F : K → LiftLabel H n → ℝ)
    (f : Config G n → Config H n → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U (∑ k, F k) f q V = ∑ k, liftAlong U (F k) f q V := by
  simp only [liftAlong, mulVec_sum, Finset.sum_apply, sum_mul, sum_add_distrib]
  congr 1 <;> exact sum_comm

private theorem along_scalar_sum (U : LiftKernel G H n) (B : LiftLabel H n → ℝ)
    (f : K → Config G n → Config H n → ℝ) (q : Config G n) (V : Config H n)
    (hl : ∀ α, liftBasisDeriv α (fun r => ∑ k, f k r V) q =
      ∑ k, liftBasisDeriv α (fun r => f k r V) q)
    (hr : ∀ α, liftBasisDeriv α (fun W => ∑ k, f k q W) V =
      ∑ k, liftBasisDeriv α (f k q) V) :
    liftAlong U B (fun r W => ∑ k, f k r W) q V = ∑ k, liftAlong U B (f k) q V := by
  simp only [liftAlong, hl, hr, mul_sum, sum_add_distrib]
  congr 1 <;> exact sum_comm

/-- The bracket is skew under interchange of its two outgoing arrays. -/
theorem bracket_skew (U : LiftKernel G H n) (A B : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) (x : LiftLabel G n) :
    pinBracket U A B q V x = - pinBracket U B A q V x := by
  have hc := comm_skew A B
  have hd := comm_skew (U q V *ᵥ A) (U q V *ᵥ B)
  unfold pinBracket
  rw [hc, Matrix.mulVec_neg, hd]
  simp only [Pi.neg_apply]
  ring

/-- Bracket sums can be evaluated before the bracket when the coefficient derivatives
are linear on the finite family. -/
theorem bracket_sum_left (U : LiftKernel G H n) (F : K → LiftLabel H n → ℝ)
    (B : LiftLabel H n → ℝ) (q : Config G n) (V : Config H n) (x : LiftLabel G n)
    (hl : ∀ α, liftBasisDeriv α (fun r => ∑ k, (U r V *ᵥ F k) x) q =
      ∑ k, liftBasisDeriv α (fun r => (U r V *ᵥ F k) x) q)
    (hr : ∀ α, liftBasisDeriv α (fun W => ∑ k, (U q W *ᵥ F k) x) V =
      ∑ k, liftBasisDeriv α (fun W => (U q W *ᵥ F k) x) V) :
    pinBracket U (∑ k, F k) B q V x = ∑ k, pinBracket U (F k) B q V x := by
  unfold pinBracket
  rw [comm_sum, mulVec_sum, mulVec_sum, comm_sum, along_array_sum]
  have he : (fun r W => (U r W *ᵥ (∑ k, F k)) x) =
      fun r W => ∑ k, (U r W *ᵥ F k) x := by
    funext r W
    rw [mulVec_sum, Finset.sum_apply]
  rw [he]
  have ha := along_scalar_sum U B (fun k r W => (U r W *ᵥ F k) x) q V hl hr
  rw [ha]
  simp only [Finset.sum_apply, sum_add_distrib, sum_sub_distrib]

private theorem local_trace_deriv {G : Type} [Fintype G] (q : Config G n)
    (a : LiftLabel G n) (f : Config G n → ℝ) (F : (G → Amb n) → ℝ)
    (hF : DifferentiableAt ℝ F (ambientConfig q))
    (he : ∀ᶠ p in 𝓝 q, F (ambientConfig p) = f p) :
    HasDerivAt (fun t => f (LocScore.siteCurve a.1 (planeGenerator a.2) q t))
      (liftBasisDeriv a f q) 0 := by
  classical
  let R := planeGenerator a.2
  have hR : SpinSkew R := LocFreeMoment.spinGenerator_skew _ _
  let γ := LocScore.siteCurve a.1 R q
  have hzero : γ 0 = q := LocScore.siteCurve_zero _ hR _
  have hc : Continuous γ := SpinRough.siteCurve_continuous_time _ hR _
  have hd : HasDerivAt (fun t => ambientConfig (γ t))
      (fun x => if x = a.1 then R (q a.1) else 0) 0 := by
    exact hasDerivAt_pi.mpr fun x => LocScore.hasDerivAt_siteCurve _ hR _ _
  rw [← hzero] at hF
  have hd' := hF.hasFDerivAt.comp_hasDerivAt 0
    (show HasDerivAt (fun t => ambientConfig (γ t)) _ 0 from hd)
  have he' : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = F (ambientConfig (γ t)) := by
    have h := hc.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, hzero] at h
    exact (h.eventually he).mono fun t ht => ht.symm
  have hh := hd'.congr_of_eventuallyEq he'
  rw [show liftBasisDeriv a f q = _ from LocScore.wordDeriv_singleton _ _ _ _ hh]
  exact hh

private theorem basis_local_sum {G : Type} [Fintype G] (q : Config G n)
    (a : LiftLabel G n) (f : K → Config G n → ℝ)
    (hs : ∀ k, ∃ F : (G → Amb n) → ℝ, DifferentiableAt ℝ F (ambientConfig q) ∧
      ∀ᶠ p in 𝓝 q, F (ambientConfig p) = f k p) :
    liftBasisDeriv a (fun p => ∑ k, f k p) q = ∑ k, liftBasisDeriv a (f k) q := by
  apply LocScore.wordDeriv_singleton
  apply HasDerivAt.fun_sum
  intro k _
  obtain ⟨F, hF, he⟩ := hs k
  exact local_trace_deriv q a _ F hF he

omit [Fintype G] [Fintype H] in
private theorem join_left_continuous (V : Config H n) :
    Continuous (fun q : Config G n => Sum.elim q V) := by
  apply continuous_pi
  intro j
  cases j with
  | inl x => exact continuous_apply x
  | inr y => exact continuous_const

omit [Fintype G] [Fintype H] in
private theorem join_right_continuous (q : Config G n) :
    Continuous (fun V : Config H n => Sum.elim q V) := by
  apply continuous_pi
  intro j
  cases j with
  | inl x => exact continuous_const
  | inr y => exact continuous_apply y

private theorem column_slice_left (U : LiftKernel G H n) (q : Config G n)
    (V : Config H n) (x : LiftLabel G n) (a : LiftLabel H n)
    (h : ∃ F : (G ⊕ H → Amb n) → ℝ,
      ContDiffAt ℝ (⊤ : ENat) F (ambientConfig (Sum.elim q V)) ∧
      ∀ᶠ p in 𝓝 (Sum.elim q V), F (ambientConfig p) = U (p ∘ Sum.inl) (p ∘ Sum.inr) x a) :
    ∃ F : (G → Amb n) → ℝ, DifferentiableAt ℝ F (ambientConfig q) ∧
      ∀ᶠ p in 𝓝 q, F (ambientConfig p) = U p V x a := by
  obtain ⟨F, hF, he⟩ := h
  let f : (G → Amb n) → (G ⊕ H → Amb n) := fun u => Sum.elim u (ambientConfig V)
  have hf : ContDiff ℝ 1 f := by
    apply contDiff_pi.mpr
    intro j
    cases j with
    | inl j => exact contDiff_apply ℝ _ j
    | inr j => exact contDiff_const
  have hbase : f (ambientConfig q) = ambientConfig (Sum.elim q V) := by
    funext j; cases j <;> rfl
  refine ⟨F ∘ f, ?_, ?_⟩
  · rw [← hbase] at hF
    exact (hF.differentiableAt (by simp)).comp _ (hf.differentiable (by simp) _)
  · have h' := (join_left_continuous V).continuousAt (x := q)
    filter_upwards [h'.tendsto.eventually he] with p hp
    have e : f (ambientConfig p) = ambientConfig (Sum.elim p V) := by
      funext j; cases j <;> rfl
    simpa only [Function.comp_apply, e, Sum.elim_comp_inl, Sum.elim_comp_inr] using hp

private theorem column_slice_right (U : LiftKernel G H n) (q : Config G n)
    (V : Config H n) (x : LiftLabel G n) (a : LiftLabel H n)
    (h : ∃ F : (G ⊕ H → Amb n) → ℝ,
      ContDiffAt ℝ (⊤ : ENat) F (ambientConfig (Sum.elim q V)) ∧
      ∀ᶠ p in 𝓝 (Sum.elim q V), F (ambientConfig p) = U (p ∘ Sum.inl) (p ∘ Sum.inr) x a) :
    ∃ F : (H → Amb n) → ℝ, DifferentiableAt ℝ F (ambientConfig V) ∧
      ∀ᶠ p in 𝓝 V, F (ambientConfig p) = U q p x a := by
  obtain ⟨F, hF, he⟩ := h
  let f : (H → Amb n) → (G ⊕ H → Amb n) := fun u => Sum.elim (ambientConfig q) u
  have hf : ContDiff ℝ 1 f := by
    apply contDiff_pi.mpr
    intro j
    cases j with
    | inl j => exact contDiff_const
    | inr j => exact contDiff_apply ℝ _ j
  have hbase : f (ambientConfig V) = ambientConfig (Sum.elim q V) := by
    funext j; cases j <;> rfl
  refine ⟨F ∘ f, ?_, ?_⟩
  · rw [← hbase] at hF
    exact (hF.differentiableAt (by simp)).comp _ (hf.differentiable (by simp) _)
  · have h' := (join_right_continuous q).continuousAt (x := V)
    filter_upwards [h'.tendsto.eventually he] with p hp
    have e : f (ambientConfig p) = ambientConfig (Sum.elim q p) := by
      funext j; cases j <;> rfl
    simpa only [Function.comp_apply, e, Sum.elim_comp_inl, Sum.elim_comp_inr] using hp

/-- Local rotation equivariance and smoothness imply both site sums for the physical source. -/
theorem bracket_site_sums (hB : PinBracketConstants.Stmt) (U : LiftKernel G H n)
    (q : Config G n) (V : Config H n)
    (he : ∀ᶠ p in 𝓝 (Sum.elim q V),
      (∀ a : Bg.RotPlane n → ℝ, U (p ∘ Sum.inl) (p ∘ Sum.inr) *ᵥ
        (fun y => a y.2) = fun x => a x.2) ∧
      ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) B,
        U (rotConfig r (p ∘ Sum.inl)) (rotConfig r (p ∘ Sum.inr)) *ᵥ liftConj r B =
          liftConj r (U (p ∘ Sum.inl) (p ∘ Sum.inr) *ᵥ B))
    (hs : ∀ x a, ∃ F : (G ⊕ H → Amb n) → ℝ,
      ContDiffAt ℝ (⊤ : ENat) F (ambientConfig (Sum.elim q V)) ∧
      ∀ᶠ p in 𝓝 (Sum.elim q V), F (ambientConfig p) = U (p ∘ Sum.inl) (p ∘ Sum.inr) x a)
    (a b : Bg.RotPlane n) (Y Z : H) (x : LiftLabel G n) :
    (∑ u, pinSource U q V (.inr ((u,a),(Z,b))) x) = 0 ∧
    (∑ v, pinSource U q V (.inr ((Y,a),(v,b))) x) = 0 := by
  classical
  have hz := hB G H U (Sum.elim q V) he hs
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hz
  have hcol (r : Config G n) (W : Config H n) (u : H) (c : Bg.RotPlane n) :
      (U r W *ᵥ pinBasis (u,c)) x = U r W x (u,c) := by
    simp [pinBasis, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hl (c : Bg.RotPlane n) (B : LiftLabel H n → ℝ) :
      (∑ u, pinBracket U (pinBasis (u,c)) B q V x) = 0 := by
    rw [← bracket_sum_left U (fun u => pinBasis (u,c)) B q V x]
    · rw [basis_sum]
      exact congrFun (hz (fun τ => if τ = c then 1 else 0) B).1 x
    · intro α
      simp_rw [hcol]
      exact basis_local_sum q α _ fun u => column_slice_left U q V x (u,c) (hs x (u,c))
    · intro α
      simp_rw [hcol]
      exact basis_local_sum V α _ fun u => column_slice_right U q V x (u,c) (hs x (u,c))
  constructor
  · exact hl a (pinBasis (Z,b))
  · simp only [pinSource, bracket_skew U (pinBasis (Y,a)), sum_neg_distrib, hl, neg_zero]

end

end SigmaModel.PinZeroSums




