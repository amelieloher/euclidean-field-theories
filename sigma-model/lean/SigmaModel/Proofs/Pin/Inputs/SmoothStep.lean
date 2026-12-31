module

public import SigmaModel.Proofs.Pin.Inputs.SmoothAlgebra
public import SigmaModel.Proofs.Pin.Inputs.RotationSmooth
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Smoothness of the local primitive operations (L4601–L4618). -/

public section

namespace SigmaModel.PinInputs

open Bg Tools LiftTwisted
open scoped Matrix
noncomputable section

variable {n : ℕ} {G I Y : Type} [Fintype G] [Fintype I] [Fintype Y]

omit [Fintype I] in
theorem generator_entry_smooth (A : Config G n → LiftLabel I n → ℝ)
    (hA : ∀ a, PinSmooth (fun q => A q a)) (x : I) (a b : Fin n) :
    PinSmooth (fun q => spinMatrix (liftGenerator (A q) x) a b) := by
  choose f hf ef using hA
  let F (u : G → Amb n) := ∑ τ : RotPlane n, f (x,τ) u • planeGenerator τ
  have hF : ContDiff ℝ (⊤ : ENat) F :=
    ContDiff.sum fun τ _ => (hf (x,τ)).smul contDiff_const
  refine ⟨fun u => F u (EuclideanSpace.single b 1) a, ?_, ?_⟩
  · exact (EuclideanSpace.proj a).contDiff.comp (hF.clm_apply contDiff_const)
  · intro q
    simp only [F, ef, spinMatrix, liftGenerator]

omit [Fintype I] in
theorem vertical_smooth (A : Config G n → LiftLabel I n → ℝ)
    (hA : ∀ a, PinSmooth (fun q => A q a)) (e : I → G) (a : LiftLabel I n) :
    PinSmooth (fun q => pinVertical (q ∘ e) (A q) a) := by
  have hs (j : Fin n) : PinSmooth (fun q : Config G n => (q (e a.1) : Amb n) j) :=
    ⟨fun u => u (e a.1) j, by fun_prop, fun _ => rfl⟩
  have hm (j k : Fin n) := generator_entry_smooth A hA a.1 j k
  unfold pinVertical FormCalc.verticalPart FormCalc.horizontalPart
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Function.comp_apply]
  exact (hm _ _).sub (((PinSmooth.sum fun j => (hm _ j).mul (hs j)).mul (hs _)).sub
    ((hs _).mul (PinSmooth.sum fun j => (hm _ j).mul (hs j))))

omit [Fintype I] in
theorem mulVec_smooth {U : Config G n → Matrix I Y ℝ} {A : Config G n → Y → ℝ}
    (hU : ∀ a b, PinSmooth (fun q => U q a b)) (hA : ∀ b, PinSmooth (fun q => A q b))
    (a : I) : PinSmooth (fun q => (U q *ᵥ A q) a) := by
  unfold Matrix.mulVec dotProduct
  exact PinSmooth.sum fun b => (hU a b).mul (hA b)

omit [Fintype I] in
theorem liftTensor_smooth {U : Config G n → Matrix I Y ℝ} {T : Config G n → Matrix Y Y ℝ}
    (hU : ∀ a b, PinSmooth (fun q => U q a b)) (hT : ∀ a b, PinSmooth (fun q => T q a b))
    (a b : I) : PinSmooth (fun q => liftTensor (U q) (T q) a b) := by
  simp only [liftTensor, Matrix.mul_apply, Matrix.transpose_apply]
  exact PinSmooth.sum fun c => (PinSmooth.sum fun d => (hU a d).mul (hT d c)).mul (hU b c)

omit [Fintype I] in
theorem comm_smooth {A B : Config G n → LiftLabel I n → ℝ}
    (hA : ∀ a, PinSmooth (fun q => A q a)) (hB : ∀ a, PinSmooth (fun q => B q a))
    (a : LiftLabel I n) : PinSmooth (fun q => pinComm (A q) (B q) a) := by
  unfold pinComm liftPlaneCoord spinMatrix
  simp only [sub_apply]
  have hs (C : Config G n → LiftLabel I n → ℝ)
      (hC : ∀ a, PinSmooth (fun q => C q a)) :
      ∃ F : (G → Amb n) → Amb n →L[ℝ] Amb n,
        ContDiff ℝ (⊤ : ENat) F ∧ ∀ q, F (ambientConfig q) = liftGenerator (C q) a.1 := by
    choose f hf ef using hC
    refine ⟨fun u => ∑ τ : RotPlane n, f (a.1,τ) u • planeGenerator τ,
      ContDiff.sum fun τ _ => (hf (a.1,τ)).smul contDiff_const, ?_⟩
    intro q
    simp only [liftGenerator, ef]
  obtain ⟨F,hF,eF⟩ := hs A hA
  obtain ⟨K,hK,eK⟩ := hs B hB
  refine ⟨fun u => (F u (K u (EuclideanSpace.single a.2.1.1 1)) -
    K u (F u (EuclideanSpace.single a.2.1.1 1))) a.2.1.2, ?_, ?_⟩
  · have h1 := hF.clm_apply (hK.clm_apply (contDiff_const
      (c := EuclideanSpace.single a.2.1.1 (1:ℝ))))
    have h2 := hK.clm_apply (hF.clm_apply (contDiff_const
      (c := EuclideanSpace.single a.2.1.1 (1:ℝ))))
    exact (EuclideanSpace.proj a.2.1.2).contDiff.comp (h1.sub h2)
  · intro q
    simp only [eF,eK]
    rfl

/-- Differentiation with respect to a second spin product, with the first fixed. -/
theorem frozen_deriv_smooth {f : Config G n → Config I n → ℝ}
    (hf : PinSmooth (fun q => f (q ∘ Sum.inl) (q ∘ Sum.inr)))
    (e : I → G) (a : LiftLabel I n) :
    PinSmooth (fun q => liftBasisDeriv a (f q) (q ∘ e)) :=
  PinSmooth.pullback_pair (basisDeriv_smooth_right a hf.pair : LiftTwisted.Smooth _) id e

theorem pinDiv_smooth {D : Config G n → Config I n → ℝ}
    {C : Config G n → Config I n → Matrix (LiftLabel I n) (LiftLabel I n) ℝ}
    (hD : PinSmooth (fun q => D (q ∘ Sum.inl) (q ∘ Sum.inr)))
    (hC : ∀ a b, PinSmooth (fun q => C (q ∘ Sum.inl) (q ∘ Sum.inr) a b))
    (e : I → G) (a : LiftLabel I n) :
    PinSmooth (fun q => pinDiv (D q) (C q) (q ∘ e) a) := by
  unfold pinDiv liftDiv
  apply PinSmooth.add
  · apply PinSmooth.sum
    intro b
    exact ((hC b a).pullback (Sum.elim id e) |>.mul (frozen_deriv_smooth hD e b)).sub
      (frozen_deriv_smooth (hC b a) e b)
  · apply PinSmooth.div_const
    exact PinSmooth.sum fun b => PinSmooth.sum fun c =>
      ((hC b c).pullback (Sum.elim id e)).mul (PinSmooth.const _)

private theorem fixed_bracket_smooth {U : LiftKernel I Y n}
    (hU : LiftSmoothKernel U) (A B : LiftLabel Y n → ℝ) (a : LiftLabel I n) :
    LiftTwisted.Smooth (fun q V => pinBracket U A B q V a) := by
  have hu (b c) : PinSmooth (fun r : Config (I ⊕ Y) n =>
      U (r ∘ Sum.inl) (r ∘ Sum.inr) b c) :=
    PinSmooth.pullback_pair (smoothKernel_coeff_smooth hU b c : LiftTwisted.Smooth _)
      Sum.inl Sum.inr
  apply PinSmooth.pair
  unfold pinBracket
  apply PinSmooth.sub
  apply PinSmooth.add
  apply PinSmooth.sub
  · exact mulVec_smooth (A := fun _ => pinComm A B) hu
      (fun b => PinSmooth.const (pinComm A B b)) a
  · have hA (b : LiftLabel I n) := mulVec_smooth (A := fun _ => A) hu
        (fun c => PinSmooth.const (A c)) b
    have hB (b : LiftLabel I n) := mulVec_smooth (A := fun _ => B) hu
        (fun c => PinSmooth.const (B c)) b
    exact comm_smooth (A := fun q => U (q ∘ Sum.inl) (q ∘ Sum.inr) *ᵥ A)
      (B := fun q => U (q ∘ Sum.inl) (q ∘ Sum.inr) *ᵥ B) hA hB a
  · exact PinSmooth.pullback_pair (liftAlong_smooth hU A (coeff_smooth hU B a) :
      LiftTwisted.Smooth _) Sum.inl Sum.inr
  · exact PinSmooth.pullback_pair (liftAlong_smooth hU B (coeff_smooth hU A a) :
      LiftTwisted.Smooth _) Sum.inl Sum.inr

theorem bracketTwo_smooth {U : LiftKernel I Y n} (hU : LiftSmoothKernel U)
    {T : Config G n → Matrix (LiftLabel Y n) (LiftLabel Y n) ℝ}
    (hT : ∀ b c, PinSmooth (fun q => T q b c)) (e : I → G) (d : Y → G)
    (a : LiftLabel I n) :
    PinSmooth (fun q => pinBracketTwo U (T q) (q ∘ e) (q ∘ d) a) := by
  unfold pinBracketTwo
  apply PinSmooth.div_const
  exact PinSmooth.sum fun b => PinSmooth.sum fun c =>
    (hT b c).mul (PinSmooth.pullback_pair
      (fixed_bracket_smooth hU (pinBasis b) (pinBasis c) a) e d)

section Local

variable {L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i order : ℕ)

omit [NeZero L] in
theorem cutoff_smooth (x y : X.Grp i) (r near far : ℝ) :
    LiftTwisted.Smooth (D.pinCutoff X i x y r near far) := by
  classical
  apply PinSmooth.pair
  let S := X.liftBlocks D.grid i x r ∪ X.liftBlocks D.grid i y r
  have hd (a b : X.Grp i ⊕ X.Grp (i + 1)) (c : ℝ) :
      PinSmooth (fun q : Config (X.Grp i ⊕ X.Grp (i + 1)) n =>
        (Real.sqrt c * ‖(q a : Amb n) - q b‖)^2) := by
    refine ⟨fun u => Real.sqrt c ^ 2 * ‖u a - u b‖^2,
      contDiff_const.mul (((contDiff_apply ℝ _ a).sub (contDiff_apply ℝ _ b)).norm_sq ℝ),
      fun q => by simp only [ambientConfig, mul_pow]⟩
  have hc : ∀ a, PinSmooth (fun q : Config (X.Grp i ⊕ X.Grp (i + 1)) n =>
      X.liftPatchChords D.grid D.strength D.nextStrength i S
        (q ∘ Sum.inl) (q ∘ Sum.inr) a ^ 2) := by
    intro a
    rcases a with a | a | a <;>
      simp only [TorusChain.liftPatchChords, S] <;>
      split <;>
      first
      | exact PinSmooth.const _
      | simpa only [TorusChain.liftFineChord, Periods.diff, Function.comp_apply] using
          hd (Sum.inl ((X.per i).tip a)) (Sum.inl a.1) D.strength
      | simpa only [TorusChain.liftFineChord, Periods.diff, Function.comp_apply] using
          hd (Sum.inr ((X.per (i + 1)).tip a)) (Sum.inr a.1) D.nextStrength
      | simpa only [TorusChain.liftParentChord, Function.comp_apply] using
          hd (Sum.inl a) (Sum.inr ((X.per i).blockOf D.grid (X.per (i + 1)) a)) D.strength
  choose F hF eF using hc
  have hcut : ContDiff ℝ (⊤ : ENat) (descendingCutoff (near^2) (far^2)) := by
    unfold descendingCutoff
    fun_prop
  refine ⟨fun u => ∏ a, descendingCutoff (near^2) (far^2) (F a u),
    contDiff_prod (fun a _ => hcut.comp (hF a)), ?_⟩
  intro q
  simp only [LiftStepData.pinCutoff, ← eF, S]

theorem local_smooth (hD : PinPatchCoefficients D order X i)
    {h : Config G n → LiftLabel (X.Grp (i+1)) n → ℝ}
    {T : Config G n → Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ}
    (hh : ∀ a, PinSmooth (fun q => h q a))
    (hT : ∀ a b, PinSmooth (fun q => T q a b))
    (e : X.Grp i → G) (d : X.Grp (i+1) → G) (a b : LiftLabel (X.Grp i) n) :
    PinSmooth (fun q => D.pinLocal order X i (q ∘ e) (q ∘ d) (h q) (T q) a b) := by
  simp only [LiftStepData.pinLocal, Matrix.of_apply]
  have hc (S : PinSource (X.Grp (i+1)) n) :
      PinSmooth (fun q => D.pinLocalTensor order X i (q ∘ e) (q ∘ d) S a b) :=
    PinSmooth.pullback_pair
      (f := fun q V => D.pinLocalTensor order X i q V S a b) ((hD S).2 a b |>.1.pair) e d
  exact (PinSmooth.sum fun c => (hh c).mul (hc (.inl c))).add
    ((PinSmooth.sum fun c => PinSmooth.sum fun f => (hT c f).mul (hc (.inr (c,f)))).div_const 2)

theorem fieldSource_smooth (hU : LiftSmoothKernel (D.kernel X i))
    {h : Config G n → LiftLabel (X.Grp (i+1)) n → ℝ}
    {T : Config G n → Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ}
    (hh : ∀ a, PinSmooth (fun q => h q a))
    (hT : ∀ a b, PinSmooth (fun q => T q a b))
    (e : X.Grp i → G) (d : X.Grp (i+1) → G) (a : LiftLabel (X.Grp i) n) :
    PinSmooth (fun q => D.pinFieldSource X i (q ∘ e) (q ∘ d) (h q, T q) a) := by
  have hu b c := PinSmooth.pullback_pair
    (smoothKernel_coeff_smooth hU b c : LiftTwisted.Smooth _) e d
  exact (mulVec_smooth hu (vertical_smooth h hh d) a).add
    (bracketTwo_smooth hU hT e d a)

private theorem rotation_entry_smooth {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (e d : G) (a b : Fin n) :
    PinSmooth (fun q : Config G n => spinMatrix (pinRotation δ (q e) (q d)) a b) := by
  obtain ⟨R,hR,he⟩ := pinRotation_smooth (n := n) hδ hδ'
  refine ⟨fun u => spinMatrix (R (u e,u d)) a b, ?_, ?_⟩
  · exact (EuclideanSpace.proj a).contDiff.comp
      ((hR.comp ((contDiff_apply ℝ _ e).prodMk (contDiff_apply ℝ _ d))).clm_apply
        contDiff_const)
  · intro q
    simp only [ambientConfig, he]

omit [NeZero L] in
theorem transport_smooth (K : ℝ) (hK : 0 < K) (hb : 1 < D.strength)
    {h : Config G n → LiftLabel (X.Grp (i+1)) n → ℝ}
    (hh : ∀ a, PinSmooth (fun q => h q a))
    (e : X.Grp i → G) (d : X.Grp (i+1) → G) (a : LiftLabel (X.Grp i) n) :
    PinSmooth (fun q => D.pinTransport K X i (q ∘ e) (q ∘ d) (h q) a) := by
  unfold LiftStepData.pinTransport
  apply PinSmooth.sum
  intro Y
  apply PinSmooth.mul (PinSmooth.const _)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Function.comp_apply]
  let δ := min (1/4) (K * spinNoise D.strength * Real.log D.strength *
    (1 + (X.per (i+1)).dist ((X.per i).blockOf D.grid (X.per (i+1)) a.1) Y))
  have hδ : 0 < δ := by
    unfold δ spinNoise
    have hb' := zero_lt_one.trans hb
    have hd := Tools.dist_nonneg (X.per (i+1))
      ((X.per i).blockOf D.grid (X.per (i+1)) a.1) Y
    exact lt_min (by norm_num) (mul_pos
      (mul_pos (mul_pos hK (inv_pos.mpr (Real.sqrt_pos.2 hb'))) (Real.log_pos hb))
      (by linarith))
  have hrot := rotation_entry_smooth (n := n) hδ (le_min_iff.mp le_rfl |>.1) (d Y) (e a.1)
  exact PinSmooth.sum fun j => (PinSmooth.sum fun k =>
    (hrot _ _).mul (generator_entry_smooth h hh Y k j)).mul (hrot _ _)

theorem localDiv_smooth (hD : PinPatchCoefficients D order X i)
    {U : Config (X.Grp i) n → Config (X.Grp (i+1)) n → ℝ} (hU : LiftTwisted.Smooth U)
    {h : Config G n → LiftLabel (X.Grp (i+1)) n → ℝ}
    {T : Config G n → Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ}
    (hh : ∀ a, PinSmooth (fun q => h q a))
    (hT : ∀ a b, PinSmooth (fun q => T q a b))
    (e : X.Grp i → G) (d : X.Grp (i+1) → G) (a : LiftLabel (X.Grp i) n) :
    PinSmooth (fun q => pinDiv (fun r => U r (q ∘ d))
      (fun r => D.pinLocal order X i r (q ∘ d) (h q) (T q)) (q ∘ e) a) := by
  apply pinDiv_smooth
  · exact PinSmooth.pullback_pair hU Sum.inr (Sum.inl ∘ d)
  · intro b c
    exact local_smooth D X i order hD (fun a => (hh a).pullback Sum.inl)
      (fun a b => (hT a b).pullback Sum.inl) Sum.inr (Sum.inl ∘ d) b c

theorem step_smooth (hD : PinPatchCoefficients D order X i)
    (hkernel : LiftSmoothKernel (D.kernel X i))
    {U : Config (X.Grp i) n → Config (X.Grp (i+1)) n → ℝ} (hU : LiftTwisted.Smooth U)
    (K : ℝ) (hK : 0 < K) (hb : 1 < D.strength)
    {h : Config G n → LiftLabel (X.Grp (i+1)) n → ℝ}
    {T : Config G n → Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ}
    (hh : ∀ a, PinSmooth (fun q => h q a))
    (hT : ∀ a b, PinSmooth (fun q => T q a b))
    (e : X.Grp i → G) (d : X.Grp (i+1) → G) :
    let P := fun q => D.pinStep order K X i (fun r => U r (q ∘ d))
      (q ∘ e) (q ∘ d) (h q, T q)
    (∀ a, PinSmooth (fun q => (P q).1 a)) ∧
      ∀ a b, PinSmooth (fun q => (P q).2 a b) := by
  dsimp only [LiftStepData.pinStep]
  have hs a := fieldSource_smooth D X i hkernel hh hT e d a
  have hd a := localDiv_smooth D X i order hD hU hh hT e d a
  have ht a := transport_smooth D X i K hK hb hh e d a
  have hu a b := PinSmooth.pullback_pair
    (smoothKernel_coeff_smooth hkernel a b : LiftTwisted.Smooth _) e d
  constructor
  · intro a
    have hv := vertical_smooth
      (fun q => D.pinFieldSource X i (q ∘ e) (q ∘ d) (h q,T q) -
        pinDiv (fun r => U r (q ∘ d))
          (fun r => D.pinLocal order X i r (q ∘ d) (h q) (T q)) (q ∘ e) -
        D.pinTransport K X i (q ∘ e) (q ∘ d) (h q))
      (fun a => ((hs a).sub (hd a)).sub (ht a)) e a
    exact (ht a).add ((PinSmooth.pullback_pair
      (cutoff_smooth D X i a.1 a.1 _ _ _) e d).mul hv)
  · intro a b
    exact (local_smooth D X i order hD hh hT e d a b).add (liftTensor_smooth hu hT a b)

end Local

end
end SigmaModel.PinInputs
