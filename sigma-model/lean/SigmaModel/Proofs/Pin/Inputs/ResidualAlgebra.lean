module

public import SigmaModel.Proofs.Pin.Inputs.SmoothStep
public import SigmaModel.Proofs.Pin.VerticalBounds.Fields
public import SigmaModel.Proofs.Pin.HistoryWedge.Calculus
public import SigmaModel.Proofs.Pin.Transport.Split

/-! Linearity of the residual in its fixed outgoing amplitudes (L4619–L4623). -/

public section

namespace SigmaModel.PinInputs

open scoped Matrix
open PinHistoryWedge PinVerticalProof

variable {n : ℕ} {G Y I : Type} [Fintype G] [Fintype Y] [Fintype I]

theorem pinDiv_sum (D : Config G n → ℝ) (w : I → ℝ)
    (C : I → Config G n → Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (hC : ∀ s a b, PinSmooth (fun q => C s q a b))
    (q : Config G n) (a : LiftLabel G n) :
    pinDiv D (fun q => ∑ s, w s • C s q) q a = ∑ s, w s * pinDiv D (C s) q a := by
  classical
  have hd (b : LiftLabel G n) :
      liftBasisDeriv b (fun r => (∑ s, w s • C s r) b a) q =
        ∑ s, w s * liftBasisDeriv b (fun r => C s r b a) q := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [basisDeriv_sum b q (fun s => (PinSmooth.const (w s)).mul (hC s b a))]
    apply Finset.sum_congr rfl
    intro s _
    rw [basisDeriv_mul b q (PinSmooth.const (w s)) (hC s b a), basisDeriv_const, zero_mul,
      zero_add]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hd
  simp only [pinDiv, liftDiv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hd,
    Finset.sum_mul, Finset.sum_sub_distrib, mul_add, mul_sub, Finset.mul_sum,
    Finset.sum_add_distrib, div_eq_mul_inv]
  rw [Finset.sum_comm (f := fun b s => w s * C s q b a * liftBasisDeriv b D q),
    Finset.sum_comm (f := fun b s => w s * liftBasisDeriv b (fun r => C s r b a) q)]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · calc
      _ = ∑ b, ∑ s, ∑ c, w s * C s q b c * pinComm (pinBasis b) (pinBasis c) a * 2⁻¹ := by
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ s, ∑ b, ∑ c, w s * C s q b c * pinComm (pinBasis b) (pinBasis c) a * 2⁻¹ :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        ring

/-- The weights of the two kinds of source, with the ordered-pair factor one half. -/
@[expose] noncomputable def sourceWeight (h : LiftLabel Y n → ℝ)
    (T : Matrix (LiftLabel Y n) (LiftLabel Y n) ℝ) :
    PinSource Y n → ℝ
  | .inl a => h a
  | .inr (a,b) => T a b / 2

theorem pinLocal_sum {L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain)
    (i order : ℕ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (h : LiftLabel (X.Grp (i+1)) n → ℝ)
    (T : Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ) :
    D.pinLocal order X i q V h T =
      ∑ S, sourceWeight h T S • D.pinLocalTensor order X i q V S := by
  ext a b
  simp only [LiftStepData.pinLocal, Matrix.of_apply, Matrix.sum_apply, Fintype.sum_sum_type,
    Matrix.smul_apply, smul_eq_mul, sourceWeight]
  congr 1
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem pinFieldSource_sum {L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain)
    (i : ℕ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (h : LiftLabel (X.Grp (i+1)) n → ℝ)
    (T : Matrix (LiftLabel (X.Grp (i+1)) n) (LiftLabel (X.Grp (i+1)) n) ℝ) :
    D.pinFieldSource X i q V (h,T) =
      ∑ S, sourceWeight h T S • pinSource (D.kernel X i) q V S := by
  classical
  obtain ⟨P,hP⟩ := pinVertical_linear V
  have he : h = ∑ a, h a • pinBasis a := by
    funext a
    simp [pinBasis, Pi.single_apply]
  have hv : pinVertical V h = ∑ a, h a • pinVertical V (pinBasis a) := by
    calc
      _ = P h := (hP h).symm
      _ = P (∑ a, h a • pinBasis a) := congrArg P he
      _ = _ := by
        rw [map_sum]
        simp only [map_smul]
        simp only [hP]
  change D.kernel X i q V *ᵥ pinVertical V h + pinBracketTwo (D.kernel X i) T q V =
    ∑ S, sourceWeight h T S • pinSource (D.kernel X i) q V S
  rw [hv, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Fintype.sum_sum_type, pinSource, sourceWeight]
  funext a
  simp only [pinBracketTwo, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [Fintype G] in
private theorem generator_action_linear (x : G) (v : Amb n) :
    ∃ F : (LiftLabel G n → ℝ) →ₗ[ℝ] Amb n, ∀ a, F a = liftGenerator a x v := by
  let F : (LiftLabel G n → ℝ) →ₗ[ℝ] Amb n :=
    { toFun := fun a => liftGenerator a x v
      map_add' := by
        intro a b
        simp [liftGenerator, Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_apply]
      map_smul' := by
        intro c a
        simp [liftGenerator, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, sum_apply] }
  exact ⟨F,fun _ => rfl⟩

theorem residual_field_eq {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
    {k : Fin (J+1)} (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (i : Fin J) (hpatch : PinPatchCoefficients (R.lift i) R.order X i)
    (q : X.LocHistory J n) :
    let P := R.atLevel X k A (i.val+1) q
    let U := X.pinConditionalAction R.grid R.strength R.beta i (q i.succ)
    let D := R.lift i
    D.pinFieldSource X i (q i.castSucc) (q i.succ) P -
      pinDiv U (fun r => D.pinLocal R.order X i r (q i.succ) P.1 P.2) (q i.castSucc) =
      ∑ S, sourceWeight P.1 P.2 S •
        (pinSource (D.kernel X i) (q i.castSucc) (q i.succ) S -
          pinDiv U (fun r => D.pinLocalTensor R.order X i r (q i.succ) S) (q i.castSucc)) := by
  dsimp only
  let D := R.lift i
  let v := q i.castSucc
  let V := q i.succ
  let P := R.atLevel X k A (i.val+1) q
  let U := X.pinConditionalAction R.grid R.strength R.beta i V
  let w := sourceWeight P.1 P.2
  let C := fun S r => D.pinLocalTensor R.order X i r V S
  have hC (S : PinSource (X.Grp (i.val+1)) n) (a b : LiftLabel (X.Grp i) n) :
      PinSmooth (fun r => C S r a b) := by
    obtain ⟨F,hF,eF⟩ := PinSmooth.pair
      (f := fun r V => D.pinLocalTensor R.order X i r V S a b) ((hpatch S).2 a b).1
    exact ⟨fun u => F (u,Bg.ambientConfig V), hF.comp
      (contDiff_id.prodMk contDiff_const), fun r => eF r V⟩
  have he : (fun r => D.pinLocal R.order X i r V P.1 P.2) = fun r => ∑ S, w S • C S r :=
    funext fun r => pinLocal_sum D X i R.order r V P.1 P.2
  have hd : pinDiv U (fun r => D.pinLocal R.order X i r V P.1 P.2) v =
      ∑ S, w S • pinDiv U (C S) v := by
    rw [he]
    funext a
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using pinDiv_sum U w C hC v a
  change D.pinFieldSource X i v V P - pinDiv U
    (fun r => D.pinLocal R.order X i r V P.1 P.2) v = _
  rw [show D.pinFieldSource X i v V P = _ from pinFieldSource_sum D X i v V P.1 P.2, hd,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  exact (smul_sub (w S) _ _).symm

theorem residual_action_eq {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
    {k : Fin (J+1)} (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (i : Fin J) (hi : i.val < k.val)
    (hpatch : PinPatchCoefficients (R.lift i) R.order X i)
    (q : X.LocHistory J n) (x : X.Grp i) :
    liftGenerator (R.stepError X k A i q) x (q i.castSucc x) =
      ∑ S, sourceWeight (R.atLevel X k A (i.val+1) q).1 (R.atLevel X k A (i.val+1) q).2 S •
        X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x := by
  have hs := PinTransportSplit.proof X R k A i hi q x
  rw [hs.2]
  let D := R.lift i
  let v := q i.castSucc
  let V := q i.succ
  let P := R.atLevel X k A (i.val+1) q
  let U := X.pinConditionalAction R.grid R.strength R.beta i V
  let w := sourceWeight P.1 P.2
  let C := fun S r => D.pinLocalTensor R.order X i r V S
  have hC (S : PinSource (X.Grp (i.val+1)) n) (a b : LiftLabel (X.Grp i) n) :
      PinSmooth (fun r => C S r a b) := by
    obtain ⟨F,hF,eF⟩ := PinSmooth.pair
      (f := fun r V => D.pinLocalTensor R.order X i r V S a b) ((hpatch S).2 a b).1
    exact ⟨fun u => F (u,Bg.ambientConfig V), hF.comp
      (contDiff_id.prodMk contDiff_const), fun r => eF r V⟩
  have he : (fun r => D.pinLocal R.order X i r V P.1 P.2) = fun r => ∑ S, w S • C S r :=
    funext fun r => pinLocal_sum D X i R.order r V P.1 P.2
  have hd : pinDiv U (fun r => D.pinLocal R.order X i r V P.1 P.2) v =
      ∑ S, w S • pinDiv U (C S) v := by
    rw [he]
    funext a
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using pinDiv_sum U w C hC v a
  change liftGenerator (D.pinFieldSource X i v V P -
      pinDiv U (fun r => D.pinLocal R.order X i r V P.1 P.2) v) x (v x) =
      ∑ S, w S • X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x
  rw [show D.pinFieldSource X i v V P = _ from pinFieldSource_sum D X i v V P.1 P.2, hd]
  obtain ⟨F,hF⟩ := generator_action_linear x (v x : Amb n)
  rw [← hF, map_sub, map_sum, map_sum]
  simp only [map_smul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  change w S • F (pinSource (D.kernel X i) v V S) - w S • F (pinDiv U (C S) v) = _
  rw [← smul_sub, ← map_sub, hF]
  rfl

end SigmaModel.PinInputs



