module

public import SigmaModel.Proofs.Pin.LocalResidual.Algebra
public import SigmaModel.Proofs.Tools.History.SmoothKernel

/-! Joint measurability of the residual of L4555, with the output held fixed
while differentiating. -/

public section

open scoped Matrix Topology
namespace SigmaModel.PinLocalResidual

open Bg Tools

private theorem generator_continuous {Ω G : Type} [TopologicalSpace Ω] {n : ℕ}
    (F : Ω → LiftLabel G n → ℝ) (h : ∀ a, Continuous (fun q => F q a)) (x : G) :
    Continuous (fun q => liftGenerator (F q) x) := by
  unfold liftGenerator
  exact continuous_finsetSum _ (fun τ _ => (h (x,τ)).smul continuous_const)

private theorem planeCoord_continuous {Ω : Type} [TopologicalSpace Ω] {n : ℕ}
    (F : Ω → Amb n →L[ℝ] Amb n) (h : Continuous F) (τ : RotPlane n) :
    Continuous (fun q => liftPlaneCoord τ (F q)) := by
  change Continuous (fun q => (F q (EuclideanSpace.single τ.1.1 1)) τ.1.2)
  exact (EuclideanSpace.proj τ.1.2).continuous.comp (h.clm_apply continuous_const)

private theorem comm_continuous {Ω G : Type} [TopologicalSpace Ω] {n : ℕ}
    (F H : Ω → LiftLabel G n → ℝ)
    (hf : ∀ a, Continuous (fun q => F q a)) (hh : ∀ a, Continuous (fun q => H q a))
    (a : LiftLabel G n) : Continuous (fun q => pinComm (F q) (H q) a) := by
  unfold pinComm
  apply planeCoord_continuous
  exact ((generator_continuous F hf a.1).mul (generator_continuous H hh a.1)).sub
    ((generator_continuous H hh a.1).mul (generator_continuous F hf a.1))

private theorem vertical_continuous {G : Type} [Fintype G] {n : ℕ}
    (a b : LiftLabel G n) :
    Continuous (fun q : Config G n => pinVertical q (pinBasis a) b) := by
  unfold pinVertical FormCalc.verticalPart FormCalc.horizontalPart
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  fun_prop

theorem source_continuous {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (hU : LiftSmoothKernel U) (S : PinSource Y n) (x : LiftLabel X n) :
    Continuous (fun q : Config X n × Config Y n => pinSource U q.1 q.2 S x) := by
  classical
  have hcoeff (a : LiftLabel X n) (b : LiftLabel Y n) :
      Continuous (fun q : Config X n × Config Y n => U q.1 q.2 a b) := by
    exact (continuous_apply b).comp ((continuous_apply a).comp (smoothKernel_continuous hU))
  rcases S with a | ⟨a,b⟩
  · simp only [pinSource, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ => (hcoeff x j).mul
      ((vertical_continuous a j).comp continuous_snd))
  · have hvec (a : LiftLabel Y n) (x : LiftLabel X n) :
        Continuous (fun q : Config X n × Config Y n => (U q.1 q.2 *ᵥ pinBasis a) x) := by
      simpa only [kernel_basis] using hcoeff x a
    have hleft (a b : LiftLabel Y n) :
        Continuous (fun q : Config X n × Config Y n =>
          liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) x) q.1 q.2) := by
      simp only [kernel_basis]
      obtain ⟨F,hF,htrace⟩ := liftAlong_smooth hU (pinBasis a) (smoothKernel_coeff_smooth hU x b)
      have he : (fun q : Config X n × Config Y n =>
          liftAlong U (pinBasis a) (fun r W => U r W x b) q.1 q.2) =
          fun q => F (ambientConfig q.1, ambientConfig q.2) :=
        funext fun q => (htrace q.1 q.2).symm
      rw [he]
      exact hF.continuous.comp (by unfold ambientConfig; fun_prop)
    have hcomm := comm_continuous _ _ (hvec a) (hvec b) x
    have hprod : Continuous (fun q : Config X n × Config Y n =>
        (U q.1 q.2 *ᵥ pinComm (pinBasis a) (pinBasis b)) x) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ (fun j _ => (hcoeff x j).mul continuous_const)
    exact ((hprod.sub hcomm).add (hleft a b)).sub (hleft b a)

theorem joint_smooth_basis_left {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (f : Config X n → Config Y n → ℝ)
    (h : PinSmooth (fun q : Config (X ⊕ Y) n => f (q ∘ Sum.inl) (q ∘ Sum.inr))) :
    ∀ a : LiftLabel X n, Continuous (fun q : Config X n × Config Y n =>
      liftBasisDeriv a (fun r => f r q.2) q.1) := by
  obtain ⟨F,hF,htrace⟩ := h
  let G := fun p : (X → Amb n) × (Y → Amb n) => F (Sum.elim p.1 p.2)
  have hG : ContDiff ℝ (⊤ : ENat) G := by
    apply hF.comp
    exact contDiff_pi.mpr fun j => by cases j <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have htr (q : Config X n) (V : Config Y n) : G (ambientConfig q, ambientConfig V) = f q V := by
    have ht := htrace (Sum.elim q V)
    change F (ambientConfig (Sum.elim q V)) = f q V at ht
    rw [← ht]
    unfold G
    congr 1
    funext j
    cases j <;> rfl
  intro a
  obtain ⟨H,hH,he⟩ := basisDeriv_smooth_left a ⟨G,hG,htr⟩
  have heq : (fun q : Config X n × Config Y n => liftBasisDeriv a (fun r => f r q.2) q.1) =
      fun q => H (ambientConfig q.1,ambientConfig q.2) :=
    funext fun q => (he q.1 q.2).symm
  rw [heq]
  exact hH.continuous.comp (by unfold ambientConfig; fun_prop)

theorem joint_smooth_continuous {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (f : Config X n → Config Y n → ℝ)
    (h : PinSmooth (fun q : Config (X ⊕ Y) n => f (q ∘ Sum.inl) (q ∘ Sum.inr))) :
    Continuous (fun q : Config X n × Config Y n => f q.1 q.2) := by
  obtain ⟨F,hF,htrace⟩ := h
  have he : (fun q : Config X n × Config Y n => f q.1 q.2) =
      fun q => F (ambientConfig (Sum.elim q.1 q.2)) := by
    funext q
    exact (htrace (Sum.elim q.1 q.2)).symm
  rw [he]
  apply hF.continuous.comp
  apply continuous_pi
  intro j
  cases j <;> simp only [ambientConfig,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem residual_continuous {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (hU : LiftSmoothKernel U) (S : PinSource Y n)
    (action : Config X n → Config Y n → ℝ)
    (hact : PinSmooth (fun q : Config (X ⊕ Y) n => action (q ∘ Sum.inl) (q ∘ Sum.inr)))
    (C : Config X n → Config Y n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (hC : ∀ a b, PinSmooth (fun q : Config (X ⊕ Y) n => C (q ∘ Sum.inl) (q ∘ Sum.inr) a b))
    (x : X) :
    Continuous (fun q : Config X n × Config Y n =>
      liftGenerator (pinSource U q.1 q.2 S -
        pinDiv (fun r => action r q.2) (fun r => C r q.2) q.1) x (q.1 x)) := by
  have hdiv (a : LiftLabel X n) :
      Continuous (fun q : Config X n × Config Y n =>
        pinDiv (fun r => action r q.2) (fun r => C r q.2) q.1 a) := by
    unfold pinDiv liftDiv
    apply Continuous.add
    · apply continuous_finsetSum
      intro b _
      exact ((joint_smooth_continuous (fun q V => C q V b a) (hC b a)).mul
        (joint_smooth_basis_left action hact b)).sub
        (joint_smooth_basis_left (fun q V => C q V b a) (hC b a) b)
    · apply Continuous.div_const
      exact continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
        (joint_smooth_continuous (fun q V => C q V b c) (hC b c)).mul continuous_const
  exact (generator_continuous _ (fun a => (source_continuous U hU S a).sub (hdiv a)) x).clm_apply
    (continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst))

end SigmaModel.PinLocalResidual

