module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Tools.History.SmoothKernel

/-! PinPatchTensor, L4400–L4411: smoothness of a source with a smooth lift kernel. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix
open Bg Tools

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem generator_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → LiftLabel X n → ℝ} (hA : ContDiff ℝ (⊤ : ENat) A) (x : X) :
    ContDiff ℝ (⊤ : ENat) (fun p => liftGenerator (A p) x) := by
  unfold liftGenerator
  exact ContDiff.sum fun τ _ => (contDiff_pi.mp hA (x,τ)).smul contDiff_const

theorem planeCoord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Amb n →L[ℝ] Amb n} (hA : ContDiff ℝ (⊤ : ENat) A) (τ : RotPlane n) :
    ContDiff ℝ (⊤ : ENat) (fun p => liftPlaneCoord τ (A p)) := by
  unfold liftPlaneCoord spinMatrix
  exact (EuclideanSpace.proj τ.1.2).contDiff.comp (hA.clm_apply contDiff_const)

theorem comm_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → LiftLabel X n → ℝ} (hA : ContDiff ℝ (⊤ : ENat) A)
    (hB : ContDiff ℝ (⊤ : ENat) B) (a : LiftLabel X n) :
    ContDiff ℝ (⊤ : ENat) (fun p => pinComm (A p) (B p) a) := by
  unfold pinComm
  have ha := generator_smooth hA a.1
  have hb := generator_smooth hB a.1
  exact planeCoord_smooth ((ha.mul hb).sub (hb.mul ha)) a.2

def ambientVertical (v : Y → Amb n) (A : LiftLabel Y n → ℝ) : LiftLabel Y n → ℝ :=
  fun a => FormCalc.verticalPart (v a.1) (spinMatrix (liftGenerator A a.1)) a.2.1.2 a.2.1.1

theorem ambientVertical_smooth (A : LiftLabel Y n → ℝ) :
    ContDiff ℝ (⊤ : ENat) (fun v : Y → Amb n => ambientVertical v A) := by
  apply contDiff_pi.mpr
  intro a
  unfold ambientVertical FormCalc.verticalPart FormCalc.horizontalPart
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  have hv (j : Fin n) : ContDiff ℝ (⊤ : ENat) (fun v : Y → Amb n => v a.1 j) :=
    (EuclideanSpace.proj j).contDiff.comp (contDiff_apply ℝ _ _)
  fun_prop

theorem source_smooth {U : LiftKernel X Y n} (hU : LiftSmoothKernel U)
    (S : PinSource Y n) :
    ∃ G : ((X → Amb n) × (Y → Amb n)) → LiftLabel X n → ℝ,
      ContDiff ℝ (⊤ : ENat) G ∧
      ∀ q V, G (ambientConfig q, ambientConfig V) = pinSource U q V S := by
  classical
  obtain ⟨M,hM,htrace⟩ := hU
  have hentry (a : LiftLabel X n) (b : LiftLabel Y n) :=
    contDiff_pi.mp (contDiff_pi.mp hM a) b
  have hmul (B : LiftLabel Y n → ℝ) :
      ContDiff ℝ (⊤ : ENat) (fun p => M p *ᵥ B) := by
    apply contDiff_pi.mpr
    intro a
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum fun b _ => (hentry a b).mul contDiff_const
  cases S with
  | inl a =>
    let G := fun p => M p *ᵥ ambientVertical p.2 (pinBasis a)
    refine ⟨G, ?_, fun q V => ?_⟩
    · apply contDiff_pi.mpr
      intro x
      unfold G Matrix.mulVec dotProduct
      exact ContDiff.sum fun b _ => (hentry x b).mul
        (contDiff_pi.mp ((ambientVertical_smooth (pinBasis a)).comp contDiff_snd) b)
    · change M (ambientConfig q, ambientConfig V) *ᵥ pinVertical V (pinBasis a) = _
      rw [htrace]
      rfl
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    have hl (x : LiftLabel X n) := liftAlong_smooth (U := U) ⟨M,hM,htrace⟩ (pinBasis a)
      (F := fun q V => (U q V *ᵥ pinBasis b) x)
      ⟨fun p => (M p *ᵥ pinBasis b) x, contDiff_pi.mp (hmul _) x,
        fun q V => by dsimp only; rw [htrace]⟩
    have hr (x : LiftLabel X n) := liftAlong_smooth (U := U) ⟨M,hM,htrace⟩ (pinBasis b)
      (F := fun q V => (U q V *ᵥ pinBasis a) x)
      ⟨fun p => (M p *ᵥ pinBasis a) x, contDiff_pi.mp (hmul _) x,
        fun q V => by dsimp only; rw [htrace]⟩
    choose l hls hlt using hl
    choose r hrs hrt using hr
    let G := fun p x => (M p *ᵥ pinComm (pinBasis a) (pinBasis b)) x -
      pinComm (M p *ᵥ pinBasis a) (M p *ᵥ pinBasis b) x + l x p - r x p
    refine ⟨G, contDiff_pi.mpr fun x => ?_, fun q V => ?_⟩
    · exact (((contDiff_pi.mp (hmul _) x).sub (comm_smooth (hmul _) (hmul _) x)).add
        (hls x)).sub (hrs x)
    · funext x
      simp only [G, htrace, hlt, hrt, pinSource, pinBracket]

end

end SigmaModel.PinPatch

