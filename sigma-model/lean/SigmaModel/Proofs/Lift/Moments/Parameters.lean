module

public import SigmaModel.Proofs.Lift.Twisted.HistoryMoment

/-! Joint smoothness of the fixed-coefficient iterates in LiftMoments, L4115–L4117. -/

public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel.LiftMomentProof

open Bg Tools LiftTwisted
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

private abbrev Domain (G H : Type) (n : ℕ) :=
  (LiftLabel H n → ℝ) × ((G → Amb n) × (H → Amb n))

private def ParamSmooth (F : (LiftLabel H n → ℝ) → Config G n → Config H n → ℝ) : Prop :=
  ∃ f : Domain G H n → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
    ∀ a q V, f (a, ambientConfig q, ambientConfig V) = F a q V

private theorem param_along {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {F : (LiftLabel H n → ℝ) → Config G n → Config H n → ℝ} (hF : ParamSmooth F) :
    ParamSmooth (fun a => liftAlong U a (F a)) := by
  obtain ⟨M, hM, eM⟩ := hU
  obtain ⟨f, hf, ef⟩ := hF
  let l (α : LiftLabel G n) (z : Domain G H n) :=
    rotDeriv α.1 (planeGenerator α.2) (fun p => f (z.1, p, z.2.2)) z.2.1
  let r (α : LiftLabel H n) (z : Domain G H n) :=
    rotDeriv α.1 (planeGenerator α.2) (fun v => f (z.1, z.2.1, v)) z.2.2
  have hl (α) : ContDiff ℝ (⊤ : ENat) (l α) := by
    have h : ContDiff ℝ (⊤ : ENat)
        (fun z : Domain G H n × (G → Amb n) => f (z.1.1, z.2, z.1.2.2)) :=
      hf.comp ((contDiff_fst.fst).prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
    exact (h.fderiv contDiff_snd.fst (by simp)).clm_apply
      ((siteGenerator α.1 (planeGenerator α.2)).contDiff.comp contDiff_snd.fst)
  have hr (α) : ContDiff ℝ (⊤ : ENat) (r α) := by
    have h : ContDiff ℝ (⊤ : ENat)
        (fun z : Domain G H n × (H → Amb n) => f (z.1.1, z.1.2.1, z.2)) :=
      hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
    exact (h.fderiv contDiff_snd.snd (by simp)).clm_apply
      ((siteGenerator α.1 (planeGenerator α.2)).contDiff.comp contDiff_snd.snd)
  have heL (a q V) (α : LiftLabel G n) :
      l α (a, ambientConfig q, ambientConfig V) =
        liftBasisDeriv α (fun p => F a p V) q := by
    have he : (fun p => F a p V) = fun p => f (a, ambientConfig p, ambientConfig V) :=
      funext fun p => (ef a p V).symm
    rw [he, liftBasisDeriv_eq_rotDeriv α (F := fun p => f (a, p, ambientConfig V))
      ((hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
        (by simp))]
  have heR (a q V) (α : LiftLabel H n) :
      r α (a, ambientConfig q, ambientConfig V) =
        liftBasisDeriv α (F a q) V := by
    have he : F a q = fun v => f (a, ambientConfig q, ambientConfig v) :=
      funext fun v => (ef a q v).symm
    rw [he, liftBasisDeriv_eq_rotDeriv α (F := fun v => f (a, ambientConfig q, v))
      ((hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp))]
  let K (z : Domain G H n) := (∑ α, (M z.2 *ᵥ z.1) α * l α z) +
    ∑ α, z.1 α * r α z
  have hvec (α : LiftLabel G n) : ContDiff ℝ (⊤ : ENat)
      (fun z : Domain G H n => (M z.2 *ᵥ z.1) α) := by
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum fun γ _ =>
      (((contDiff_pi.mp (contDiff_pi.mp hM α) γ).comp contDiff_snd).mul
        ((contDiff_pi.mp contDiff_fst) γ))
  refine ⟨K, (ContDiff.sum fun α _ => (hvec α).mul (hl α)).add
    (ContDiff.sum fun α _ => ((contDiff_pi.mp contDiff_fst) α).mul (hr α)), ?_⟩
  intro a q V
  simp only [K, eM, heL, heR, liftAlong]

private theorem param_score {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : Smooth D) :
    ParamSmooth (liftJointDiv D U) := by
  have hs (γ : LiftLabel H n) := jointDiv_smooth hU (Pi.single γ 1) hD
  choose f hf ef using hs
  refine ⟨fun z => ∑ γ, z.1 γ * f γ z.2, ContDiff.sum fun γ _ =>
    ((contDiff_pi.mp contDiff_fst) γ).mul ((hf γ).comp contDiff_snd), ?_⟩
  intro a q V
  simp only [ef, jointDiv_eq_sum hU D a q V]

/-- Iterated fixed-array derivatives of the score are jointly continuous in array and spins. -/
theorem score_iterate_continuous {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : Smooth D) (h : ℕ) :
    Continuous (fun z : (LiftLabel H n → ℝ) × (Config G n × Config H n) =>
      (liftAlong U z.1)^[h] (liftJointDiv D U z.1) z.2.1 z.2.2) := by
  have hs (k : ℕ) : ParamSmooth (fun a => (liftAlong U a)^[k] (liftJointDiv D U a)) := by
    induction k with
    | zero => simpa only [Function.iterate_zero_apply] using param_score hU hD
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using param_along hU ih
  obtain ⟨f, hf, ef⟩ := hs h
  have he : (fun z : (LiftLabel H n → ℝ) × (Config G n × Config H n) =>
      (liftAlong U z.1)^[h] (liftJointDiv D U z.1) z.2.1 z.2.2) =
      fun z => f (z.1, ambientConfig z.2.1, ambientConfig z.2.2) :=
    funext fun z => (ef _ _ _).symm
  rw [he]
  exact hf.continuous.comp (continuous_fst.prodMk
    ((LocDerivative.ambientConfig_continuous.comp continuous_snd.fst).prodMk
      (LocDerivative.ambientConfig_continuous.comp continuous_snd.snd)))

end
end SigmaModel.LiftMomentProof


