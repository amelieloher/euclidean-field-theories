module

public import SigmaModel.Proofs.Loc.FreeMoment.Stein
public import SigmaModel.Defs.Lift.Rotations

/-! A site rotation derivative on the spheres can be computed using an ambient extension
(L3849–L3862, L4100). The smoothness lemmas retain the other level as a joint parameter,
as needed for repeated differentiation of lift coefficients and of scalar tests. -/

public section

namespace SigmaModel.Tools

open Bg

open Classical in
/-- A one-letter rotation derivative agrees with the ambient differential of a smooth trace. -/
theorem locWordDeriv_singleton_eq_rotDeriv {G : Type*} [Fintype G] {n : ℕ}
    (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    {F : (G → Amb n) → ℝ} (hF : Differentiable ℝ F) (q : Config G n) :
    locWordDeriv [(x, R)] (fun p => F (ambientConfig p)) q =
      rotDeriv x R F (ambientConfig q) := by
  apply LocFreeMoment.locWordDeriv_eq_of_hasDeriv x R hR
  have h := (hF (ambientConfig (LocFreeMoment.rotateSite x R hR 0 q))).hasFDerivAt.comp_hasDerivAt
    0 (LocFreeMoment.hasDerivAt_ambientRotate x R hR q)
  rw [LocFreeMoment.rotateSite_zero] at h
  have he : siteGenerator x R (ambientConfig q) =
      Function.update (fun _ => 0) x (R (q x)) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp [siteGenerator, ambientConfig]
    · simp [siteGenerator, ambientConfig, hy]
  unfold rotDeriv
  rw [he]
  exact h

open Classical in
/-- A basis rotation derivative of an ambient trace equals its ambient rotation derivative. -/
theorem liftBasisDeriv_eq_rotDeriv {G : Type*} [Fintype G] {n : ℕ}
    (α : LiftLabel G n) {F : (G → Amb n) → ℝ} (hF : Differentiable ℝ F)
    (q : Config G n) :
    liftBasisDeriv α (fun p => F (ambientConfig p)) q =
      rotDeriv α.1 (planeGenerator α.2) F (ambientConfig q) :=
  locWordDeriv_singleton_eq_rotDeriv α.1 _ (LocFreeMoment.spinGenerator_skew _ _) hF q

/-- An input rotation derivative of a smooth two-level scalar has a smooth ambient extension. -/
theorem rotationDeriv_smooth_left {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (x : X) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    {F : Config X n → Config Y n → ℝ}
    (hF : ∃ f : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (ambientConfig q, ambientConfig V) = F q V) :
    ∃ G : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ q V, G (ambientConfig q, ambientConfig V) =
        locWordDeriv [(x, R)] (fun q' => F q' V) q := by
  classical
  obtain ⟨f, hf, he⟩ := hF
  let G (p : (X → Amb n) × (Y → Amb n)) :=
    rotDeriv x R (fun q' => f (q', p.2)) p.1
  have hpar : ContDiff ℝ (⊤ : ENat)
      (Function.uncurry (fun (p : (X → Amb n) × (Y → Amb n)) (u : X → Amb n) =>
        f (u, p.2))) := hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  refine ⟨G, ?_, ?_⟩
  · exact (hpar.fderiv contDiff_fst (by simp)).clm_apply
      ((siteGenerator x R).contDiff.comp contDiff_fst)
  · intro q V
    have eqF : (fun q' => F q' V) = fun q' => f (ambientConfig q', ambientConfig V) :=
      funext fun q' => (he q' V).symm
    rw [eqF]
    exact (locWordDeriv_singleton_eq_rotDeriv x R hR
      (F := fun p => f (p, ambientConfig V))
      ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) q).symm

/-- Basis differentiation in the first spin argument preserves smooth ambient extendibility. -/
theorem basisDeriv_smooth_left {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (α : LiftLabel X n) {F : Config X n → Config Y n → ℝ}
    (hF : ∃ f : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (ambientConfig q, ambientConfig V) = F q V) :
    ∃ G : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ q V, G (ambientConfig q, ambientConfig V) =
        liftBasisDeriv α (fun q' => F q' V) q :=
  rotationDeriv_smooth_left α.1 _ (LocFreeMoment.spinGenerator_skew _ _) hF

/-- An output rotation derivative of a smooth two-level scalar has a smooth ambient extension. -/
theorem rotationDeriv_smooth_right {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (y : Y) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    {F : Config X n → Config Y n → ℝ}
    (hF : ∃ f : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (ambientConfig q, ambientConfig V) = F q V) :
    ∃ G : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ q V, G (ambientConfig q, ambientConfig V) =
        locWordDeriv [(y, R)] (F q) V := by
  obtain ⟨f, hf, he⟩ := hF
  obtain ⟨G, hG, hGe⟩ := rotationDeriv_smooth_left y R hR (F := fun V q => F q V)
    ⟨f ∘ Prod.swap, hf.comp (contDiff_snd.prodMk contDiff_fst), fun V q => he q V⟩
  exact ⟨G ∘ Prod.swap, hG.comp (contDiff_snd.prodMk contDiff_fst), fun q V => hGe V q⟩

/-- Basis differentiation in the second spin argument preserves smooth ambient extendibility. -/
theorem basisDeriv_smooth_right {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (α : LiftLabel Y n) {F : Config X n → Config Y n → ℝ}
    (hF : ∃ f : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (ambientConfig q, ambientConfig V) = F q V) :
    ∃ G : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ q V, G (ambientConfig q, ambientConfig V) =
        liftBasisDeriv α (F q) V :=
  rotationDeriv_smooth_right α.1 _ (LocFreeMoment.spinGenerator_skew _ _) hF

end SigmaModel.Tools
