module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionDiagrams
public import SigmaModel.Proofs.Drift.MapRegularity.ScalarLineAssembly

/-!
# Exact correction family formula, L2257–2270 and L2343

The Gaussian expectations and variance have been expanded into finite
families of connected shapes. This identifies the assembled sum with
the correction defined in the fixed statement.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftMapRegularity

noncomputable section

theorem correction_family_eq {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {d m : ℕ} (T : DriftTensors d X)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, T.G I w = A w)
    (a u : ℝ) (I : Fin m → Y) (w : Fin m → Amb d) :
    let Qm := driftAverageMatrix g P Q
    let C := (Matrix.of T.K + Qmᵀ * Qm)⁻¹
    let Pr := C * Qmᵀ
    let site := ObsEnergy.blockSiteEquiv hg.lawful hPQ
    let ω (k : g.block) := g.weight k.val
    let S₁ := actionSingleShape (J := g.block) (d := d) (k := 1) (r := m) (by decide : 0 < 4)
    let S₂ := actionSingleShape (J := g.block) (d := d) (k := 2) (r := m) (by decide : 0 < 6)
    let S₃ := actionJoinedShape (J := g.block) (d := d) (k := 1) (r := m) (by decide : 0 < 4)
    let K₁ := fun s => actionSingleKernel (by decide : 0 < 4) s ω site Q.dist a
      (fun _ => T.F) (1/24) (-(1/2)) (fun _ => Pr) (fun _ => C) w
    let K₂ := fun s => actionSingleKernel (by decide : 0 < 6) s ω site Q.dist a
      (fun _ => T.G) (1/720) (-(1/4)) (fun _ => Pr) (fun _ => C) w
    let K₃ := fun s => actionJoinedKernel (by decide : 0 < 4) s ω site Q.dist a
      (fun _ => T.F) (1/24) (-(1/2)) (fun _ => Pr) (fun _ => C) w
    C.PosSemidef →
      ((driftFiniteCorrections Qm T m).1 I w, (driftFiniteCorrections Qm T m).2 I w) =
        (∑ s, (S₁ s).sumValue I (K₁ s) u,
          (∑ s, (S₂ s).sumValue I (K₂ s) u) - (∑ s, (S₃ s).sumValue I (K₃ s) u)/2) := by
  intro Qm C Pr site ω S₁ S₂ S₃ K₁ K₂ K₃ hC
  have hQ : Qm = fun y x => ∑ j : g.block, if site (y,j) = x then ω j else 0 :=
    funext fun y => funext fun x => driftAverageMatrix_block_sum hg.lawful P Q hPQ y x
  have hPSD : (tangentCovariance d C).PosSemidef := positive_covariance_colors C hC
  have h := corrections_wick_diagrams ω (ObsEnergy.grid_weight_sum hg) site T hF hG (0 : X) I w
  rw [← hQ] at h
  rw [h hPSD]
  rw [action_single_diagrams_eq (k := 1) (by decide : 0 < 4) ω site Q.dist a
    (fun _ => T.F) (1/24) (-(1/2)) (fun _ => Pr) (fun _ => C) 0 I w u]
  rw [action_single_diagrams_eq (k := 2) (by decide : 0 < 6) ω site Q.dist a
    (fun _ => T.G) (1/720) (-(1/4)) (fun _ => Pr) (fun _ => C) 0 I w u]
  rw [action_joined_diagrams_eq (k := 1) (by decide : 0 < 4) ω site Q.dist a
    (fun _ => T.F) (1/24) (-(1/2)) (fun _ => Pr) (fun _ => C) 0 I w u]


theorem correction_family_line_eq {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {d m : ℕ} (T : ℝ → DriftTensors d X) (u : ℝ)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, (T u).F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, (T u).G I w = A w)
    (a : ℝ) (I : Fin m → Y) (w : Fin m → Amb d) :
    let Qm := driftAverageMatrix g P Q
    let C (t : ℝ) := (Matrix.of (T t).K + Qmᵀ * Qm)⁻¹
    let Pr (t : ℝ) := C t * Qmᵀ
    let site := ObsEnergy.blockSiteEquiv hg.lawful hPQ
    let ω (k : g.block) := g.weight k.val
    let S₁ := actionSingleShape (J := g.block) (d := d) (k := 1) (r := m) (by decide : 0 < 4)
    let S₂ := actionSingleShape (J := g.block) (d := d) (k := 2) (r := m) (by decide : 0 < 6)
    let S₃ := actionJoinedShape (J := g.block) (d := d) (k := 1) (r := m) (by decide : 0 < 4)
    let K₁ := fun s => actionSingleKernel (by decide : 0 < 4) s ω site Q.dist a
      (fun t => (T t).F) (1/24) (-(1/2)) Pr C w
    let K₂ := fun s => actionSingleKernel (by decide : 0 < 6) s ω site Q.dist a
      (fun t => (T t).G) (1/720) (-(1/4)) Pr C w
    let K₃ := fun s => actionJoinedKernel (by decide : 0 < 4) s ω site Q.dist a
      (fun t => (T t).F) (1/24) (-(1/2)) Pr C w
    (C u).PosSemidef →
      ((driftFiniteCorrections Qm (T u) m).1 I w, (driftFiniteCorrections Qm (T u) m).2 I w) =
        (∑ s, (S₁ s).sumValue I (K₁ s) u,
          (∑ s, (S₂ s).sumValue I (K₂ s) u) - (∑ s, (S₃ s).sumValue I (K₃ s) u)/2) := by
  intro Qm C Pr site ω S₁ S₂ S₃ K₁ K₂ K₃ hC
  have hQ : Qm = fun y x => ∑ j : g.block, if site (y,j) = x then ω j else 0 :=
    funext fun y => funext fun x => driftAverageMatrix_block_sum hg.lawful P Q hPQ y x
  have hPSD : (tangentCovariance d (C u)).PosSemidef := positive_covariance_colors (C u) hC
  have h := corrections_wick_diagrams ω (ObsEnergy.grid_weight_sum hg) site (T u) hF hG (0 : X) I w
  rw [← hQ] at h
  rw [h hPSD]
  rw [action_single_diagrams_eq (k := 1) (by decide : 0 < 4) ω site Q.dist a
    (fun t => (T t).F) (1/24) (-(1/2)) Pr C 0 I w u]
  rw [action_single_diagrams_eq (k := 2) (by decide : 0 < 6) ω site Q.dist a
    (fun t => (T t).G) (1/720) (-(1/4)) Pr C 0 I w u]
  rw [action_joined_diagrams_eq (k := 1) (by decide : 0 < 4) ω site Q.dist a
    (fun t => (T t).F) (1/24) (-(1/2)) Pr C 0 I w u]

end

end SigmaModel.DriftMapRegularity
