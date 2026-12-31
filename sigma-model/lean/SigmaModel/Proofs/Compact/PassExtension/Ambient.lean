module

public import SigmaModel.Proofs.Compact.PassExtension.Calculus
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-! Smoothness of the normalized extension on the nonzero ambient product, P2:L1166. -/

@[expose] public section

namespace SigmaModel.CompactPass
open Compact Filter Set
open scoped Topology

noncomputable section

variable {g : Grid} {n : ℕ}
abbrev Joint (g : Grid) (n : ℕ) := (g.X ⊕ g.Y) → Amb n

def fineSpin (w : Joint g n) (x : g.X) : Amb n := hat (w (.inl x))
def coarseSpin (w : Joint g n) (Y : g.Y) : Amb n := hat (w (.inr Y))

def fineRead (w : Joint g n) : g.X → Amb n := fun x => w (.inl x)
def coarseRead (w : Joint g n) : g.Y → Amb n := fun Y => w (.inr Y)

theorem hat_at {z : Amb n} (hz : z ≠ 0) : ContDiffAt ℝ (↑(⊤ : ENat)) hat z := by
  unfold hat
  exact ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

theorem fineSpin_at {w : Joint g n} (hw : ∀ i, w i ≠ 0) (x : g.X) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun v : Joint g n => fineSpin v x) w :=
  (hat_at (hw (.inl x))).comp w (contDiff_apply ℝ (Amb n) (Sum.inl x : g.X ⊕ g.Y)).contDiffAt

theorem coarseSpin_at {w : Joint g n} (hw : ∀ i, w i ≠ 0) (Y : g.Y) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun v : Joint g n => coarseSpin v Y) w :=
  (hat_at (hw (.inr Y))).comp w (contDiff_apply ℝ (Amb n) (Sum.inr Y : g.X ⊕ g.Y)).contDiffAt

theorem nonzero_nhds {X : Type*} [Fintype X] {w : X → Amb n} (hw : ∀ i, w i ≠ 0) :
    ∀ᶠ z in 𝓝 w, ∀ i, z i ≠ 0 := by
  rw [Filter.eventually_all]
  exact fun i => (continuous_apply i).continuousAt.eventually_ne (hw i)

def ambientGuard {φ : ℝ → ℝ} {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (w : Joint g n) : ℝ := by
  classical
  exact (∏ e : Bond g.coarse, if e.1 ∈ g.guardPatch r j ∧ e.tip ∈ g.guardPatch r j then
      cτ.f ‖coarseSpin w e.1 - coarseSpin w e.tip‖ else 1) *
    ∏ Y ∈ g.guardPatch r j, cm.f (1 - ‖ambientMean φ (fineSpin w) Y‖)

theorem ambientGuard_eq {φ : ℝ → ℝ} {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    ambientGuard (φ := φ) cτ cm r j w =
    g.passGuard φ cτ cm r j (fun x => unitSpin (w (.inl x)) (hw _))
      (fun Y => unitSpin (w (.inr Y)) (hw _)) := rfl

theorem ambientGuard_smooth {φ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (ambientGuard (φ := φ) cτ cm r j) w := by
  classical
  apply ContDiffAt.mul
  · apply contDiffAt_prod
    intro e _
    split_ifs
    · exact (guard_chord_smooth hτ cτ n).contDiffAt.comp w
        ((coarseSpin_at hw e.1).sub (coarseSpin_at hw e.tip))
    · exact contDiffAt_const
  · apply contDiffAt_prod
    intro Y _
    exact (guard_mean_smooth cm n).contDiffAt.comp w
      (ambientMean_smooth φ fineSpin w (fineSpin_at hw) Y)

def RawData.centreSpin (D : RawData g n) (w : Joint g n) (x : g.X) : Amb n :=
  normalizedExtension (fun V => (D.S V x : Amb n)) (coarseRead w)

theorem RawData.centreSpin_at (D : RawData g n) {w : Joint g n}
    (h : coarseRead w ∈ ambientChart (chart (4 * D.d.τ))) (x : g.X) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun v : Joint g n => D.centreSpin v x) w := by
  have ho := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart (n := n) (R := g.coarse) (4 * D.d.τ))
  apply (D.centre.2.2 x |>.contDiffAt (ho.mem_nhds h)).comp w
  exact (contDiff_pi.mpr fun Y => contDiff_apply ℝ (Amb n) (Sum.inr Y : g.X ⊕ g.Y)).contDiffAt

def RawData.ambientRaw (D : RawData g n) (b θ : ℝ) (j : g.TestLabel)
    (w : Joint g n) : ℝ :=
  Real.exp (-b * D.cost θ j (fineSpin w) (coarseSpin w) (D.centreSpin w)) *
    D.cutoff j (fineSpin w) (coarseSpin w) (D.centreSpin w)

theorem RawData.ambientRaw_eq (D : RawData g n) (b θ : ℝ) (j : g.TestLabel)
    (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    D.ambientRaw b θ j w =
      D.A.pass D.φ D.d b θ (fun x => unitSpin (w (.inl x)) (hw _))
        (fun Y => unitSpin (w (.inr Y)) (hw _))
        (D.S (fun Y => unitSpin (w (.inr Y)) (hw _))) j := by
  rw [D.pass_eq]
  have hs : D.centreSpin w = fun x =>
      (D.S (fun Y => unitSpin (w (.inr Y)) (hw _)) x : Amb n) := by
    funext x
    simp [RawData.centreSpin, normalizedExtension, coarseRead, fun Y => hw (.inr Y)]
  rw [RawData.ambientRaw, hs]
  rfl

theorem RawData.ambientRaw_smooth (D : RawData g n) (hd : D.d.Valid)
    (b θ : ℝ) (j : g.TestLabel) (w : Joint g n) (hw : ∀ i, w i ≠ 0)
    (hV : coarseRead w ∈ ambientChart (chart (4 * D.d.τ)))
    (hm : ∀ Y, ambientMean D.φ (fineSpin w) Y ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (D.ambientRaw b θ j) w := by
  apply ContDiffAt.mul
  · apply ContDiffAt.exp
    exact contDiffAt_const.mul (D.cost_smooth hd θ j fineSpin coarseSpin D.centreSpin w
      (fineSpin_at hw) (coarseSpin_at hw) (D.centreSpin_at hV) hm)
  · exact D.cutoff_smooth hd j fineSpin coarseSpin D.centreSpin w
      (fineSpin_at hw) (coarseSpin_at hw) (D.centreSpin_at hV)

end
end SigmaModel.CompactPass

