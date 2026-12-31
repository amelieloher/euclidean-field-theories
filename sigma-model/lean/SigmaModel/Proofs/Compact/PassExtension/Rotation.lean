module

public import SigmaModel.Proofs.Compact.PassExtension.Guard

/-! Orthogonal invariance of the local extension, P2:L1166, L1769. -/

public section

namespace SigmaModel.CompactPass
open Compact

variable {g : Grid} {n : ℕ}

theorem mean_rotate (φ : ℝ → ℝ) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config g.X n) (Y : g.Y) :
    g.mean φ (rotConfig a q) Y = a (g.mean φ q Y) := by
  simp [Grid.mean, rotConfig, rotSpin, map_sum]

theorem chord_rotate {R : ℕ} (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config (Site R R) n) (e : Bond R) :
    chord (rotConfig a q) e = chord q e := by
  simp [chord, rotConfig, rotSpin, ← map_sub]

theorem residual_rotate (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q S : Config g.X n) (x : g.X) :
    residualChord (rotConfig a q) (rotConfig a S) x = residualChord q S x := by
  simp [residualChord, rotConfig, rotSpin, ← map_sub]

theorem noise_rotate (φ : ℝ → ℝ) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config g.X n) (V : Config g.Y n) (Y : g.Y) :
    g.noiseChord φ (rotConfig a q) (rotConfig a V) Y = g.noiseChord φ q V Y := by
  simp [Grid.noiseChord, mean_rotate, hat, rotConfig, rotSpin, ← map_smul, ← map_sub]

theorem guard_rotate {φ : ℝ → ℝ} {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config g.X n) (V : Config g.Y n) :
    g.passGuard φ cτ cm r j (rotConfig a q) (rotConfig a V) =
      g.passGuard φ cτ cm r j q V := by
  simp [Grid.passGuard, mean_rotate, chord_rotate]

theorem raw_rotate (D : RawData g n) (b θ : ℝ) (j : g.TestLabel)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config g.X n) (V : Config g.Y n)
    (hV : V ∈ chart (4 * D.d.τ)) :
    D.A.pass D.φ D.d b θ (rotConfig a q) (rotConfig a V) (D.S (rotConfig a V)) j =
      D.A.pass D.φ D.d b θ q V (D.S V) j := by
  rw [D.centre.1 V hV a]
  have hi (i : g.InputChord) :
      g.inputChord D.φ (rotConfig a q) (rotConfig a V) i = g.inputChord D.φ q V i := by
    cases i <;> simp [Grid.inputChord, chord_rotate, noise_rotate]
  match j with
  | .inl i => simp [Allocation.pass, hi, chord_rotate, residual_rotate]
  | .inr (.inl (.inl e)) => simp [Allocation.pass, chord_rotate]
  | .inr (.inl (.inr (.inl e))) => simp [Allocation.pass, chord_rotate]
  | .inr (.inl (.inr (.inr x))) => simp [Allocation.pass, residual_rotate]
  | .inr (.inr (.inl Y)) => simp [Allocation.pass, Tests.χ, Tests.Ezero, chord_rotate]
  | .inr (.inr (.inr x)) => simp [Allocation.pass, residual_rotate]

theorem extended_rotate (D : RawData g n) (hd : D.d.Valid)
    (hsize : 100 * (D.M + D.j₀ + D.d.rcut + 1) ≤ g.coarse)
    (cτ : PassProfile (D.d.τ / 4) (D.d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (j : g.TestLabel) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config g.X n) (V : Config g.Y n) :
    D.A.extendedPass D.φ D.d cτ cm (passRadius D.M D.j₀ D.d.rcut) b θ D.S j
      (rotConfig a q) (rotConfig a V) =
    D.A.extendedPass D.φ D.d cτ cm (passRadius D.M D.j₀ D.d.rcut) b θ D.S j q V := by
  unfold Allocation.extendedPass
  rw [guard_rotate]
  by_cases hguard : g.passGuard D.φ cτ cm (passRadius D.M D.j₀ D.d.rcut) j q V = 0
  · simp [extendPass, hguard]
  · obtain ⟨hV, _⟩ := guard_nonzero cτ cm _ j q V hguard
    obtain ⟨f, _, hfix, hchart⟩ := D.retract j hsize
    let V' := V ∘ f
    have hτ : 0 < D.d.τ := hd.2.2.2.2.1
    have hV' : V' ∈ chart (4 * D.d.τ) :=
      hchart V _ (by positivity) (fun e he ht =>
        (hV e (D.patch_guard j he) (D.patch_guard j ht)).trans (by linarith))
    rw [D.raw_agree b θ j (rotConfig a q) (rotConfig a q) (rotConfig a V)
      (rotConfig a V') (fun _ _ => rfl)
      (fun Y hY => by simp [rotConfig, V', hfix Y hY]),
      D.raw_agree b θ j q q V V' (fun _ _ => rfl)
      (fun Y hY => by simp [V', hfix Y hY]),
      raw_rotate D b θ j a q V' hV']

end SigmaModel.CompactPass
