module

public import SigmaModel.Statements.Del.Refinement
public import SigmaModel.Proofs.Del.SampleJoin.ScaledProfile
public import SigmaModel.Proofs.Del.SampleJoin.ProfileEnergy

/-!
# Energy along the shrinking profile for DelSampleJoin

Resample at the reciprocal of the current lattice scale and use DelSmoothIncrement
on the constant part of the field, P2:L4509–4514. This comparison needs chart
membership and flat nodal readout. The direct compact profile estimate used at
P2:L4511 also requires a cutoff energy bound below `3 * T` on the flat side.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Stiff Del MeasureTheory

/-- Unit-scale readout of a flat configuration and its profile replacement. -/
structure LocalProfileSample {R : ℕ} [NeZero R] (ψ : ℝ → ℝ) (D h : ℝ) (o : Site R R)
    (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : E2) (q q' : Spins R 3) : Prop where
  off : agreesOff (ball o (Nat.ceil ((2 * D + 2) / h))) q q'
  read : ∀ x ∈ ball o (Nat.ceil (100 * ((2 * D + 2) + 10) / h)),
    (q x : Amb 3) = O (EuclideanSpace.single 2 1) ∧
      (q' x : Amb 3) = unitProfile ψ D A O z (nodePoint h o x)

theorem sampled_profile_energy (increment : DelSmoothIncrement.Stmt)
    {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ} {r : Rules 3 L}, r.Valid →
      ∀ D ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ h₀ b₀ : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧
      ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
        (Y : Chain (r.schedule H β R) hs), r.ChainValid Y →
      ∀ i : Fin ((r.schedule H β R).J + 1),
      letI := (r.schedule H β R).levelNeZero hs false i
      b₀ ≤ Y.b i.val →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      100000 * ((2 * D + 2) + 5) / h < (r.schedule H β R).sideAt false i →
      ∀ (o : (r.schedule H β R).LevelSite false i) (A : E2 ≃ₗᵢ[ℝ] E2)
        (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : E2), ‖z‖ ≤ 1 →
      ∀ q q' : Config ((r.schedule H β R).LevelSite false i) 3,
      q ∈ chart r.t.τ → q' ∈ chart r.t.τ → LocalProfileSample ψ D h o A O z q q' →
      spinEnergy r.t ((Y.laws false).U i) q' - spinEnergy r.t ((Y.laws false).U i) q ≤
        4 * Real.pi + C / D ^ 2 + ε := by
  obtain ⟨C, hC, hprof⟩ := profile_energy_upper hψ
  refine ⟨C, hC, fun {L r} hr D hD ε hε => ?_⟩
  let R₀ := 2 * D + 2
  let rad := 200 * (R₀ + 10)
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith
  obtain ⟨B, hB, ω, hω, hωlim, hfields⟩ := unitProfile_bounds hψ hD rad
  obtain ⟨h₀, b₀, hh₀, hb₀, hinc⟩ := increment L r hr R₀ B hR₀ hB ω hω hωlim ε hε
  refine ⟨h₀, b₀, hh₀, hb₀, fun H β R hs Y hY i => ?_⟩
  let := (r.schedule H β R).levelNeZero hs false i
  intro hb h hh hsmall hside o A O z hz q q' hq hq' hread
  let f : JoinContField := fun _ => O (EuclideanSpace.single 2 1)
  let v := unitProfile ψ D A O z
  have hf : JoinContRegular rad f := ⟨contDiffOn_const, by simp [f]⟩
  obtain ⟨hv, hext, hder, hmod⟩ := hfields A O z hz
  have hincr := hinc H β R hs Y hY i hb h hh hsmall hside o f v hf hv hext.symm
    (fun x hx => ⟨by simp [f, zero_le_one.trans hB], hder x hx⟩)
    (fun x hx y hy => by simpa [f] using hmod x hx y hy)
    q q' hq hq' hread.off hread.read
  have he : joinContEnergy v (joinContDisk (2 * R₀ + 6)) ≤ 4 * Real.pi + C / D ^ 2 := by
    change joinContEnergy (fun x => O (insertionProfile ψ D 1 A.toContinuousLinearEquiv (x + z)))
      (joinContDisk (2 * R₀ + 6)) ≤ _
    simpa only [mul_one] using hprof hD zero_lt_one A O z (joinContDisk (2 * R₀ + 6))
  have hfE : joinContEnergy f (joinContDisk (2 * R₀ + 6)) = 0 := by
    simp [joinContEnergy, insertionEnergyDensity, f]
  rw [hfE, sub_zero] at hincr
  linarith [le_abs_self (spinEnergy r.t ((Y.laws false).U i) q' -
    spinEnergy r.t ((Y.laws false).U i) q - joinContEnergy v (joinContDisk (2 * R₀ + 6)))]

end SigmaModel.DelSampleJoin
