module

public import SigmaModel.Statements.Step.Restore
public import SigmaModel.Proofs.Step.FoldSums.Energy
public import SigmaModel.Proofs.Step.FoldSums.EnergyData
public import SigmaModel.Proofs.Step.FoldSums.Polynomial
public import SigmaModel.Proofs.Step.FoldSums.PolyCoefficients
public import SigmaModel.Proofs.Step.FoldSums.Counter

/-!
# RestoreFoldSums (L1885–L1893, L2114–L2137)

The aligned and affine tests, and the full unmasked energy and polynomial values, are absolutely
summable at an anchor. Restrict these series to the fibers of the projection.
-/

public section

namespace SigmaModel

open Classical

private theorem energy_slopes {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepData) (D : BulkPart 𝕜 n) {e v : Amb n} (h : IsFrame e v) (C : ℝ)
    (hE : ∀ (μ : Fin 2) (Y : Lattice)
      (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))),
      let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
      ∑ p ∈ S, ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖ ≤ C) :
    let R := X.restoration D h
    ∀ Y μ, Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖ := by
  intro R Y μ
  let R₀ := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
  have hS : Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R₀.testSlope μ Y (R₀.energyRaw Y p.1 p.2)‖ :=
    summable_of_sum_le (c := C) (fun _ => norm_nonneg _) (hE μ Y)
  have hR : R = {R₀ with raw := R.raw} := rfl
  rw [hR]
  simpa only [Restoration.energySlope_updateRaw] using hS

private theorem folded_sums {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    (R : Restoration 𝕜 n) (T : Periods G)
    (ht : R.RawTestsSummable)
    (hsl : ∀ (Y : Lattice) (μ : Fin 2),
      Summable fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
        ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖)
    (B : ℝ) (hB : 0 ≤ B)
    (hr : ∀ e : EdgeOf Lattice, Summable fun f : EdgeOf Lattice =>
      ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖)
    (hb : ∀ e : EdgeOf Lattice, (∑' f : EdgeOf Lattice,
      ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ B)
    {σ : ℕ → ℕ → ℝ} {N : ℝ} (hc : CoefBound R.poly σ N)
    (Y : G) (P : Finset G) (V : Config G n) :
    (∀ E : Finset (EdgeOf G), Summable fun p :
      {p : Finset Lattice × Finset (EdgeOf Lattice) //
        p.1.image T.proj = P ∧ p.2.image T.projEdge = E} =>
      ‖R.counter (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x))‖) ∧
    Summable fun Q : {Q : Finset Lattice // Q.image T.proj = P} =>
      ‖R.restChange (T.lift Y) Q.1 (fun x => V (T.proj x))‖ := by
  let y := T.lift Y
  let q : Config Lattice n := fun x => V (T.proj x)
  have hs := FoldSums.slopeRest_summable R y ht (hsl y)
  have he := FoldSums.energyRaw_summable R y q B hB hr hb
  have hp := FoldSums.polyRaw_summable R hc R.strength y q
  have hcounter := FoldSums.counter_summable R y q ht hs he hp
  have hchange := FoldSums.energyChange_summable R y q B hB hr hb
  have hrest := FoldSums.restChange_summable R y q ht hs hchange
  exact ⟨fun _ => hcounter.subtype _, hrest.subtype _⟩

theorem RestoreFoldSums.proof_of (hEnergy : EnergyTerms.Stmt) : RestoreFoldSums.Stmt := by
  intro n Cl hn hCl
  obtain ⟨C, _, hU⟩ := hEnergy n Cl 0 hn hCl le_rfl
  obtain ⟨m, L₀, P₀, hU⟩ := hU
  refine ⟨m, L₀, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, hU⟩ := hU L hL σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hU⟩ := hU W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hU⟩ := hU Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, hU⟩ := hU P hP
  refine ⟨H₀, fun H hH k hk X₀ hX => ?_⟩
  have hE := hU H hH k hk X₀ hX
  have hrow := FoldSums.edge_rows hCl hX
  obtain ⟨τ, N, hpoly⟩ := FoldSums.output_coefBound hCl hX
  intro 𝕜 _ G G' _ _ D X r δ κ w _ e v h R ht _ Y P V
  have htests := energy_slopes X₀ D h C (fun μ Y S => by
    simpa only [zero_mul, Real.exp_zero, one_mul] using ((hE 𝕜 e v h).2.2 μ Y).2 S)
  exact folded_sums R X.T' ht htests Cl.B hCl.B_pos.le
    (fun e => (hrow e).1) (fun e => (hrow e).2) hpoly Y P V

end SigmaModel
