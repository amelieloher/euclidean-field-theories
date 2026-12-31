module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.TwoFutures.Core
import KPZ.Proofs.SHF.TwoFutures.Transfer

/-!
# Corollary 4.2 (Two futures)

Source: `paper-shf/sections/04-stationary.tex:57-63` (statement) and `:194-196` (proof): "Run
Steps 1-4 with the triple `(H^{(k)}_0, 𝒵^{(k)}, 𝒵^{(k),2})`; `𝒵^{(k),2}` is independent of
`(H^{(k)}_0, 𝒵^{(k)})` (built from independent noise), so the three limits `ν_0, Z, Z^2` are
independent; Steps 3 and 4 apply to the two futures at once."

`KPZ.SHF.twoFutures : TwoFutures.Stmt`. As for Theorem A (`KPZ.SHF.theoremA_of`,
`04-stationary.tex:7-12`), a tail of the data (`tailTwo`) is read in the unit `R_*(θ)`
(`rescaleTwo`: two-future data of length `R_*(θ_*) = 1` with (e.seq)); the corollary at `θ_*` is
`TwoFuturesProof.twoFutures_star`, and its conclusions are read back in the unit `1`
(`twoConclusions_dilate`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF

open TheoremAProof TwoFuturesProof

/-- **Corollary 4.2 (Two futures)** (`04-stationary.tex:57-63`). -/
theorem twoFutures : TwoFutures.Stmt := by
  intro η θ S φ hφ
  have hR := unitLength_pos η θ
  obtain ⟨N, hN⟩ := exists_tail_seq S.toStationarySequence
  let T := tailTwo S N
  have hdl : ∀ k, T.eps k ≤ T.side k := fun k => (hN (k + N) (Nat.le_add_left N k)).1
  have hS' : StationaryProof.IsSeq (rescaleTwo T hR hdl).toStationarySequence :=
    ⟨fun k => (hN (k + N) (Nat.le_add_left N k)).2.1,
      fun k => (hN (k + N) (Nat.le_add_left N k)).2.2⟩
  -- the subsequence of the tail
  have hge : ∀ k, N ≤ φ (k + N) := fun k => (Nat.le_add_left N k).trans (hφ.id_le _)
  let φ' : ℕ → ℕ := fun k => φ (k + N) - N
  have hφ' : StrictMono φ' := fun a b hab =>
    (Nat.sub_lt_sub_iff_right (hge a)).2 (hφ (Nat.add_lt_add_right hab N))
  obtain ⟨ψ', hψ', Ω, _, P, _, ν1, ν2, Z1, Z2, Ψ, hC⟩ := twoFutures_star hS' hφ'
  refine ⟨fun k => ψ' k + N, fun a b hab => Nat.add_lt_add_right (hψ' hab) N, Ω, inferInstance,
    P, inferInstance, dilateFamily (unitLength η θ) ν1, dilateFamily (unitLength η θ) ν2,
    dilate (unitLength η θ) Z1, dilate (unitLength η θ) Z2, dilateEvol hR.ne' Ψ, ?_⟩
  have e : (φ ∘ fun k => ψ' k + N) = fun k => (φ' ∘ ψ') k + N := by
    funext k
    exact (Nat.sub_add_cancel (hge (ψ' k))).symm
  rw [e]
  exact conclusions_of_tailTwo (twoConclusions_dilate T hdl hC)

end KPZ.SHF
