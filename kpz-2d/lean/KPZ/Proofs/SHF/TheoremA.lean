module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.TheoremA.TransferMain
import KPZ.Proofs.SHF.Stationary.Proposition.Tight

/-!
# Theorem A (A stationary measure) from Proposition 4.1

Source: `paper-shf/sections/01-introduction.tex:90-102` (Theorem A `t.A`) and the reduction to
the reference parameter, `04-stationary.tex:7-12`: "in the unit of length `R` the equation has the
parameters `(ε_k/R, v_k)` on the torus of side `L_k/R`, and `ε_k/R = e^{-2π/v_k}`: it is the
equation in units of `R_*`. By (e.reduce) the flow SHF(θ) is SHF(θ_*) in this unit. The operation
(e.intro.bul) commutes with the change of unit ... So it suffices to prove Theorem A for
`θ = θ_*`."

`KPZ.SHF.theoremA_of (h : Stationary.Stmt) : TheoremA.Stmt`. The tightness is
`StationaryProof.tight` (every length). For the subsequences, a tail of the data (`tailSeq`) is
read in the unit `R_*(θ)` (`rescaleSeq`: a stationary sequence of length `R_*(θ_*) = 1` with
(e.seq)), Proposition 4.1 is applied to it, and its conclusions are read back in the unit `1`
(`conclusions_dilate`: `ν_t = D_R ν'_{t/R²}`, `Z = dilate R Z'`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF

open TheoremAProof

/-- **Theorem A from Proposition 4.1** (`04-stationary.tex:7-12`). -/
theorem theoremA_of (h : Stationary.Stmt) : TheoremA.Stmt := by
  intro η θ S
  have hR := unitLength_pos η θ
  refine ⟨StationaryProof.tight hR.ne' S, fun φ hφ => ?_⟩
  obtain ⟨N, hN⟩ := exists_tail_seq S
  let T := tailSeq S N
  have hdl : ∀ k, T.eps k ≤ T.side k := fun k => (hN (k + N) (Nat.le_add_left N k)).1
  let S' := rescaleSeq T hR hdl
  have hv : ∀ k, S'.v k ≤ 1 := fun k => (hN (k + N) (Nat.le_add_left N k)).2.1
  have hside : ∀ k, 8 ≤ S'.side k := fun k => (hN (k + N) (Nat.le_add_left N k)).2.2
  -- the subsequence of the tail
  have hge : ∀ k, N ≤ φ (k + N) := fun k => (Nat.le_add_left N k).trans (hφ.id_le _)
  let φ' : ℕ → ℕ := fun k => φ (k + N) - N
  have hφ' : StrictMono φ' := fun a b hab =>
    (Nat.sub_lt_sub_iff_right (hge a)).2 (hφ (Nat.add_lt_add_right hab N))
  obtain ⟨ψ', hψ', Ω, _, P, _, ν', Z', Ψ', hC⟩ := (h η S' hv hside).2 φ' hφ'
  refine ⟨fun k => ψ' k + N, fun a b hab => Nat.add_lt_add_right (hψ' hab) N, Ω, inferInstance,
    P, inferInstance, dilateFamily (unitLength η θ) ν', dilate (unitLength η θ) Z',
    dilateEvol hR.ne' Ψ', ?_⟩
  have e : (φ ∘ fun k => ψ' k + N) = fun k => (φ' ∘ ψ') k + N := by
    funext k
    exact (Nat.sub_add_cancel (hge (ψ' k))).symm
  rw [e]
  exact conclusions_of_tail (conclusions_dilate T hdl hC)

end KPZ.SHF
