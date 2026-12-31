module

public import KPZ.Statements.SHF.FreeEnergy
public import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Exchange
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Bounds
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.PartA
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.PartD

/-!
# Theorem D of the SHF paper (free energy of the flow)

Source: `paper-shf/sections/01-introduction.tex:232-249` (Theorem D `t.D`), proof
`06-fluctuations.tex:183-192`.

* `KPZ.SHF.theoremD_partExchange : TheoremD.partExchange.Stmt` — (e.D.exchange) along a sequence,
  unconditional (`TheoremD/Exchange.lean`).
* `KPZ.SHF.theoremD_of : TheoremC.Stmt → TheoremD.Stmt` — parts (a)-(d), "`γ₀` well defined and
  negative". The parts `γ₀ < 0`, the independence of `θ`, (b) and (c) are unconditional
  (`TheoremD/Bounds.lean`, from Proposition 2.4); (a) uses Theorem C(c) (`TheoremD/PartA.lean`)
  and (d) uses Theorem C(e) (`TheoremD/PartD.lean`), as in print. With Theorem C, the
  unconditional `theoremD` is one line once `TheoremC.Stmt` is proved.
-/

public section

namespace KPZ.SHF

open TheoremDProof

/-- **Theorem D (free energy of the flow)**, given Theorem C (`t.D`,
`paper-shf/sections/01-introduction.tex:232-249`; proof `06-fluctuations.tex:183-192`). -/
theorem theoremD_of (hC : TheoremC.Stmt) : TheoremD.Stmt := by
  intro η
  obtain ⟨C, T₀, hC0, Cp, hCp, h⟩ := theoremD_bounds η
  refine ⟨C, T₀, hC0, Cp, hCp, fun Ω _ P _ Z₀ hZ₀ => ?_⟩
  obtain ⟨hneg, hθ⟩ := h Ω P Z₀ hZ₀
  refine ⟨hneg, fun θ => ?_⟩
  obtain ⟨hγ, hb, hc⟩ := hθ θ
  exact ⟨hγ, fun b p hb hp => theoremD_partA_of hC η hZ₀ θ b p hb hp, hb, hc,
    fun d p hd hp => theoremD_partD_of hC η hZ₀ θ d p hd hp⟩

end KPZ.SHF
