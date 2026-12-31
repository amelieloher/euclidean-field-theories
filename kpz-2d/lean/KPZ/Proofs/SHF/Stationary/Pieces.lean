module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.Pieces.CondMean

/-!
# Lemma 4.5 of the SHF paper (One or two pieces)

Proof of `KPZ.SHF.Pieces.Stmt` (`paper-shf/sections/04-stationary.tex:98-132`, `l.J`). The parts
are assembled in `KPZ.SHF.PiecesProof.pieces_of_condMean`
(`KPZ/Proofs/SHF/Stationary/Pieces/Assemble.lean`):

* (i), tightness: `KPZ.SHF.PiecesProof.tightness` (`Pieces/Tight.lean`), from the mean bound
  `E[Γ_k] ≤ E[∫ p_{t_Γ} * g dν_{s₀}]` and Markov's inequality;
* (i), the conditional mean: `KPZ.SHF.PiecesProof.condMeanClaim` (`Pieces/CondMean.lean`), from
  the Feynman–Kac representation of the kernels, the independence of the noise after `s₀` from
  `𝓗_{s₀}`, and the finiteness of `E[∫ p_b(-x) ν_{s₀}(dx)]` (`Pieces/MeanFinite.lean`);
* (iii): `KPZ.SHF.PiecesProof.three` (`Pieces/Three.lean`), by truncation of the space variables
  to a compact set (`Pieces/CompactOne.lean`, `Pieces/CompactTwo.lean`), the tail bounds of
  `Pieces/StageOne.lean`, and Billingsley's approximation argument (`Pieces/Truncate.lean`);
* (iv): `KPZ.SHF.PiecesProof.ae_heatMass_lt_top` and `KPZ.SHF.PiecesProof.heatMass_fddTendsto`
  (`Pieces/Four.lean`).
-/

namespace KPZ.SHF

/-- **Lemma 4.5 (One or two pieces)** (`paper-shf/sections/04-stationary.tex:98-132`, `l.J`). -/
public theorem pieces : Pieces.Stmt :=
  PiecesProof.pieces_of_condMean PiecesProof.condMeanClaim

end KPZ.SHF
