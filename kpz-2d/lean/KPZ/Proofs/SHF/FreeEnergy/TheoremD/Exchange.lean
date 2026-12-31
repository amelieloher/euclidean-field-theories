module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Units
import KPZ.Proofs.SHF.Transfer.Unconditional
import KPZ.Proofs.SHF.Transfer.Basic

/-!
# Theorem D of the SHF paper: the exchange of limits (e.D.exchange) along a sequence

Source: `paper-shf/sections/01-introduction.tex:238-241` ((e.D.exchange)), proof at
`06-fluctuations.tex:187` (last three sentences of the proof of Theorem D(a)).

Along strengths `v_k → 0` along which the kernels in units of `R_*` converge to the reference
limit point `Z₀`, with `γ₀ e^{-c_ρ} = γ_*` (`gammaZero_thetaStar_mul`):
* `γ(v_k) → γ_*` is Proposition 2.4(i) (`KPZ.SHF.transfer_partSequence`);
* the inner limit at fixed `T` is `e(T) = E[G^*_T]/T`: for `T ≥ 2` by Proposition 2.4(i), and for
  `T < 2` both sides vanish (`meanHeight_of_le_two`, `flowGain_of_not_lt`);
* `e(T) → γ_*` is Proposition 2.4(ii) (`KPZ.SHF.transfer_partBounds`).

The paper's uniform rate `|E[G_T]/T - γ(v)| ≤ C T^{-2/5}` (ALstrong Lemma 5.2) is not needed in
this form: Proposition 2.4(ii) already gives the limit of `E[G^*_T]/T`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

open TheoremDProof

/-- **Theorem D, (e.D.exchange) along a sequence** (`t.D`,
`paper-shf/sections/01-introduction.tex:238-241`; proof `06-fluctuations.tex:187`). -/
theorem TheoremD.partExchange.proof : TheoremD.partExchange.Stmt := by
  intro η v hv hv0 N Ω _ P _ Z₀ hZ₀ hconv
  have hγ := gammaZero_thetaStar_mul η P Z₀
  simp only []
  rw [hγ]
  obtain ⟨hT, hvel⟩ := transfer_partSequence η v hv hv0 N Ω P Z₀ hZ₀.1 hconv
  obtain ⟨δ, T₀, C, c, -, -, -, -, -, Cpα, -, hB⟩ := transfer_partBounds.2 η
  have hlim := (hB Ω P Z₀ hZ₀).1
  refine ⟨hvel, fun T => (∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P) / T, fun T => ?_, hlim⟩
  rcases le_or_gt 2 T with h2 | h2
  · exact ((hT T h2).1).div_const T
  · have h0 : ∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P = 0 := by
      simp [Transfer.flowGain_of_not_lt Z₀ (show ¬ (0 : ℝ) + 2 * 1 < T by linarith)]
    simp only [h0]
    simp only [Transfer.meanHeight_of_le_two (N.white _).toIsWhiteNoise h2.le, zero_div]
    exact tendsto_const_nhds

end KPZ.SHF
