module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S7.Flow.Proof

/-!
# The flow: the equation in the length

Paper `paper/phi44eps.tex`, `p.flow`, line 1694, for the laws `E_R`. By Lemma 5.8(ii) (line 1028) a length slightly larger than `R` still has a finite susceptibility (`exists_larger_length`). So `R` is an interior
point of the lengths `(0,R₁]` of Proposition 7.1 with `Q = 0` and `s = 0`, and the derivative there is two-sided.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FlowLength

private theorem chiTop_ofReal (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) {R : ℝ} (hR : 0 < R) : chiTop ε g lam (ENNReal.ofReal R) = cutSusceptibility ε g lam R := by
  simp only [chiTop, cutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le]

/-- The lengths with a finite susceptibility are a neighbourhood of each of them (line 1056). -/
private theorem eventually_finite {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (h : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∀ᶠ r in 𝓝 R, cutSusceptibility ε g lam r < ⊤ := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h.1, h.2.1.trans (by norm_num)⟩
  have hpos : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have hp : ParamsConverge (𝓝 R) (fun _ => ε) (fun _ => g) (fun _ => lam) ENNReal.ofReal ε g lam (ENNReal.ofReal R) := by
    refine ⟨hpos.mono fun r hr => ⟨hε, h.2.2, ENNReal.ofReal_pos.2 hr⟩, ⟨hε, h.2.2, ENNReal.ofReal_pos.2 hR⟩, tendsto_const_nhds, tendsto_const_nhds,
      ENNReal.continuous_ofReal.tendsto R, fun _ => tendsto_const_nhds, fun hg => ?_⟩
    simp only [hg, ite_true]
    exact tendsto_const_nhds
  have hχ' : chiTop ε g lam (ENNReal.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  have hlim : Tendsto (fun r => chiTop ε g lam (ENNReal.ofReal r)) (𝓝 R) (𝓝 (chiTop ε g lam (ENNReal.ofReal R))) :=
    ((freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hχ').1 ℝ (𝓝 R) _ _ _ _ hp).2.2.1.2.1
  filter_upwards [hlim.eventually (gt_mem_nhds hχ'), hpos] with r h1 h2
  exact (chiTop_ofReal ε g lam h2).symm.trans_lt h1

private theorem exists_larger_length {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (h : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ R₁ > R, cutSusceptibility ε g lam R₁ < ⊤ := by
  obtain ⟨R₁, h1, h2⟩ := (((eventually_finite h hR hχ).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi R ∈ 𝓝[>] R)).exists
  exact ⟨R₁, h2, h1⟩

end FlowLength

/-- **Proposition 7.1** (line 1694), the equation in the length at every length with a finite susceptibility. -/
theorem flowEquationLength : Phi44Eps.FlowEquation.partLength.Stmt := by
  intro ε g lam R h hR hχ n hn x
  obtain ⟨R₁, hR₁, hχ₁⟩ := FlowLength.exists_larger_length h hR hχ
  have hw : IsFlowWindow ε g lam (fun _ => 0) R₁ 0 :=
    ⟨h, ⟨fun _ => le_rfl, fun _ => rfl, summable_zero⟩, hR.trans hR₁, hχ₁, le_rfl, by simp⟩
  have h1 := ((flowEquationInsertion ε g lam _ R₁ 0 hw R ⟨hR, hR₁.le⟩ 0 ⟨le_rfl, le_rfl⟩).2 n hn x).2.2
  simp only [insertedLaw_zero] at h1
  exact h1.hasDerivAt (Ioc_mem_nhds hR hR₁)

end Phi44Eps.Proofs
