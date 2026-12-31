module

public import Phi44.Proofs.S12.Metric.ChainWeights

/-!
# Admissible weights at the common chain size

The one-step result of Proposition 7.13 supplies the hypotheses of
the finite weight recursion, so the weights used in paper line 4017
satisfy the mode update in the transported-form variation estimate.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Iterate admissibility preservation at a common size along the
exact reverse flow. -/
public theorem metric_chain_weights_of_preserved (hAdm : AdmissibilityPreserved.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ θ in 𝓝[>] (0 : ℝ),
    ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N], Even N →
    ∀ (m n : ℕ), n ≤ m → ∀ (ε : ℝ) (H : ChainEnergy b N), ε ≤ ε₀ →
    let K : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
    IsAdmissible K b (m - n) (chainSide b N n) ε (H n) →
    (∀ d < n, IsStepAdmissible K b (m - (d + 1)) (chainSide b N (d + 1)) ε (H (d + 1))) →
    (∀ d < n, ∃ ν t, AdmBase K b (m - d) (chainSide b N d) ε (H d) ν t) →
    (∀ d < n, H d = rgStep b (chainSide b N d) (H (d + 1))) →
    ∃ W : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N d),
      (∀ d ≤ n, ∀ φ, IsWeight (W d φ) ∧ AdmAtField K ε (H d) φ (W d φ)) ∧
      ∀ d < n, ∀ (φ' : TorusField (chainSide b N d)) (φs : TorusField (b * chainSide b N d)),
        IsMode b (H (d + 1)) φ' φs →
        W d φ' = capacityWeight b ϱ δ (hessian (H (d + 1)) φs - hessian (H (d + 1)) 0)
          (W (d + 1) φs) := by
  filter_upwards [hAdm] with ϱ hAdm
  filter_upwards [hAdm] with κ hAdm
  filter_upwards [hAdm] with δ hAdm
  filter_upwards [hAdm] with Λ hAdm
  filter_upwards [hAdm] with ϱ' hAdm
  filter_upwards [hAdm] with b hAdm
  filter_upwards [hAdm] with θ hAdm
  filter_upwards [hAdm] with Λ' hAdm
  filter_upwards [hAdm] with ς hAdm
  filter_upwards [hAdm] with ε₀ hAdm
  intro _ hb N _ hN m n hn ε H hε K hbase hstep hnext hflow
  have he (d : ℕ) : Even (chainSide b N d) := by
    rw [chainSide_eq]
    exact hN.mul_left _
  have h9 : 9 / 10 * ε ≤ ε :=
    mul_le_of_le_one_left hbase.1.1.le (by norm_num)
  refine metric_chain_weights K ε H n hbase.2.2.2 (fun d hd s => ?_)
  have hidx : (m - (d + 1)) + 1 = m - d := by omega
  have hh : ∃ ν t, AdmBase K b ((m - (d + 1)) + 1) (chainSide b N d) ε
      (rgStep b (chainSide b N d) (H (d + 1))) ν t := by
    rw [← hflow d hd, hidx]
    exact hnext d hd
  have h := (hAdm hb (chainSide b N d) (he d) (m - (d + 1)) ε ε
    (H (d + 1)) hε h9 hε (hstep d hd) hh).2.2 s
  refine ⟨h.1, fun φs w hm hw hA => ?_⟩
  have hh' := (h.2 φs w hm hw hA).2
  rw [← hflow d hd] at hh'
  exact hh'

end Phi44.Proofs
