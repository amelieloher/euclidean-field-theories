module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The bounds of Theorem 8.15 for the couplings of the tuned tori of a `TunedFlow`

From `TunedMass.Stmt` we read, for every setup of `TunedSetup.Eventually`, constants `c, C` and, for small `g`, the bounds
`c/(g⁻¹ + m) ≤ g_m ≤ C/(g⁻¹ + m)` and `∑_{j=m}^M g_j² ≤ C g_m` for the couplings `T.coup M j` of the tuned torus of depth `M`
(paper lines 2328–2340).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

namespace MobilityAux

/-- The bounds of Theorem 8.15 on the couplings of the tuned tori, at the setup `D`. -/
@[expose] public def TunedCouplingBounds (D : Phi44.TunedSetup) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : Phi44.TunedFlow D g, ∀ M : ℕ, 1 ≤ M → ∀ m ≤ M,
    c / (g⁻¹ + m) ≤ T.coup M m ∧ T.coup M m ≤ C / (g⁻¹ + m) ∧
      ∑ j ∈ Finset.Icc m M, T.coup M j ^ 2 ≤ C * T.coup M m

public theorem tunedMass_extract (h4 : Phi44.TunedMass.Stmt) :
    Phi44.TunedSetup.Eventually fun D => TunedCouplingBounds D ∧ 3 ≤ D.b := by
  refine tunedEventually_and ?_ tunedEventually_three_le_b
  unfold Phi44.TunedMass.Stmt at h4
  unfold Phi44.TunedSetup.Eventually
  obtain ⟨ϱ, hϱ⟩ := h4.exists
  filter_upwards [hϱ] with κ hκ
  obtain ⟨δ, hδ⟩ := hκ.exists
  obtain ⟨Λ, hΛ⟩ := hδ.exists
  obtain ⟨ϱ', hϱ'⟩ := hΛ.exists
  filter_upwards [hϱ', Filter.eventually_ge_atTop 3] with b hb hb3
  intro hb0 hodd
  have : NeZero b := ⟨hb0.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  obtain ⟨Λ', hΛ'⟩ := hθ.exists
  obtain ⟨ς, hς⟩ := hΛ'.exists
  intro Q hQ hr
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨K, hK⟩ := (hς Q hr).exists
  obtain ⟨c, hc, C, hC, hCb⟩ := hK
  filter_upwards [hCb] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [hK'] with g hg
  intro T M hM m hmM
  let s : Phi44.Stop b θ M := Phi44.Stop.last b θ M hM hb3 hodd hr.1
  obtain ⟨α, β, hαm, hmβ, hU, hbd⟩ := (hg M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, r, gm, hflow⟩ := hU.exists_isFlowCoords
  have hb' := hbd ν r gm hflow
  obtain ⟨r', hr'⟩ := T.isFlowCoords M hM
  have hmem : T.lam M ∈ Set.Ioo α β := ⟨hαm, hmβ⟩
  have hid : ∀ m ≤ M, gm m (T.lam M) = T.coup M m := by
    intro m hm
    have := (hU m hm (T.lam M) hmem).unique
      (y₁ := (ν m (T.lam M), r m (T.lam M), gm m (T.lam M)))
      (y₂ := (T.nu M m, r' m (T.lam M), T.coup M m)) (hflow m hm _ hmem) (hr' m hm _ rfl)
    exact congrArg (fun x => x.2.2) this
  obtain ⟨-, -, -, hlo, hup, hsum, -⟩ := hb'.2.2.2.2 m hmM
  rw [hid m hmM] at hlo hup hsum
  refine ⟨hlo, hup, ?_⟩
  refine le_trans (le_of_eq ?_) hsum
  exact Finset.sum_congr rfl fun j hj => by rw [hid j (Finset.mem_Icc.mp hj).2]

end MobilityAux

end Phi44.Proofs
