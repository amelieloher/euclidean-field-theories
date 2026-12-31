module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.CriticalFlow

/-!
# Existence of the tuned flow

The tuned mass theorem supplies the finite-depth data (paper lines 2328–2335 and
2355). The first clause of the critical flow proposition supplies the limits
(paper lines 2908–2909).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

private theorem flowCoords_singleton {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g mass : ℝ} {t : ℕ → ℝ} {n : ℕ} {S : Set ℝ} {nu r coup : ℕ → ℝ → ℝ}
    (h : IsFlowCoords b Q M θ g t n S nu r coup) (hmass : mass ∈ S) :
    IsFlowCoords b Q M θ g t n {mass} (fun j _ => nu j mass) r
      (fun j _ => coup j mass) := by
  intro j hj l hl
  have hlMass : l = mass := Set.mem_singleton_iff.mp hl
  subst l
  exact h j hj mass hmass

/-- Assemble the tuned masses and their coordinate limits into a tuned flow. -/
public theorem tunedFlowExists_of (h1 : TunedMass.Stmt) (h2 : CriticalFlow.Stmt) :
    TunedFlowExists.Stmt := by
  classical
  unfold TunedMass.Stmt at h1
  unfold CriticalFlow.Stmt TunedSetup.Eventually at h2
  unfold TunedFlowExists.Stmt TunedSetup.Eventually
  obtain ⟨ϱ, hϱ⟩ := h1.exists
  filter_upwards [hϱ, h2] with κ hκ hκFlow
  obtain ⟨δ, hδ⟩ := hκ.exists
  obtain ⟨Λ, hΛ⟩ := hδ.exists
  obtain ⟨ϱ', hϱ'⟩ := hΛ.exists
  filter_upwards [hϱ', hκFlow, eventually_ge_atTop (3 : ℕ)] with b hbMass hbFlow hb₃
  intro hb hodd
  have : NeZero b := ⟨hb.ne'⟩
  filter_upwards [hbMass hodd, hbFlow hb hodd] with θ hθMass hθFlow
  obtain ⟨Λ', hΛ'⟩ := hθMass.exists
  obtain ⟨ς, hς⟩ := hΛ'.exists
  intro Q hQ hratio
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨K, hK⟩ := (hς Q hratio).exists
  obtain ⟨_, _, _, _, hMass⟩ := hK
  filter_upwards [hMass, hθFlow Q hQ hratio] with Cbar hBarMass hBarFlow
  filter_upwards [hBarMass, hBarFlow] with K' hWallMass hWallFlow
  obtain ⟨_, _, _, _, hFlow⟩ := hWallFlow
  filter_upwards [hWallMass, hFlow] with g hgMass hgFlow
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', hb, hQ⟩
  change Nonempty (TunedFlow D g)
  have hFinite (M : ℕ) :
      ∃ (mass : ℝ) (nu coup : ℕ → ℝ),
        (1 ≤ M → IsTunedMass b Q M θ g Cbar K' mass) ∧
        (1 ≤ M → ∃ r : ℕ → ℝ → ℝ,
          IsFlowCoords b Q M θ g (schedAt b M θ) M {mass}
            (fun j _ => nu j) r (fun j _ => coup j)) := by
    by_cases hM : 1 ≤ M
    · let s := Stop.last b θ M hM hb₃ hodd hratio.1
      obtain ⟨hUnique, hInterval⟩ := hgMass M s
      obtain ⟨mass, hmass⟩ := hUnique.exists
      obtain ⟨α, β, hα, hβ, hCoords, _⟩ := hInterval mass hmass
      obtain ⟨nu, r, coup, h⟩ := hCoords.exists_isFlowCoords
      refine ⟨mass, fun j => nu j mass, fun j => coup j mass, fun _ => hmass, fun _ => ⟨r, ?_⟩⟩
      exact flowCoords_singleton h (Set.mem_Ioo.mpr ⟨hα, hβ⟩)
    · exact ⟨0, fun _ => 0, fun _ => 0, fun h => (hM h).elim, fun h => (hM h).elim⟩
  choose lam nu coup hLam hCoords using hFinite
  obtain ⟨hNu, hCoup⟩ := forall_and.mp (hgFlow.1 lam nu coup hLam hCoords)
  choose critNu hCritNu using hNu
  choose critG hCritG using hCoup
  exact ⟨⟨lam, hLam, nu, coup, hCoords, critNu, critG, hCritNu, hCritG⟩⟩

end Phi44.Proofs
