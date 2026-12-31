module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S1011.TwoTori
import Phi44.Proofs.S12.Metric.TunedCoordinates

/-!
# Native windows at the two terminal stops

The window, the base admissibility assertion, and the reciprocal
coupling bounds come from Theorem 8.15 at the tuned mass
(paper lines 2328–2346 and 3688).
-/

public section

namespace Phi44.Proofs.Cum

theorem tuned_native_window {D : TunedSetup} {g K W c C : ℝ} {a : AdmConstants}
    (T : TunedFlow D g) {M : ℕ} (hM : 1 ≤ M)
    (s : Stop D.b D.θ M) (hs : s.n = M) (hθ : s.θ' = D.θ)
    (h : ∀ mass, IsStopMass D.b D.Q M D.θ g s.n s.θ' D.Cbar D.K' mass →
      ∃ α β : ℝ, α < mass ∧ mass < β ∧
        UniqueFlowCoords D.b D.Q M D.θ g s.sched s.n (Set.Ioo α β) ∧
        ∀ ν r gm : ℕ → ℝ → ℝ,
          IsFlowCoords D.b D.Q M D.θ g s.sched s.n (Set.Ioo α β) ν r gm →
          (∀ j ≤ s.n, ∀ l ∈ Set.Ioo α β,
            InWindow D.b j (D.levSide M j) a (s.sched j) K W g 0
              (flowEnergy D.b D.Q M l g j) (ν j l) (r j l) (gm j l)) ∧
          ∀ j ≤ s.n,
            AdmBase a D.b j (D.levSide M j) (K * Real.sqrt (gm j mass))
              (flowEnergy D.b D.Q M mass g j) (ν j mass) (s.sched j) ∧
            c / (g⁻¹ + j) ≤ gm j mass ∧ gm j mass ≤ C / (g⁻¹ + j)) :
    ∀ j ≤ M, ∃ r : ℝ,
      InWindow D.b j (D.levSide M j) a (schedAt D.b M D.θ j) K W g 0
        (flowEnergy D.b D.Q M (T.lam M) g j) (T.nu M j) r (T.coup M j) ∧
      AdmBase a D.b j (D.levSide M j) (K * Real.sqrt (T.coup M j))
        (flowEnergy D.b D.Q M (T.lam M) g j) (T.nu M j) (schedAt D.b M D.θ j) ∧
      c / (g⁻¹ + j) ≤ T.coup M j ∧ T.coup M j ≤ C / (g⁻¹ + j) := by
  have ht : s.sched = schedAt D.b M D.θ := by
    funext j
    rw [Stop.sched_eq, hs, hθ]
  have hm : IsStopMass D.b D.Q M D.θ g s.n s.θ' D.Cbar D.K' (T.lam M) := by
    rw [hs, hθ]
    exact T.isTunedMass M hM
  obtain ⟨α, β, hα, hβ, hu, hw⟩ := h _ hm
  obtain ⟨ν, r, gm, hf⟩ := hu.exists_isFlowCoords
  have he := metric_tuned_coordinates D T M hM s hs hθ hα hβ hu ν r gm hf
  obtain ⟨hwin, hbound⟩ := hw ν r gm hf
  intro j hj
  have hj' : j ≤ s.n := by simpa only [hs] using hj
  obtain ⟨hν, hg⟩ := he j hj
  have hwj := hwin j hj' _ ⟨hα, hβ⟩
  have hbj := hbound j hj'
  rw [hν, hg, ht] at hwj
  rw [hν, hg, ht] at hbj
  exact ⟨_, hwj, hbj⟩

end Phi44.Proofs.Cum
