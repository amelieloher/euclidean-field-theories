module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Defs.S1011.TwoTori

/-! The tuned window of Theorem 8.15 at the two stops used in Lemma 11.6. -/

namespace Phi44.Proofs

/-- Identify the coordinates on the tuned torus with the Section 8.8 window coordinates
at the same stop (paper lines 2328–2346 and 3660). -/
public theorem qdiff_tuned_window {D : TunedSetup} {g K W c C : ℝ} {a : AdmConstants}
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
          ∀ j ≤ s.n, c / (g⁻¹ + j) ≤ gm j mass ∧ gm j mass ≤ C / (g⁻¹ + j)) :
    ∀ j ≤ M, ∃ r : ℝ,
      InWindow D.b j (D.levSide M j) a (schedAt D.b M D.θ j) K W g 0
        (flowEnergy D.b D.Q M (T.lam M) g j) (T.nu M j) r (T.coup M j) ∧
      c / (g⁻¹ + j) ≤ T.coup M j ∧ T.coup M j ≤ C / (g⁻¹ + j) := by
  classical
  have ht : s.sched = schedAt D.b M D.θ := by
    funext j
    rw [Stop.sched_eq, hs, hθ]
  have hm : IsStopMass D.b D.Q M D.θ g s.n s.θ' D.Cbar D.K' (T.lam M) := by
    rw [hs, hθ]
    exact T.isTunedMass M hM
  obtain ⟨α, β, hα, hβ, hu, hw⟩ := h _ hm
  obtain ⟨ν, r, gm, hf⟩ := hu.exists_isFlowCoords
  obtain ⟨hw, hb⟩ := hw ν r gm hf
  obtain ⟨r₀, hf₀⟩ := T.isFlowCoords M hM
  intro j hj
  have hj' : j ≤ s.n := by simpa only [hs] using hj
  have hl : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
  have h₀ : IsCoords D.b j (D.levSide M j) D.θ (s.sched j)
      (flowEnergy D.b D.Q M (T.lam M) g j) (T.nu M j) (r₀ j (T.lam M)) (T.coup M j) := by
    rw [ht]
    exact hf₀ j hj _ (Set.mem_singleton _)
  have he : (ν j (T.lam M), r j (T.lam M), gm j (T.lam M)) =
      (T.nu M j, r₀ j (T.lam M), T.coup M j) := (hu j hj' _ hl).unique (hf j hj' _ hl) h₀
  have hν : ν j (T.lam M) = T.nu M j := congrArg Prod.fst he
  have hg : gm j (T.lam M) = T.coup M j := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  refine ⟨r j (T.lam M), ?_, ?_⟩
  · rw [← hν, ← hg, ← ht]
    exact hw j hj' _ hl
  · rw [← hg]
    exact hb j hj'

/-- The levels (i) and (i-1) of the matched tori have the same scheduled
mass (paper line 3600). -/
public theorem qdiff_prime_sched (b M i : ℕ) (θ : ℝ) (hi : 1 ≤ i) (hM : 1 ≤ M) :
    schedAt b (M - 1) θ (i - 1) = schedAt b M θ i := by
  unfold schedAt
  have h : ((i - 1 : ℕ) : ℤ) - ((M - 1 : ℕ) : ℤ) = (i : ℤ) - (M : ℤ) := by
    omega
  rw [h]

end Phi44.Proofs
