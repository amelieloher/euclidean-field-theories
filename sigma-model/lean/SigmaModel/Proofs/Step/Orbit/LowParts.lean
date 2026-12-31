module

public import SigmaModel.Proofs.Step.Orbit.NoiseFixed
public import SigmaModel.Proofs.Step.Orbit.DeterministicFixed
public import SigmaModel.Statements.Step.OrbitJetsAssembly
public import SigmaModel.Proofs.Obs.Valid.LargeScales

/-! Assemble Gaussian removal and deterministic cancellation at each of the two
admitted differentiability orders (L1842–L1869). -/

public section

namespace SigmaModel

private theorem low_budget_mono {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    {T : Periods Lattice} {u N N' : ℝ} {x : Lattice} {E : Finset (EdgeOf Lattice)}
    {f : Config Lattice n → 𝕜} (hf : T.SmoothLe r u x E f N) (hN : N ≤ N') :
    T.SmoothLe r u x E f N' := by
  obtain ⟨hs, a, ha, hb⟩ := hf
  exact ⟨hs, a, ha.trans hN, hb⟩

private theorem lowFixed (r₀ : ℕ) (hr₀ : r₀ ≤ 8) (hr₄ : 4 ≤ r₀)
    (hFar : FarPrediction.Stmt) (hMargins : Margins.Stmt) (hLarge : LargeStep.Stmt) :
    ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ C : ℝ, 0 < C ∧
      ForShortOrbit n Cl fun {𝕜} _ X₀ r x Q E f N =>
        let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
        let Y := X₀.g.index x
        let B := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
        let H := X.orbitAtZero x Q E f
        let F := fun V => X.movedOrbit x Q E f V - H V
        r = r₀ → ∀ j ≤ r, j ≤ 3 →
          Periods.plane.SmoothLe j X₀.u' Y B F (C / (X₀.g.side : ℝ) ^ 4 * N / 2) ∧
          Periods.plane.SmoothLe j X₀.u' Y B H (C / (X₀.g.side : ℝ) ^ 4 * N / 2) := by
  intro n Cl hn hCl
  obtain ⟨C₁, hC₁, H₁⟩ := Orbit.noise_fixed r₀ hr₀ hr₄ hFar hMargins hLarge n Cl hn hCl
  obtain ⟨C₂, hC₂, H₂⟩ := Orbit.deterministic_fixed r₀ hr₀ hr₄ hFar hMargins hLarge n Cl hn hCl
  have H := Uniformly.and (by omega : 2 ≤ n) H₁ H₂
    (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine ⟨2 * (C₁ + C₂), by positivity, Uniformly.mono (by omega) H ?_⟩
  intro _ _ X₀ _ _ h hu 𝕜 _ r hr x Q E f N hf hload htest
  dsimp only
  intro hr' j hj hj₃
  have hN : 0 ≤ N := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu
      (fun _ => ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩)
      (by intro b _; simp [Periods.diff, hu]))
  have h₁ := h.1 hu 𝕜 r hr x Q E f N hf hload htest hr' j hj hj₃
  have h₂ := h.2 hu 𝕜 r hr x Q E f N hf hload htest hr' j hj hj₃
  refine ⟨low_budget_mono h₁ ?_, low_budget_mono h₂ ?_⟩
  · calc
      _ ≤ (C₁ + C₂) / (X₀.g.side : ℝ) ^ 4 * N := by gcongr; linarith
      _ = _ := by ring
  · calc
      _ ≤ (C₁ + C₂) / (X₀.g.side : ℝ) ^ 4 * N := by gcongr; linarith
      _ = _ := by ring

theorem MovedOrbitLowParts.proof : MovedOrbitLowParts.Stmt := by
  have hScales := LargeScales.proof
  have hLarge := LargeStep.proof_of hScales
  have hFar := FarPrediction.proof_of Prediction.proof hLarge
  have hCentre := CentreChords.proof_of Prediction.proof hFar hLarge
  have hMargins := Margins.proof_of hScales hCentre
  intro n Cl hn hCl
  obtain ⟨C₇, hC₇, H₇⟩ := lowFixed 7 (by decide) (by decide) hFar hMargins hLarge n Cl hn hCl
  obtain ⟨C₈, hC₈, H₈⟩ := lowFixed 8 (by decide) (by decide) hFar hMargins hLarge n Cl hn hCl
  have H := Uniformly.and (by omega : 2 ≤ n) H₇ H₈
    (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine ⟨max C₇ C₈, lt_max_of_lt_left hC₇, Uniformly.mono (by omega) H ?_⟩
  intro _ _ X₀ _ _ h hu 𝕜 _ r hr x Q E f N hf hload htest
  dsimp only
  intro j hj hj₃
  have hN : 0 ≤ N := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu
      (fun _ => ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩)
      (by intro b _; simp [Periods.diff, hu]))
  rcases hr with rfl | rfl
  · have h' := h.1 hu 𝕜 7 (Or.inl rfl) x Q E f N hf hload htest rfl j hj hj₃
    exact ⟨low_budget_mono h'.1 (by gcongr; exact le_max_left _ _),
      low_budget_mono h'.2 (by gcongr; exact le_max_left _ _)⟩
  · have h' := h.2 hu 𝕜 8 (Or.inr rfl) x Q E f N hf hload htest rfl j hj hj₃
    exact ⟨low_budget_mono h'.1 (by gcongr; exact le_max_right _ _),
      low_budget_mono h'.2 (by gcongr; exact le_max_right _ _)⟩

end SigmaModel
