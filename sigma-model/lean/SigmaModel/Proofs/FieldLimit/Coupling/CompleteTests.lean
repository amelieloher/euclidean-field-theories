module

public import SigmaModel.Proofs.FieldLimit.Coupling.CovarianceWindow
public import SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
import all SigmaModel.Proofs.FieldLimit.Coupling.SmoothMesh

/-! # Completion and comparison of stopped tests with projected noise,
L8205–L8236. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

theorem complete_noise_tests {n R J : ℕ} [NeZero R] {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {β θ T : ℝ} (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : IsLangevin β R P q)
    (hterminal : FieldMeshTerminal.Stmt) (hcov : FieldMeshCovariance.Stmt)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (V : (Site R R → Amb n) → ℝ)
    (G : ℝ × (Site R R → Amb n) → Amb (J * n)) (τ : Fin (J * n) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hVeq : ∀ x, V (ambient x) = torusEnergy β x)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hτ : ∀ i, τ i ∈ Icc 0 T)
    (E : Ω → Amb n) (E' : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n)
    (hE : Measurable E) (hd : IsLimitData P' E' W) (hdir : P.map E = P'.map E')
    (hEunit : ∀ᵐ o ∂P, ‖E o‖ = 1)
    (hE₀ : ∀ m, @Measurable Ω (Amb n)
      (fieldMeshFiltration q hq.measurable θ T hθ hT m 0) _ E)
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (Q D : ℝ) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (htrace : ∀ i t, t ∈ Icc 0 T → (∫ x, a i (t, x) ^ 2) ≤ Q)
    (hH : Integrable (fun z : ℝ × Ω => completionPack (stoppedBracket θ τ G q z.1 z.2))
      ((volume.restrict (Icc 0 T)).prod P))
    (hB : Integrable (fun z : ℝ × Ω => completionPack (noiseBracket a (E z.2) z.1))
      ((volume.restrict (Icc 0 T)).prod P))
    (hbudget : ∀ t ∈ Icc 0 T, (∫ o, Bg.completionHS
      (stoppedBracket θ τ G q t o - noiseBracket a (E o) t) ∂P) ≤ D) :
    CoupledWithin
      (P.map fun o => (E o, (fieldSampleReindex J n).symm (fieldMeshTerminal θ T τ V G q o)))
      (P'.map fun o => (E' o, packedProjectedNoise E' W
        (fun i => windowProfile (Icc 0 T) (a i)) o))
      (Real.sqrt (Real.sqrt (J * n : ℕ) * (D * T))) := by
  let B (m : ℕ) (k : Fin (m + 1)) (e : Amb n) :=
    fieldNoiseCovariance (fun i => windowProfile (Icc (fieldMeshTime T m k.val)
      (fieldMeshTime T m (k.val + 1))) (a i)) e
  let C := fieldNoiseCovariance (n := n) (fun i => windowProfile (Icc 0 T) (a i))
  let K := 2 * (n : ℝ) * J * Q * T
  have hBs (m : ℕ) (k : Fin (m + 1)) :
      Measurable (B m k) ∧ ∀ᵐ o ∂P,
        (B m k (E o)).PosSemidef ∧ (B m k (E o)).trace ≤ K / (m + 1 : ℝ) := by
    refine ⟨fieldNoiseCovariance_measurable _, ?_⟩
    filter_upwards [hEunit] with o ho
    exact ⟨fieldNoiseCovariance_posSemidef (E o) ho _
      (fun i => windowProfile_memLp measurableSet_Icc (ha i)),
        window_covariance_trace a ha hT htrace (E o) m k⟩
  have hCs (m : ℕ) : (fun o => ∑ k, B m k (E o)) =ᵐ[P] fun o => C (E o) :=
    ae_of_all _ fun o => sum_window_covariance a ha hT m (E o)
  have hmesh (m : ℕ) := mesh_noise_budget P E a ha (stoppedBracket θ τ G q)
    hT hH hB hbudget m
  obtain ⟨γ, hsource, hchar, hcost⟩ := complete_stopped_tests hterminal hcov
    hn hR hβ hθ hT hq V G τ hV hVeq hG hτ E hE B C K (D * T) (by positivity)
    (mul_nonneg hD hT) hE₀ hBs hCs
    (fun m k => ((hmesh m).1 k).1) (fun m k => ((hmesh m).1 k).2)
    (fun m => (hmesh m).2)
  have hU := (hterminal n R (J * n) hn hR β θ T hβ hθ hT Ω P q hq V G τ
    hV hVeq hG hτ).1
  refine completion_noise_coupling P P' E E' W hE hd hdir _
    (fun i => windowProfile_memLp measurableSet_Icc (ha i)) _ hU γ _ hsource hchar ?_
  rw [Real.sq_sqrt (by positivity)]
  exact hcost

end SigmaModel.FieldCouplingProof
