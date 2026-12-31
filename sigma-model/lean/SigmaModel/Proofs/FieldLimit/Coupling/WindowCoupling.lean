module

public import SigmaModel.Proofs.FieldLimit.Coupling.WindowBracket
public import SigmaModel.Proofs.FieldLimit.Coupling.PairedTerminal
public import SigmaModel.Proofs.FieldLimit.Coupling.AnchorWindow
import all SigmaModel.Proofs.FieldLimit.Coupling.PairDifference
import all SigmaModel.Proofs.FieldLimit.Coupling.WindowTests
import all SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare

/-! # Combining the endpoint, completed martingale and early-tail couplings,
L8181–L8237. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace SigmaModel.FieldCouplingProof

/-- Combine the estimates on the two sets of separately stopped tests.
The input `X` is the microscopic anchored observation in the shifted window. -/
theorem paired_window_coupling {n R J : ℕ} [NeZero R] {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (q : ℝ≥0 → Ω → Config (Site R R) n) {β θ T s : ℝ} (hq : IsLangevin β R P q)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hs : 1 ≤ s)
    (hterminal : FieldMeshTerminal.Stmt) (hcov : FieldMeshCovariance.Stmt)
    (V : (Site R R → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hVe : ∀ x, V (ambient x) = torusEnergy β x)
    (v : Config (Site R R) n → Amb n) (hv : Measurable v) (hvn : ∀ q, ‖v q‖ ≤ 1)
    (E E₀ : Ω → Amb n) (E' : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n)
    (hE : Measurable E) (hE₀m : Measurable E₀) (hd : IsLimitData P' E' W)
    (hEn : ∀ᵐ o ∂P, ‖E o‖ = 1) (hdir : P.map E = P'.map E')
    (hE₀ : ∀ m, @Measurable Ω (Amb n)
      (fieldMeshFiltration q hq.measurable θ (s + T) hθ (by linarith) m 0) _ E)
    (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n) (hY : ∀ f, ContDiff ℝ 1 (Y f))
    (h : E2 → ℝ) (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ) (hτ : ∀ i, τ i ∈ Icc 0 T)
    (hf : ∀ i, Integrable (f i)) (hf₂ : ∀ i, MemLp (f i) 2 volume)
    (hg : ∀ i, Integrable ((∫ x, f i x) • h)) (hg₂ : ∀ i, MemLp ((∫ x, f i x) • h) 2 volume)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (tests : SmoothWindowTests μ V θ A B D
      (pairedFamily (fun i => s + τ i) (fun _ => s)) Y
      (pairedFamily f (fun i => (∫ x, f i x) • h)))
    (Q C U C₀ C₁ C₂ C₃ : ℝ)
    (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hU : 0 ≤ U) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hm : ∀ t ∈ Icc 0 (s + T), MeasurePreserving (q ((θ * t).toNNReal)) P μ)
    (hclose : ∀ t ∈ Icc 0 (s + T), eLpNorm (fun o => v (q ((θ * t).toNNReal) o) - E o) 2 P ≤
      ENNReal.ofReal U)
    (hshift : eLpNorm (E₀ - E) 2 P ≤ ENNReal.ofReal C₂)
    (X : Ω → EuclideanSpace ℝ (Fin J × Fin n)) (hX : Measurable X)
    (hStart : ∀ i j, eLpNorm (fun o =>
      Y (backwardProfile (s + τ i) (f i) 0) (ambient (q 0 o)) j -
        Y (backwardProfile s ((∫ x, f i x) • h) 0) (ambient (q 0 o)) j) 2 P ≤
          ENNReal.ofReal C₀)
    (hEnd : ∀ i j, eLpNorm (fun o =>
      X o (i, j) - (Y (f i) (ambient (q ((θ * (s + τ i)).toNNReal) o)) j -
        Y ((∫ x, f i x) • h) (ambient (q ((θ * s).toNNReal) o)) j)) 2 P ≤
          ENNReal.ofReal C₁)
    (htrace : ∀ i, (∫ x, pairedFamily f (fun i => (∫ y, f i y) • h) i x ^ 2) ≤ Q)
    (hI : let σ := pairedFamily (fun i => s + τ i) (fun _ => s)
      let F := pairedFamily f (fun i => (∫ x, f i x) • h)
      ∀ t ∈ Icc 0 (s + T), ∀ i j, t ≤ min (σ i) (σ j) →
        |∫ x, backwardProfile (σ i) (F i) t x * backwardProfile (σ j) (F j) t x| ≤ Q)
    (hΓ : let σ := pairedFamily (fun i => s + τ i) (fun _ => s)
      let F := pairedFamily f (fun i => (∫ x, f i x) • h)
      ∀ t ∈ Icc 0 (s + T), ∀ i j, t ≤ min (σ i) (σ j) →
        eLpNorm (fun x => fieldGamma θ (Y (backwardProfile (σ i) (F i) t))
          (Y (backwardProfile (σ j) (F j) t)) x -
          (∫ x, backwardProfile (σ i) (F i) t x * backwardProfile (σ j) (F j) t x) •
            mobProjection (v x)) 2 μ ≤ ENNReal.ofReal C)
    (htail : CoupledWithin (P'.map fun o => (E' o, pairDifference (packedProjectedNoise E' W
      (pairedFamily (fun i => stoppedHeatProfile (s + τ i) (f i))
        (fun i => stoppedHeatProfile s ((∫ x, f i x) • h))) o)))
      (P'.map fun o => (E' o, fieldLimitSamples E' W h f τ o)) C₃) :
    let Λ := 2 * (D * (Real.sqrt (Q + C) + D) + Real.sqrt (Q + C) * D) + 2 * C +
      4 * Real.sqrt n * Q * U
    CoupledWithin (P.map fun o => (E₀ o, X o))
      (P'.map fun o => (E' o, fieldLimitSamples E' W h f τ o))
      (C₂ + Real.sqrt ((J * n : ℕ) : ℝ) * (C₀ + C₁ + 4 * A + 2 * (s + T) * B) +
        2 * Real.sqrt (Real.sqrt ((J + J) * n : ℕ) *
          ((((J + J) * n : ℕ) : ℝ) ^ 2 * Λ * (s + T))) + C₃) := by
  let σ := pairedFamily (fun i => s + τ i) (fun _ => s)
  let F := pairedFamily f (fun i => (∫ x, f i x) • h)
  let a := fun i => stoppedHeatProfile (σ i) (F i)
  let Z := fieldMeshTerminal θ (s + T) (coordinateRelease σ) V tests.G q
  let X₁ := fun o => pairDifference ((fieldSampleReindex (J + J) n).symm (Z o))
  let X₂ := fun o => pairDifference (packedProjectedNoise E' W a o)
  have hσ₁ (i : Fin J) : s + τ i ∈ Icc 0 (s + T) := ⟨by linarith [ (hτ i).1],
    by linarith [(hτ i).2]⟩
  have hσ₂ (i : Fin J) : s ∈ Icc 0 (s + T) := ⟨by linarith, by linarith⟩
  have hσ (i : Fin (J + J)) : σ i ∈ Icc 0 (s + T) := by
    apply Fin.addCases (motive := fun i => σ i ∈ Icc 0 (s + T))
      (fun i => by simpa only [σ, pairedFamily, Fin.addCases_left] using hσ₁ i)
      (fun i => by simpa only [σ, pairedFamily, Fin.addCases_right] using hσ₂ i) i
  have hFi (i : Fin (J + J)) : Integrable (F i) := by
    apply Fin.addCases (motive := fun i => Integrable (F i) volume)
      (fun i => by simpa only [F, pairedFamily, Fin.addCases_left] using hf i)
      (fun i => by simpa only [F, pairedFamily, Fin.addCases_right] using hg i) i
  have hFi₂ (i : Fin (J + J)) : MemLp (F i) 2 volume := by
    apply Fin.addCases (motive := fun i => MemLp (F i) 2 volume)
      (fun i => by simpa only [F, pairedFamily, Fin.addCases_left] using hf₂ i)
      (fun i => by simpa only [F, pairedFamily, Fin.addCases_right] using hg₂ i) i
  have ha (i : Fin (J + J)) := stoppedHeatProfile_memLp (σ i) (F i) (hFi i) (hFi₂ i)
  have hZ₀ := (hterminal n R ((J + J) * n) hn hR β θ (s + T) hβ hθ (by linarith)
    Ω P q hq V tests.G (coordinateRelease σ) hV hVe tests.smooth
    (fun i => hσ (finProdFinEquiv.symm i).1)).1
  have hZ : AEMeasurable Z P := hZ₀
  have hx₁ : AEMeasurable X₁ P := continuous_pairDifference.measurable.comp_aemeasurable
    ((fieldSampleReindex (J + J) n).symm.continuous.measurable.comp_aemeasurable hZ)
  have hx₂ : Measurable X₂ := continuous_pairDifference.measurable.comp
    (measurable_packedProjectedNoise hd a ha)
  have he := paired_terminal_error P μ q hq.measurable hq.continuous (by linarith) hA hB
    V hV Y hY f (fun i => (∫ x, f i x) • h) (fun i => s + τ i) (fun _ => s)
    hσ₁ hσ₂ tests hm X C₀ C₁ hC₀ hC₁ hStart hEnd
  let c₁ := C₂ + Real.sqrt ((J * n : ℕ) : ℝ) * (C₀ + C₁ + 4 * A + 2 * (s + T) * B)
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have h₁ := coupledWithin_joint_lp P E E₀ X X₁ hE.aemeasurable hE₀m.aemeasurable
    hX.aemeasurable hx₁ C₂ _ hC₂ (by positivity) hshift he
  have hc := window_completion P P' μ q hq hn hR hβ hθ (by linarith : 0 ≤ s + T)
    hterminal hcov V hV hVe v hv hvn E E' W hE hd hEn hdir hE₀ Y hY F hFi hFi₂ σ hσ
    hD tests Q C U hQ hC hU hm hclose htrace hI hΓ
  let Λ := 2 * (D * (Real.sqrt (Q + C) + D) + Real.sqrt (Q + C) * D) + 2 * C +
    4 * Real.sqrt n * Q * U
  let c₂ := 2 * Real.sqrt (Real.sqrt ((J + J) * n : ℕ) *
    ((((J + J) * n : ℕ) : ℝ) ^ 2 * Λ * (s + T)))
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have h₂ := coupledWithin_pairDifference _ _ _ hc
  let G := fun z : Amb n × EuclideanSpace ℝ (Fin (J + J) × Fin n) =>
    (z.1, pairDifference z.2)
  have hG : Measurable G := measurable_fst.prodMk (continuous_pairDifference.measurable.comp
    measurable_snd)
  change CoupledWithin ((P.map fun o => (E o, (fieldSampleReindex (J + J) n).symm
    (Z o))).map G) ((P'.map fun o => (E' o, packedProjectedNoise E' W a o)).map G) c₂ at h₂
  have hmeasZ : AEMeasurable (fun o => (E o, (fieldSampleReindex (J + J) n).symm (Z o))) P :=
    hE.aemeasurable.prodMk ((fieldSampleReindex (J + J) n).symm.continuous.measurable
      |>.comp_aemeasurable hZ)
  rw [AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hmeasZ,
    Measure.map_map hG (hd.measurable_dir.prodMk (measurable_packedProjectedNoise hd a ha))] at h₂
  have h₂' : CoupledWithin (P.map fun o => (E o, X₁ o))
      (P'.map fun o => (E' o, X₂ o)) c₂ := h₂
  have hpair : a = pairedFamily (fun i => stoppedHeatProfile (s + τ i) (f i))
      (fun i => stoppedHeatProfile s ((∫ x, f i x) • h)) := by
    funext i
    apply Fin.addCases (motive := fun i => a i = _)
      (fun i => by simp only [a, σ, F, pairedFamily, Fin.addCases_left])
      (fun i => by simp only [a, σ, F, pairedFamily, Fin.addCases_right]) i
  have h₃ : CoupledWithin (P'.map fun o => (E' o, X₂ o))
      (P'.map fun o => (E' o, fieldLimitSamples E' W h f τ o)) C₃ := by
    dsimp only [X₂]
    rw [hpair]
    exact htail
  have : IsProbabilityMeasure (P.map fun o => (E o, X₁ o)) :=
    (Measure.isProbabilityMeasure_map_iff (hE.aemeasurable.prodMk hx₁)).2 inferInstance
  have : IsProbabilityMeasure (P'.map fun o => (E' o, X₂ o)) :=
    (Measure.isProbabilityMeasure_map_iff (hd.measurable_dir.prodMk hx₂).aemeasurable).2
      inferInstance
  let tri := (Bg.CoupledWithinCalculus.proof.{0, 0, 0, 0} (Amb n)
    (EuclideanSpace ℝ (Fin J × Fin n)) (EuclideanSpace ℝ (Fin J × Fin n))).2.2.2
  exact tri _ _ _ _ _ (add_nonneg hc₁ hc₂) hC₃ (tri _ _ _ c₁ c₂ hc₁ hc₂ h₁ h₂') h₃

end SigmaModel.FieldCouplingProof
