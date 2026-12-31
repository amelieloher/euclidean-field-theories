module

public import SigmaModel.Proofs.Spin.Source.ChartBudget

/-!
# Uniform free-law scalar readout estimates
L3472–L3489. The same bounds will be used for the input law and
the zero-covariance output field.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction

/-- Weighted and global coordinate bounds for a free or deterministic chart. -/
structure ReadoutChartBounds {I : Type} [Fintype I] (P : Matrix I I ℝ)
    (u h : I → ℝ) (dist : I → I → ℝ) (o : I) (σ K M : ℝ) : Prop where
  cov : P.PosSemidef
  diag : ∀ i, P i i ≤ K
  dist_nonneg : ∀ i, 0 ≤ dist o i
  mean_growth : ∀ i, |u i| ≤ M * (1 + dist o i) ^ 2
  dir_growth : ∀ i, |h i| ≤ M * (1 + dist o i) ^ 2
  mean_sup : ∀ i, |u i| ≤ K * σ ^ 12
  dir_sup : ‖h‖ ≤ K * σ ^ 20
  card : (Fintype.card I : ℝ) ≤ K * σ ^ 20

/-- Enlarge the two constants in a free or deterministic chart budget. -/
theorem ReadoutChartBounds.mono {I : Type} [Fintype I] {P : Matrix I I ℝ}
    {u h : I → ℝ} {dist : I → I → ℝ} {o : I} {σ K M K' M' : ℝ}
    (B : ReadoutChartBounds P u h dist o σ K M)
    (_hσ : 0 ≤ σ) (hK : K ≤ K') (hM : M ≤ M') :
    ReadoutChartBounds P u h dist o σ K' M' := by
  refine ⟨B.cov, fun i => (B.diag i).trans hK, B.dist_nonneg,
    fun i => (B.mean_growth i).trans (by gcongr),
    fun i => (B.dir_growth i).trans (by gcongr),
    fun i => (B.mean_sup i).trans (by gcongr), B.dir_sup.trans (by gcongr),
    B.card.trans (by gcongr)⟩

/-- Uniform estimates for a scalar harmonic test on one coordinate law. -/
theorem uniform_chart_budget (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (η K : ℝ) (hη : 0 < η) (hK : 1 ≤ K) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → 1 < σ →
        σ ≤ 2 * (1 + Real.log b) → (n : ℝ) ≤ σ ^ 2 →
        |spinNoise b| * (2 * σ ^ 20) ≤ 1 / 2 →
        ∀ {X : Type} [Fintype X] [DecidableEq X] (e : Sph n) (p : X → ℝ)
          (L : Tensor n l →L[ℝ] ℝ), (∑ x, p x) = 1 → (∑ x, |p x|) ≤ K → ‖L‖ ≤ 1 →
          ∀ J : ScalarChartJet e σ p L,
          ∀ (dist : X × Fin n → X × Fin n → ℝ) (o : X × Fin n),
          (∀ m, spinWickAnchor dist η o (J.scalar m) ≤ K) →
          ∀ (P : Matrix (X × Fin n) (X × Fin n) ℝ) (u h : X × Fin n → ℝ) (M : ℝ),
          1 ≤ M → ReadoutChartBounds P u h dist o σ K M →
          ∀ r : Fin 5, r = 1 ∨ r = 2 →
          (r = 2 → ∀ v, L v = inner ℝ v (harmonic l (e : Amb n))) →
          let g := spinNoise b
          let F := fun z => L (spinLinear (n := n) l p
            (fun x => spinChartReadAmbient e g σ z x))
          let f := fun z => F z - L (harmonic l (e : Amb n))
          let df := fun z => fderiv ℝ F z h
          let U := fun z => g ^ r.val * spinWickEval (J.scalar r) z
          let dU := fun z => g ^ r.val * fderiv ℝ (spinWickEval (J.scalar r)) z h
          let T := fun z => g * spinWickEval (J.scalar 1) z + g ^ 2 * spinWickEval (J.scalar 2) z
          let dT := fun z => g * fderiv ℝ (spinWickEval (J.scalar 1)) z h +
            g ^ 2 * fderiv ℝ (spinWickEval (J.scalar 2)) z h
          ContDiff ℝ 1 F ∧ ScalarReadoutBudget (gaussianCoords u P) f df U dU T dT g M C r.val := by
  obtain ⟨C₁, hC₁, H₁⟩ := chart_series_moments η K hη hK
  obtain ⟨C₂, b₀, hC₂, hb₀, H₂⟩ := scalar_test_integrated n l hn hl K hK
  let C := C₁ + C₂
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨6 * C, b₀, by positivity, hb₀, ?_⟩
  intro b σ hb hσ hσ₁ hσ' hnσ hgsmall X _ _ e p L hp hpabs hL J dist o hA P u h M hM B
    r hr hlong g F f df U dU T dT
  have hbpos : 0 < b := by linarith
  have hg : 0 < g := by unfold g spinNoise; positivity
  have hg' : g ≤ 1 := by
    unfold g spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hC₁' : C₁ ≤ C := by dsimp only [C]; linarith
  have hC₂' : C₂ ≤ C := by dsimp only [C]; linarith
  obtain ⟨HU, HdU⟩ := H₁ P u h dist o M hM B.cov B.diag B.dist_nonneg
    B.mean_growth B.dir_growth J.scalar hA
  have HU' : ScalarSeriesBudget (gaussianCoords u P) (fun m => spinWickEval (J.scalar m)) M C :=
    ⟨HU.integrable, fun m hm => (HU.moment m hm).trans (by gcongr)⟩
  have HdU' : ScalarSeriesBudget (gaussianCoords u P)
      (fun m z => fderiv ℝ (spinWickEval (J.scalar m)) z h) M C :=
    ⟨HdU.integrable, fun m hm => (HdU.moment m hm).trans (by gcongr)⟩
  have hmass (m : Fin 5) :=
    (anchor_total_mass (J.scalar m) dist η o B.dist_nonneg hη.le).trans (hA m)
  obtain ⟨hF, _, H⟩ := H₂ b σ hb hσ hσ₁ hσ' hnσ hgsmall e p L hp hpabs hL
    J hmass h B.dir_sup
  obtain ⟨hI, hRm⟩ := H P u B.cov B.diag B.mean_sup B.card
  have hodd (hr : r = 2) : spinWickEval (J.scalar 1) = 0 ∧ spinWickEval (J.scalar 3) = 0 :=
    ⟨funext (J.odd (by omega) (by linarith) (hlong hr) 1 (by decide)),
      funext (J.odd (by omega) (by linarith) (hlong hr) 3 (by decide))⟩
  refine ⟨hF, chart_budget_of_series J (gaussianCoords u P) g M C hM hC.le hg.le hg'
    hp (by linarith) r hr hodd F hF h HU' HdU' _ rfl hI ?_⟩
  exact hRm.trans (by gcongr)

end SigmaModel.SpinSource
