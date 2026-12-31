module

public import SigmaModel.Proofs.Spin.Covariance.NearChart
public import SigmaModel.Proofs.Spin.ActionExpansion.Proof
public import SigmaModel.Proofs.Spin.Contraction.RealizedScore
public import SigmaModel.Proofs.Obs.Isometry.Isometry

/-! L3678–L3686. Realize the covariance action data using the regular
one-step chart and the deterministic action expansion. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinContraction SpinSource
open scoped Matrix

/-- The expansion coefficients and the global perturbation bound belong to
the same reduced potential, with the same pole and output coordinates. -/
theorem realized_covariance_action (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ)
    (hφ : IsBump φ) (A : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
    ∃ η K b₀ : ℝ, 0 < η ∧ 1 ≤ K ∧ 1 < b₀ ∧ ∃ k : ℕ,
      ∀ b : ℝ, b₀ ≤ b →
      ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      |spinNoise b| * (2*D.σ^20) ≤ 1/2 →
      let X := spinAux L (spinRadius 1 b)
      let dist := fun i j : (X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n) =>
        let loc := Sum.elim Prod.fst (fun y => (X.per 0).proj
          ((ordinaryGrid φ L).mat *ᵥ (X.per 1).lift y.1))
        (X.per 0).dist (loc i) (loc j)
      ∀ (e : Sph n) (w : X.Grp 1 × Fin n → ℝ), ‖w‖ ≤ D.σ^12 →
      ∃ H : CovarianceActionData dist w (spinNoise b) D.σ η K k,
        H.potential = fun z => D.reducedPotential (ordinaryGrid φ L) e (z,w) := by
  obtain ⟨L₁,hL₁,H₁⟩ := SpinActionExpansion.proof n hn φ hφ A F c C hc hC
  obtain ⟨L₂,hL₂,H₂⟩ := realized_score_jet Isometry.proof hn hφ A F c C hc
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L _ hL σpoly C_L A₀ d hCL hA₀
  obtain ⟨η,K₁,b₁,k₁,hη,hK₁,hb₁,H₁⟩ := H₁ L ((le_max_left _ _).trans hL)
    σpoly C_L A₀ d hCL hA₀
  obtain ⟨K₂,b₂,k₂,hK₂,hb₂,H₂⟩ := H₂ L ((le_max_right _ _).trans hL)
    σpoly C_L A₀ 1 d hCL hA₀ zero_lt_one
  let K := 1+K₁+K₂
  let k := max k₁ k₂
  refine ⟨η,K,max b₁ b₂,hη,by dsimp [K]; linarith,hb₁.trans_le (le_max_left _ _),k,?_⟩
  intro b hb D O hD hclip X dist e w hw
  have hb' : 1 < b := hb₁.trans_le ((le_max_left _ _).trans hb)
  have hσ : 1 < D.σ := by linarith [hD.2.2.1, Real.log_pos hb']
  have hDb := hD.1
  have hdata := hD
  obtain ⟨_,_,_,_,R,i,κ,C₀,ε,ε',hg,_,hr⟩ := hdata
  have hreg := hr.1.grid
  rw [hg] at hreg
  obtain ⟨U,hU,hUa⟩ := realized_action_continuation D hr
  have hW := reducedPotential_smooth D (ordinaryGrid φ L) (by omega : 2 ≤ n) hreg
    (by rw [hDb]; linarith) e (by linarith) (by rw [hDb]; exact hclip.trans_lt (by norm_num))
    U hU hUa
  have hWm : Measurable (fun z : X.Grp 0 × Fin n → ℝ =>
      D.reducedPotential (ordinaryGrid φ L) e (z,w)) :=
    (hW.continuous.comp (continuous_id.prodMk continuous_const)).measurable
  obtain ⟨D₂,D₄,hD₂₄,hTaylor⟩ := H₁ b ((le_max_left _ _).trans hb) D O hD e
  have hglobal := H₂ b ((le_max_right _ _).trans hb) D O hD e w (by simpa using hw)
  refine ⟨⟨fun z => D.reducedPotential (ordinaryGrid φ L) e (z,w),D₂,D₄,hWm,?_,?_,?_,?_⟩,rfl⟩
  · intro z
    have hz := (le_add_of_nonneg_right (norm_nonneg _)).trans (hglobal z)
    refine hz.trans ?_
    have h : K₂ ≤ K := by dsimp [K]; linarith
    have hk : D.σ^k₂ ≤ D.σ^k := pow_le_pow_right₀ hσ.le (le_max_right _ _)
    gcongr
  · intro i
    have hn : 0 ≤ spinWickIncident dist η i D₄ := by unfold spinWickIncident; positivity
    exact ((le_add_of_nonneg_right hn).trans (hD₂₄ i)).trans (by dsimp [K]; linarith)
  · intro i
    have hn : 0 ≤ spinWickIncident dist η i D₂ := by unfold spinWickIncident; positivity
    exact ((le_add_of_nonneg_left hn).trans (hD₂₄ i)).trans (by dsimp [K]; linarith)
  · intro z hz
    have hz' := hz.trans (pow_le_pow_right₀ hσ.le (by decide : 16 ≤ 18))
    have ht := (le_add_of_nonneg_right (norm_nonneg _)).trans (hTaylor z w hz' hw)
    refine ht.trans ?_
    have h : K₁ ≤ K := by dsimp [K]; linarith
    have hk : D.σ^k₁ ≤ D.σ^k := pow_le_pow_right₀ hσ.le (le_max_left _ _)
    gcongr

end SigmaModel.SpinCovarianceProof
