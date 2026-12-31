module

public import SigmaModel.Proofs.Step.FormalContraction.OutputBounds
public import SigmaModel.Proofs.Step.LowKernels.RegularBounds
public import SigmaModel.Proofs.Step.LowKernels.Orders
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! Uniform bounds of the matched polynomials and scalars for ModelTaylor (L2081–L2088). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical FormalContraction FormalBoundsEstimates LowKernelEstimates

private theorem collected_bounds {I : FormalInput Lattice Lattice} {ρ N : ℝ}
    (hρ : 0 < ρ) (hN : 0 < N)
    (hI : StepSeriesBounds I (anchorWeight I.grid Periods.plane Periods.plane ρ 0) N) :
    let C := collectionConstant (ρ / 2) ρ
    let B := 1 + 2 * N + 2 * C * N + C * (N + 4 * C * N ^ 2)
    InBox (fun _ => ρ / 2) (fun _ => B) (formalStep I).poly ∧
      |(formalStep I).d₂| + |(formalStep I).d₄| + |(formalStep I).α| +
        |(formalStep I).ζ| ≤ B := by
  let ω := anchorWeight I.grid Periods.plane Periods.plane ρ 0
  have hz : StepSeriesDifference I I ω (N * 0) := by
    have h0 := normLe_zero hI.second.1
    constructor <;> simpa only [sub_self, mul_zero, ω] using h0
  obtain ⟨hp, hs, _⟩ := output_of_series hρ (by positivity : 0 ≤ ρ / 2)
    le_rfl hN le_rfl rfl hI hI hz
  exact ⟨hp, hs⟩

/-- The estimates used by the Taylor comparison, with a common constant controlling the
exponential rate from below. -/
structure OutputBounds (n : ℕ) (X : StepData) (K : ℝ) : Prop where
  kernels : RegularBounds X K
  families : InBox (fun _ => K⁻¹) (fun _ => K) (X.formalOut n).poly
  scalars : |(X.formalOut n).d₂| + |(X.formalOut n).d₄| +
    |(X.formalOut n).α| + |(X.formalOut n).ζ| ≤ K

private theorem collected_at_side (n ℓ : ℕ) (Cl : StepClass) (σ : ℕ → ℕ → ℝ)
    (a K : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ X : StepData, X.S.c₀ = Cl.c₀ → X.g.side = ℓ →
      X.sym.Nonempty → CoefBound X.poly σ a → RegularBounds X K →
        OutputBounds n X B := by
  let U := max K a
  let τ := positiveRates σ
  have hc : 0 < K⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hK)
  obtain ⟨ρ, N, hρ, hN, hF⟩ := FormalBounds.proof n ℓ Cl.c₀ K⁻¹ U τ hc
    (positiveRates_pos σ)
  let C := collectionConstant (ρ / 2) ρ
  let B₀ := 1 + 2 * N + 2 * C * N + C * (N + 4 * C * N ^ 2)
  let B := max (max K B₀) (ρ / 2)⁻¹
  have hKB : K ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₀B : B₀ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB : 1 ≤ B := hK.trans hKB
  have hρB : B⁻¹ ≤ ρ / 2 := by
    have hh := inv_anti₀ (inv_pos.mpr (by positivity : 0 < ρ / 2)) (le_max_right
      (max K B₀) (ρ / 2)⁻¹)
    simpa [B] using hh
  refine ⟨B, hB, ?_⟩
  intro X hgeom hside hsym hcoef hReg
  have hbox := box_mono (coef_inBox hcoef) (fun _ _ => le_max_right K a)
  have hO := smallOn_bound_mono hReg.small (le_max_left K a)
  have hb := (hF X.g X.sym hReg.lawful hside hsym Lattice Lattice
    Periods.plane Periods.plane (plane_coarse X.g) X.O X.poly hO hbox).2.1 0
  have hI : StepSeriesBounds (X.formalIn n)
      (anchorWeight X.g Periods.plane Periods.plane ρ 0) N := by
    constructor
    · simpa [StepData.formalIn, formalInput, hgeom, StepOps.fold_plane] using hb.2.2.1
    · simpa [StepData.formalIn, formalInput, hgeom, StepOps.fold_plane] using hb.2.2.2.1
    · simpa [StepData.formalIn, formalInput, hgeom, StepOps.fold_plane,
        FormalInput.energyCoef] using hb.2.2.2.2.1 2 (by decide)
    · simpa [StepData.formalIn, formalInput, hgeom, StepOps.fold_plane,
        FormalInput.energyCoef] using hb.2.2.2.2.1 4 (by decide)
  obtain ⟨hp, hs⟩ := collected_bounds hρ hN hI
  refine ⟨hReg.mono hK hKB, ?_, hs.trans hB₀B⟩
  intro p hp'
  exact bound_mono (bound_rate_mono (hp p hp') hρB) hB₀B

theorem OutputBounds.mono {n : ℕ} {X : StepData} {K B : ℝ}
    (h : OutputBounds n X K) (hK : 1 ≤ K) (hKB : K ≤ B) : OutputBounds n X B := by
  refine ⟨h.kernels.mono hK hKB, ?_, h.scalars.trans hKB⟩
  intro p hp
  exact bound_mono (bound_rate_mono (h.families p hp)
    (inv_anti₀ (zero_lt_one.trans_le hK) hKB)) hKB

/-- Obtain uniform bounds on the output coefficients for every regular step. -/
theorem output_bounds_uniform (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (fun _ K X => OutputBounds n X K) := by
  obtain ⟨m, L₀, P₀, h⟩ := regular_bounds Prediction.proof n Cl hn hCl
  refine ⟨m, L₀, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  obtain ⟨B₁, hB₁, h₁⟩ := collected_at_side n L Cl σ a K hK
  obtain ⟨B₂, hB₂, h₂⟩ := collected_at_side n (5 * L) Cl σ a K hK
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, fun H hH k hk X hX => ?_⟩
  have hReg := h H hH k hk X hX
  have hgeom : X.S.c₀ = Cl.c₀ := by
    obtain ⟨ε, κ, C, hg, _⟩ := hX.kernels
    rw [hg]
    rfl
  have hsym : X.sym.Nonempty := by
    rcases hX.sym with hs | hs
    · rw [hs]
      exact Finset.univ_nonempty
    · rw [hs]
      decide
  rcases hX.side with hs | hs
  · exact (h₁ X hgeom hs hsym hX.coef hReg).mono hB₁ (le_max_left _ _)
  · exact (h₂ X hgeom hs hsym hX.coef hReg).mono hB₂ (le_max_right _ _)

end SigmaModel.ModelTaylorAux
