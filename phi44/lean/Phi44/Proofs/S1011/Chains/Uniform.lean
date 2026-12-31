module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S1011.Chains.Contraction
import Phi44.Proofs.S7b.Shift.LinkPrep
import Phi44.Proofs.S12.OneLink.Transport

/-! The choices of block width and size cutoff for the contraction
in Lemma 11.1(i), paper lines 3484 and 3494. -/

open Filter MeasureTheory Real
open scoped Topology

namespace Phi44.Proofs

/-- After fixing the constants of Section 7, the same large block width
gives the Jensen estimate and the factor one half. -/
public theorem chains_block_threshold {c ζ C D : ℝ} (hc : 0 < c) (hζ : 0 < ζ)
    (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ b : ℕ in atTop,
      (32 * C + 8) * (b : ℝ) ^ (-ζ) * chainsCoarseMass c ≤ 1 ∧
      (D * (b : ℝ) ^ (-ζ) * √(2 * exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c))) *
        (chainsCoarseMass c * chainsCoarseMass (c / 2)) ≤ 1 / 2 := by
  let A := (32 * C + 8) * chainsCoarseMass c
  let B := D * √(2 * exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c)) *
    (chainsCoarseMass c * chainsCoarseMass (c / 2))
  have hmass (r : ℝ) (hr : 0 < r) : 0 < chainsCoarseMass r := by
    unfold chainsCoarseMass
    exact mul_pos (exp_pos _) (coerciveExpMass_pos (half_pos hr))
  have hA : 0 < A := mul_pos (by linarith only [hC]) (hmass c hc)
  have hB : 0 < B := by
    dsimp [B]
    exact mul_pos (mul_pos hD (Real.sqrt_pos.mpr (mul_pos two_pos (exp_pos _))))
      (mul_pos (hmass c hc) (hmass (c / 2) (half_pos hc)))
  have ht := (tendsto_rpow_neg_atTop hζ).comp tendsto_natCast_atTop_atTop
  have hlim : ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ (-ζ) < min (1 / A) ((1 / 2) / B) :=
    ht.eventually (Iio_mem_nhds (lt_min (div_pos one_pos hA) (div_pos (by norm_num) hB)))
  filter_upwards [hlim] with b hb
  have h₁ := (le_div_iff₀ hA).mp (hb.le.trans (min_le_left _ _))
  have h₂ := (le_div_iff₀ hB).mp (hb.le.trans (min_le_right _ _))
  constructor
  · convert h₁ using 1
    dsimp [A]
    ring
  · convert h₂ using 1
    dsimp [B]
    ring

/-- Part (i) of Lemma 11.1, with the constants in the order of the statement. -/
public theorem chains_contraction_of (h1 : ConditionalLawBounds.Stmt) (h2 : TransferBounds.Stmt)
    (h4 : MixtureCoercivity.Stmt) (h7 : TransferMatrix.ExistsUnique.Stmt)
    (h8 : ConditionalExpectation.Gradient.Stmt) :
    ∀ᶠ _c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ),
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
    ∀ᶠ _ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ, ∀ [NeZero b], Odd b →
    ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
      IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → (∀ φ, V (-φ) = V φ) →
        StepDomain b N' V ∧
        ∀ (F : TorusField (b * N') → ℝ) (f : TorusSite (b * N') → TorusSite (b * N') → ℝ),
          IsStarBound F f → (∀ φ', Integrable F (conditionalLaw b V φ')) ∧
          ∃ f' : TorusSite N' → TorusSite N' → ℝ, IsStarBound (condExp b V F) f' ∧
            starSum f' ≤ starSum f / 2 := by
  obtain ⟨c, hc, h4⟩ := h4
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  filter_upwards [hpos, h1, h2, h4] with c₀ hc₀ h1 h2 h4
  filter_upwards [h1, h2, h4] with ϱ h1 h2 h4
  filter_upwards [h1, h2, h4] with κ h1 h2 h4
  filter_upwards [h1, h2, h4] with δ h1 h2 h4
  filter_upwards [h1, h2, h4] with Λ h1 h2 h4
  filter_upwards [hpos, h1, h2, h4] with ζ hζ h1 h2 h4
  filter_upwards [h1, h2, h4] with ϱ' h1 h2 h4
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨D, hD, h2⟩ := h2
  filter_upwards [h1, h2, h4, chains_block_threshold hc₀ hζ hC hD] with b h1 h2 h4 hb
  filter_upwards [h1, h2, h4] with ε₀ h1 h2 h4
  intro θ hθ Λ' ς _ hOdd N' _ hEven m V hV he
  obtain ⟨hVs, hCo⟩ := h4 θ hθ Λ' ς hOdd N' hEven m V hV
  have hH (p) := shift_mixture_hessianGE hc hc₀.le hζ.le hVs hCo p
  have hData := h1 θ hθ Λ' ς hOdd N' hEven m V hV
  have hTransfer := h2 θ hθ Λ' ς hOdd N' hEven m V hV
  have hV₀ := oneLink_fderiv_even (hVs.contDiff.differentiable (by simp)) he
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hcontract (F f) (hf : IsStarBound F f) :=
    chains_contract_step h8 h7 hc₀ hC hD.le
      (show 0 < c * ((b : ℝ) ^ 2)⁻¹ by positivity) hVs hH
      (fun p => (hData p).2.2.2.2.2 hV₀)
      (fun p => (hData p).2.2.2.2.1)
      (fun p => (hTransfer p).2.1) hb.1 hb.2 hf
  exact ⟨(stepDomain_iff_hasGibbsDensity b V).2 (fun p => (hData p).1),
    fun F f hf => (hcontract F f hf).2⟩

end Phi44.Proofs
