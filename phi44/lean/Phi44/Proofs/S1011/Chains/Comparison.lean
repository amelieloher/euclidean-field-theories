module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S1011.Chains.Uniform
import Phi44.Proofs.S1011.Chains.Difference
import Phi44.Proofs.S1011.Chains.Iteration
import Phi44.Proofs.S1011.Chains.Mixture
import Phi44.Proofs.S1011.Chains.Star
import Phi44.Proofs.S1011.Chains.Step
import Phi44.Proofs.S7b.Shift.LinkPrep
import Phi44.Proofs.S12.OneLink.Transport

/-! The two-chain comparison, assembling the one-step contraction and change of law
from paper lines 3490–3513. -/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

private theorem chains_step_energy_pair {K : AdmConstants} {b N N' m : ℕ}
    [NeZero b] [NeZero N] [NeZero N'] {ε : ℝ} (e : N = N')
    (H : TorusField N → ℝ) (hH : IsChainEnergy K b m N ε H) :
    IsMixture K b m N' ε (transportEnergy e H) ∧ ∀ φ, transportEnergy e H (-φ) = transportEnergy e H φ := by
  subst N'
  exact chains_energy_mixture hH

private theorem chains_step_deriv {N N' : ℕ} [NeZero N] [NeZero N'] {r a : ℝ} {d : ℕ}
    (e : N = N') (A B : TorusField N → ℝ) (h : DerivBound r d (fun φ => A φ - B φ) a) :
    DerivBound r d (fun φ => transportEnergy e A φ - transportEnergy e B φ) a := by
  subst N'
  exact h

private theorem chains_step_measurable {N N' : ℕ} {e : N = N'} {H : TorusField N → ℝ}
    (hH : Measurable (transportEnergy e H)) : Measurable H := by
  subst N'
  exact hH

/-- The comparison and one-step defect bounds of Lemma 11.1. -/
public theorem chains_pair_comparison_of
    (h1 : ConditionalLawBounds.Stmt) (h2 : TransferBounds.Stmt)
    (h4 : MixtureCoercivity.Stmt) (h5 : HelfferSjostrand.Covariance.Stmt)
    (h6 : HSInverse.ExistsUnique.Stmt) (h7 : TransferMatrix.ExistsUnique.Stmt)
    (h8 : ConditionalExpectation.Gradient.Stmt) (posterior : ObservationPosterior.Stmt) :
    ∀ᶠ _c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ᶠ Λ in atTop, ∀ᶠ _ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
    ∀ᶠ b in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ, ∀ [NeZero b], Odd b → ∀ CH : ℝ, 0 < CH →
    ∃ C > (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], Even Q → ∀ (M k n : ℕ) (hnM : n ≤ M)
      (HA HB : (i : ℕ) → TorusField (levelSide Q b M i) → ℝ) (a : ℕ → ℝ),
      IsChain b Q M k n HA → IsChain b Q M k n HB →
      (∀ i, k ≤ i → i < n → IsChainEnergy ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b i (levelSide Q b M i) ε₀ (HA i) ∧
        IsChainEnergy ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b i (levelSide Q b M i) ε₀ (HB i)) →
      (∀ i, k ≤ i → i ≤ n → ∀ x,
        (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HA i)) +
          ∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (HB i) ≤ ENNReal.ofReal CH) →
      (∀ i, k ≤ i → i < n → 0 ≤ a i ∧ DerivBound (ϱ' / 4) 1 (fun φ => HA i φ - HB i φ) (a i) ∧
        DerivBound (ϱ' / 4) 2 (fun φ => HA i φ - HB i φ) (a i)) →
      (∀ i, k ≤ i → i ≤ n → ∀ (F : TorusField (levelSide Q b M i) → ℝ) f, IsStarBound F f →
        Integrable F (gibbsLaw (HA i)) ∧ Integrable F (gibbsLaw (HB i)) ∧
        |(∫ φ, F φ ∂gibbsLaw (HA i)) - ∫ φ, F φ ∂gibbsLaw (HB i)| ≤
          C * (∑ j ∈ Finset.Ico i n, (1 / 2 : ℝ) ^ (j - i) * a j + (1 / 2 : ℝ) ^ (n - i)) * starSum f) ∧
      (∀ i, k ≤ i → ∀ hi : i < n, ∀ (F : TorusField (levelSide Q b M i) → ℝ) f, IsStarBound F f →
        (∀ φ', Integrable (toStep (hi.trans_le hnM) F) (conditionalLaw b (toStep (hi.trans_le hnM) (HB i)) φ')) ∧
        Integrable (condExp b (toStep (hi.trans_le hnM) (HB i)) (toStep (hi.trans_le hnM) F))
          (gibbsLaw (HA (i + 1))) ∧
        |(∫ φ, F φ ∂gibbsLaw (HA i)) -
            ∫ φ', condExp b (toStep (hi.trans_le hnM) (HB i)) (toStep (hi.trans_le hnM) F) φ' ∂gibbsLaw (HA (i + 1))| ≤
          C * a i * starSum f) := by
  have hCon := chains_contraction_of h1 h2 h4 h7 h8
  obtain ⟨α, hα, h4⟩ := h4
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  filter_upwards [hpos, h1, h2, h4, hCon] with c₀ hc₀ h1 h2 h4 hCon
  filter_upwards [h1, h2, h4, hCon] with ϱ h1 h2 h4 hCon
  filter_upwards [h1, h2, h4, hCon] with κ h1 h2 h4 hCon
  filter_upwards [h1, h2, h4, hCon] with δ h1 h2 h4 hCon
  filter_upwards [h1, h2, h4, hCon] with Λ h1 h2 h4 hCon
  filter_upwards [hpos, h1, h2, h4, hCon] with ζ hζ h1 h2 h4 hCon
  filter_upwards [hpos, h1, h2, h4, hCon] with ϱ' hϱ' h1 h2 h4 hCon
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨D, hD, h2⟩ := h2
  filter_upwards [h1, h2, h4, hCon, chains_block_threshold hc₀ hζ hC hD] with b h1 h2 h4 hCon hb
  filter_upwards [h1, h2, h4, hCon] with ε₀ h1 h2 h4 hCon
  intro θ hθ Λ' ς _ hOdd CH hCH
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  let α' := α * ((b : ℝ) ^ 2)⁻¹
  let D' := D * (b : ℝ) ^ 2
  let r := ϱ' / 4
  let q := c₀ / b
  let K := √(2 * Real.exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c₀))
  let Z := 2 * K ^ 2 * chainsCoarseMass (c₀ / 2) ^ 2 * (coerciveExpMass q * coerciveExpMass r ^ 2)
  let C' := max (2 * CH) (D' * CH * Z)
  have hc' : 0 < C' := (mul_pos two_pos hCH).trans_le (le_max_left _ _)
  refine ⟨C', hc', ?_⟩
  intro Q _ hQ M k n hnM HA HB a hA hB hEnergy hMom hDiff
  let A (i : ℕ) (hi : i < n) := toStep (hi.trans_le hnM) (HA i)
  let B (i : ℕ) (hi : i < n) := toStep (hi.trans_le hnM) (HB i)
  have hNeven (i) : Even (levelSide Q b M (i + 1)) := hQ.mul_right _
  have hAB (i) (hki : k ≤ i) (hi : i < n) :=
    And.intro
      (chains_step_energy_pair (levelSide_succ Q b M i (hi.trans_le hnM)) (HA i) (hEnergy i hki hi).1)
      (chains_step_energy_pair (levelSide_succ Q b M i (hi.trans_le hnM)) (HB i) (hEnergy i hki hi).2)
  have hSmooth (i) (hki : k ≤ i) (hi : i < n) :
      HasBoundedHigherDerivs (A i hi) ∧ HasBoundedHigherDerivs (B i hi) :=
    ⟨(h4 θ hθ Λ' ς hOdd _ (hNeven i) i _ (hAB i hki hi).1.1).1,
      (h4 θ hθ Λ' ς hOdd _ (hNeven i) i _ (hAB i hki hi).2.1).1⟩
  have hP (i) (hki : k ≤ i) (hi : i < n) (F : TorusField (levelSide Q b M i) → ℝ) f (hf : IsStarBound F f) :
      let F' := toStep (hi.trans_le hnM) F
      ((∀ p, Integrable F' (conditionalLaw b (A i hi) p)) ∧
        ∃ fA, IsStarBound (condExp b (A i hi) F') fA ∧ starSum fA ≤ starSum f / 2) ∧
      ((∀ p, Integrable F' (conditionalLaw b (B i hi) p)) ∧
        ∃ fB, IsStarBound (condExp b (B i hi) F') fB ∧ starSum fB ≤ starSum f / 2) := by
    obtain ⟨f', hf', hsum⟩ :=
      chains_transport_star (levelSide_succ Q b M i (hi.trans_le hnM)) hf
    let F' := toStep (hi.trans_le hnM) F
    have hh := hAB i hki hi
    have hPA := (hCon θ hθ Λ' ς hOdd _ (hNeven i) i _ hh.1.1 hh.1.2).2 F' f' hf'
    have hPB := (hCon θ hθ Λ' ς hOdd _ (hNeven i) i _ hh.2.1 hh.2.2).2 F' f' hf'
    rw [hsum] at hPA hPB
    exact And.intro hPA hPB
  have hErr (i) (hki : k ≤ i) (hi : i < n) (F : TorusField (levelSide Q b M i) → ℝ) f
      (hf : IsStarBound F f) :
      (∀ φ', Integrable (toStep (hi.trans_le hnM) F) (conditionalLaw b (B i hi) φ')) ∧
      Integrable (condExp b (B i hi) (toStep (hi.trans_le hnM) F)) (gibbsLaw (HA (i + 1))) ∧
      |(∫ φ, F φ ∂gibbsLaw (HA i)) -
        ∫ p, condExp b (B i hi) (toStep (hi.trans_le hnM) F) p ∂gibbsLaw (HA (i + 1))| ≤
        C' * a i * starSum f := by
    let N := levelSide Q b M (i + 1)
    let e := levelSide_succ Q b M i (hi.trans_le hnM)
    let F' := toStep (hi.trans_le hnM) F
    obtain ⟨f', hf', hsum⟩ := chains_transport_star e hf
    obtain ⟨⟨_, fA, hfA, _⟩, hiB, fB, hfB, _⟩ := hP i hki hi F f hf
    have hMomA (j) (hkj : k ≤ j) (hjn : j ≤ n) (x) :=
      le_self_add.trans (hMom j hkj hjn x)
    have := (hA.hasGibbsDensity i hki hi.le).isProbabilityMeasure
    have := (hA.hasGibbsDensity (i + 1) (hki.trans (Nat.le_succ _)) hi).isProbabilityMeasure
    have hM' := hMomA (i + 1) (hki.trans (Nat.le_succ _)) hi
    have hFA := (chains_star_integral (hMomA i hki hi.le) hf).1
    have hPA := (chains_star_integral hM' hfA).1
    have hPB := (chains_star_integral hM' hfB).1
    refine ⟨hiB, hPB, ?_⟩
    rw [chains_tower posterior hA hki hi F (chains_step_measurable (e := e)
      (hSmooth i hki hi).1.contDiff.continuous.measurable) hf.1.continuous.measurable
      hFA hfA.1.continuous.measurable]
    let V (s : ℝ) (φ : TorusField (b * N)) := s * A i hi φ + (1 - s) * B i hi φ
    have hv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
      chains_mixture_interpolate (hAB i hki hi).1.1 (hAB i hki hi).2.1
        (hAB i hki hi).1.2 (hAB i hki hi).2.2 hs
    have hMix (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
      h4 θ hθ Λ' ς hOdd N (hNeven i) i (V s) (hv s hs).1
    have hBound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
      h1 θ hθ Λ' ς hOdd N (hNeven i) i (V s) (hv s hs).1
    have hTr (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
      h2 θ hθ Λ' ς hOdd N (hNeven i) i (V s) (hv s hs).1
    have hStat s hs := oneLink_fderiv_even ((hMix s hs).1.contDiff.differentiable (by simp)) (hv s hs).2
    have hG : ContDiff ℝ 1 (fun φ => A i hi φ - B i hi φ) :=
      ((hSmooth i hki hi).1.contDiff.sub (hSmooth i hki hi).2.contDiff).of_le (by simp)
    have ha := (hDiff i hki hi).1
    have hNative := chains_condExp_change h5 h6 hf' ha hc₀ hC
      (show 0 ≤ D' by dsimp [D']; positivity) (show 0 < r by dsimp [r]; positivity)
      (show 0 < q by dsimp [q]; positivity) (show 0 < α' by dsimp [α']; positivity) hCH.le
      hG (chains_step_deriv e (HA i) (HB i) (hDiff i hki hi).2.1) hb.1
      (fun s hs => (hMix s hs).1)
      (fun s hs => shift_mixture_hessianGE hα hc₀.le hζ.le (hMix s hs).1 (hMix s hs).2)
      (fun s hs p => ⟨(hBound s hs p).1, (hBound s hs p).2.2.1⟩)
      (fun s hs p => (hBound s hs p).2.2.2.2.2 (hStat s hs))
      (fun s hs p => (hBound s hs p).2.2.2.2.1)
      (fun s hs p S u hS hu => (hTr s hs p).2.2 1 (Or.inl rfl) 2 (by norm_num) S u hS hS hu)
      (gibbsLaw (HA (i + 1))) hM' hPA hPB
    change _ ≤ (D' * CH * Z) * a i * starSum f' at hNative
    rw [hsum] at hNative
    exact hNative.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hf.2.1 x z))
  refine ⟨chains_iterate posterior hA hB a (le_max_left _ _) hCH.le
    (fun i hki hi => (hDiff i hki hi).1) ?_ hMom ?_ (fun i hki hi F f hf => (hErr i hki hi F f hf).2.2),
    hErr⟩
  · intro i hki hi
    let e := levelSide_succ Q b M i (hi.trans_le hnM)
    exact ⟨chains_step_measurable (e := e) (hSmooth i hki hi).1.contDiff.continuous.measurable,
      chains_step_measurable (e := e) (hSmooth i hki hi).2.contDiff.continuous.measurable⟩
  · intro i hki hi F f hf
    exact ⟨(hP i hki hi F f hf).1.2.imp fun _ h => h.1, (hP i hki hi F f hf).2.2⟩

end Phi44.Proofs
