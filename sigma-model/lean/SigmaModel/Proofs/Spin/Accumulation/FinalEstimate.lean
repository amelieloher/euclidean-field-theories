module

public import SigmaModel.Proofs.Spin.Accumulation.RunTelescope
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms

/-! Combining the scalar telescope with the terminal and covariance bounds,
L3749–L3783. -/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory SpinPredictionBounds

noncomputable section

theorem telescope_combine {x y z w a b c : ℝ} (hy : 0 ≤ y)
    (h₁ : |x-y-z| ≤ a) (h₂ : y ≤ b) (h₃ : |z-w| ≤ c) :
    |x-w| ≤ a+b+c := by
  rw [show x-w = (x-y-z)+y+(z-w) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h₁ (by rwa [abs_of_nonneg hy]))) h₃)

theorem array_integrable {n R : ℕ} [NeZero R] (β : ℝ) (u : Lattice →₀ ℝ)
    (hμ : IsProbabilityMeasure (torusLaw β R R n)) :
    Integrable (fun q => ‖spinVarianceVector (Periods.square R R) u q‖^2)
      (torusLaw β R R n) := by
  let := hμ
  have hcont : Continuous (fun q : Config (Site R R) n =>
      ‖spinVarianceVector (Periods.square R R) u q‖^2) := by
    unfold spinVarianceVector Finsupp.sum
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem finish_estimate {n L j m t : ℕ} [NeZero L] [NeZero t] {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {β M₀ M A : ℝ} {d : ℕ} {C : ℕ → Lattice → Lattice → ℝ}
    {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hA : 0 ≤ A)
    (s : PrefixScales n L j m b B β M₀)
    (D : SpinPredictionData n 1 g b 0) (u : Lattice →₀ ℝ)
    (ht : SpinPredictionTests C B m A d D)
    (hu : u.support ⊆ spinDescendants (L^j) 0 none)
    (X : TorusChain) (hX : X = rectChain (towerSide L t m) (towerSide L t m))
    (hcomp : X.IsCompatible g m)
    (hr : ∀ i < m, (g i).IsRegular Ag ∧ 0 < b i)
    (hmom : SpinPredictionMoments C B m β 2 M A X D)
    (hw : ∀ i ≤ m, ∀ x, |D.amplitude i x/spinAmplitude n 1 β (B j)| ≤ 2*baseline n B j i)
    (Ce Ct Cv : ℝ) (hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct)
    (hs : (∑ i ∈ Finset.range m, baseline n B j i^2*(b i)^(-M)) ≤ Ce/(B j)^2)
    (hterm : levelEnergy D X β u (spinAmplitude n 1 β (B j)) m ≤ Ct*mass u^2/(B j)^2)
    (hcov : |∑ i ∈ Finset.range m, weightedCov D X β u (spinAmplitude n 1 β (B j)) i -
      ((n:ℝ)-1)/B j*∑ i ∈ Finset.range m, spinQuadratic
        (spinPeriodCov (X.per 0) g C i) u| ≤ Cv*spinArraySizeSq L j u/(B j)^2) :
    let R := L^m*t
    let μ := torusLaw β R R n
    let v := fun q => ‖spinVarianceVector (Periods.square R R) u q‖^2
    Integrable v μ ∧
      |(spinAmplitude n 1 β (B j))⁻¹^2*(∫ q, v q ∂μ)-
        ((n:ℝ)-1)/B j*∑ i ∈ Finset.range m, spinQuadratic
          (spinPeriodCov (Periods.square R R) g C i) u| ≤
      (8*A^2*Ce+Ct+Cv)*spinArraySizeSq L j u/(B j)^2 := by
  intro R μ v
  let w := spinAmplitude n 1 β (B j)
  have hμ : IsProbabilityMeasure (X.locMarginal (n := n) g b β 0) :=
    (LocHistoryMarginals.proof n hn g Ag b β m X hcomp hr).2
      ⟨0,by omega⟩ |>.2.2.1
  subst X
  let X := rectChain (towerSide L t m) (towerSide L t m)
  have hzero : X.locMarginal (n := n) g b β 0 = μ :=
    MobMeanProof.locMarginal_zero_rect (by omega) g b β
  have hμ' : IsProbabilityMeasure μ := hzero ▸ hμ
  refine ⟨array_integrable β u hμ',?_⟩
  have hTel := full_telescope hn hL hA s hcomp hr ht hmom w hw u
  have hTel' := hTel.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hm := mass_sq L j u hu
  have hTel'' : |levelEnergy D X β u w 0-levelEnergy D X β u w m-
      ∑ i ∈ Finset.range m, weightedCov D X β u w i| ≤
      (8*A^2*Ce)*spinArraySizeSq L j u/(B j)^2 := by
    refine hTel'.trans ?_
    have h := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ 8*A^2*Ce/(B j)^2 by positivity)
    convert h using 1 <;> ring
  have hterm' := hterm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm hCt) (sq_nonneg (B j)))
  have hnon : 0 ≤ levelEnergy D X β u w m :=
    integral_nonneg (fun _ => sq_nonneg _)
  have h := telescope_combine hnon hTel'' hterm' hcov
  rw [initial_energy ht u w,hzero] at h
  exact h.trans_eq (by ring)

end

end SigmaModel.SpinAccumulation
