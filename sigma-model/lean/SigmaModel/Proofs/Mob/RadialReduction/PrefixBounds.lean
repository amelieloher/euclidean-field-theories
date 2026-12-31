module

public import SigmaModel.Proofs.Mob.RadialReduction.MeanControl
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceScale

/-! L5188–L5191. Length and reference error budgets on the prefix. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

theorem prefix_length_budget {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}
    {n D : ℕ} (X : TorusChain) (y : Lattice) (q : Ω → Config (X.Grp 0) n)
    {Z b bstar C : ℝ} (hb : 0 < b) (hb₀ : 0 < bstar) (hcomp : bstar/2 ≤ b)
    (hC : 0 ≤ C)
    (h : SpinLpLe μ p (fun ω => ‖spinMeanHarmonic 1 0 D Z X y none (q ω)‖-1)
      (C*spinNoise b^2)) :
    eLpNorm (fun ω => ‖spinMeanVector 0 D Z X y none (q ω)‖-1) (p:ℝ≥0∞) μ ≤
      ENNReal.ofReal (2*C/bstar) := by
  have hsmall : C*spinNoise b^2 ≤ 2*C/bstar := by
    rw [SpinPredictionBounds.noise_sq hb]
    calc
      _ ≤ C*(bstar/2)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) hcomp) hC
      _ = _ := by field_simp
  simpa only [degree_one_mean_norm] using h.2.trans (ENNReal.ofReal_le_ofReal hsmall)

/-- The reference estimate yields the desired inverse power, including the zero-depth case. -/
theorem prefix_reference_budget {n L i l j : ℕ} (hL : 2 ≤ L) (hli : l ≤ i)
    {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C₀ : ℕ → Lattice → Lattice → ℝ} {A' : ℝ} {K : ℕ}
    (T : SpinPredictionData n 1 g b 0) (hT : SpinPredictionTests C₀ B j A' K T)
    {M acc bstar C Z : ℝ} (hb : 1 ≤ bstar) (hB : bstar ≤ B l)
    (hM : 0 ≤ M+3) (hacc : M+3 ≤ acc) (hC : 0 ≤ C)
    (hpow : l = 0 ∨ bstar^(M+3) ≤ (L:ℝ)^(i-l))
    (X : TorusChain) (μ : Measure (X.LocHistory i n)) (p : ℝ≥0) (y : Lattice)
    (h : eLpNorm (fun q : X.LocHistory i n => spinMeanVector 0 (L^i) Z X y none (q 0) -
      (Z⁻¹ • spinCellMean (L^i) y none (fun x => T.amplitude l x •
        WithLp.toLp 2 fun a : Fin n => T.eval (X.per l) l x (q ⟨l,by omega⟩) (fun _ => a))))
      (p:ℝ≥0∞) μ ≤ ENNReal.ofReal (C*((Real.sqrt (B l))⁻¹/(L:ℝ)^(i-l)+(B l)^(-acc)))) :
    eLpNorm (fun q : X.LocHistory i n => spinMeanVector 0 (L^i) Z X y none (q 0) -
      referenceMean (D := L^i) T Z X y hli q) (p:ℝ≥0∞) μ ≤
        ENNReal.ofReal (2*C*bstar^(-M-3)) := by
  have hread (v : Tensor n 1) : readVector v = WithLp.toLp 2 (fun a : Fin n => v (fun _ => a)) := by
    ext a
    simp
  rcases hpow with hlzero | hpow
  · subst l
    have hz : (fun q : X.LocHistory i n => spinMeanVector 0 (L^i) Z X y none (q 0) -
        referenceMean (D := L^i) T Z X y hli q) = 0 := by
      funext q
      simp only [Pi.zero_apply,sub_eq_zero,referenceMean,hread]
      exact reference_at_zero T hT Z y (q 0)
    rw [hz,eLpNorm_zero]
    exact bot_le
  · have hs := reference_depth_error hL hb hB hM hacc hpow
    have hs' : C*((Real.sqrt (B l))⁻¹/(L:ℝ)^(i-l)+(B l)^(-acc)) ≤ 2*C*bstar^(-M-3) := by
      convert mul_le_mul_of_nonneg_left hs hC using 1
      rw [show -(M+3) = -M-3 by ring]
      ring
    simpa only [referenceMean,hread] using h.trans (ENNReal.ofReal_le_ofReal hs')

end SigmaModel.MobRadialReduction
