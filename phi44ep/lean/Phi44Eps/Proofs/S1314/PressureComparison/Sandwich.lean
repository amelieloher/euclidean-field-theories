module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.RiemannSums.Singular
import Phi44Eps.Proofs.S1314.LeeYang.Main
import Phi44Eps.Proofs.S1314.PressureComparison.Momentum
import Phi44Eps.Proofs.S1314.PressureComparison.Torus
import Phi44Eps.Proofs.S1314.UniformField.TorusPressure
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The pressures with and without cutoff on `ℤ³`

Paper `paper/phi44eps.tex`, lines 4752–4785: the bounds of `Torus.lean` as the side of the torus tends to infinity. For the upper bound the sides are even. The term of the momentum `0` vanishes in the
limit at fixed `h > 0`, and the sum over the other momenta converges to an integral that is at most `C d_R R^{α-3} = C d₁ R⁻³`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PressureComparison

/-- The even sides. -/
private def evenSide (i : ℕ) : ℕ+ := ⟨2 * (i + 1), by omega⟩

private theorem tendsto_evenSide : Tendsto evenSide atTop atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_atTop (k : ℕ)).mono fun i hi => by
    have h : (k : ℕ) ≤ 2 * (i + 1) := by omega
    exact h

private theorem cutKernelTop_ofReal (ε : ℝ) {R : ℝ} (hR : 0 < R) : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by
  simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]

private theorem cutKernelTop_top (ε : ℝ) : cutKernelTop ε ⊤ = 0 := by simp [cutKernelTop]

/-- The first inequality of e.magn.sandwich, in the units of the lattice (line 4757). -/
theorem pressure_lower {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam R : ℝ} (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 < h') :
    pressure ε g lam (cutKernel ε R) h' + cutMass ε R / 2 * magnetisation ε g lam (cutKernel ε R) h' ^ 2 + (h - h') * magnetisation ε g lam (cutKernel ε R) h' ≤
      pressure ε g lam 0 h := by
  have hR' := ENNReal.ofReal_pos.2 hR
  have hp := Phi44Eps.Proofs.torusPressure ε hε.1 hε.2 g lam hgb _ hR' h' hh'.le
  have hp0 := Phi44Eps.Proofs.torusPressure ε hε.1 hε.2 g lam hgb ⊤ ENNReal.zero_lt_top h hh
  have hm := ((magnetisationDerivative ε hε.1 hε.2 g lam hgb _ hR').2.2 h' hh').2
  rw [cutKernelTop_ofReal ε hR] at hp hm
  rw [cutKernelTop_top] at hp0
  exact le_of_tendsto_of_tendsto' ((hp.add ((hm.pow 2).const_mul _)).add (hm.const_mul _)) hp0 fun N => torus_lower hε hgb hR h h'

/-- The second inequality of e.magn.sandwich, in the units of the lattice (line 4781). -/
theorem exists_pressure_upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → ∀ h h' : ℝ, 0 < h → 0 ≤ h' →
    pressure ε g lam 0 h ≤ pressure ε g lam (cutKernel ε R) h' + cutMass ε R / 2 * magnetisation ε g lam 0 h ^ 2 + (h - h') * magnetisation ε g lam 0 h + C / R ^ 3 := by
  obtain ⟨C, hC, H⟩ := exists_momentum_integral_le
  obtain ⟨m, hm0, _, _, hG⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨C / m / 2, by positivity, fun ε hε g lam R hgb hR h h' hh hh' => ?_⟩
  have hR' := ENNReal.ofReal_pos.2 hR
  have hp := (Phi44Eps.Proofs.torusPressure ε hε.1 hε.2 g lam hgb _ hR' h' hh').comp tendsto_evenSide
  have hp0 := (Phi44Eps.Proofs.torusPressure ε hε.1 hε.2 g lam hgb ⊤ ENNReal.zero_lt_top h hh.le).comp tendsto_evenSide
  have hm := ((magnetisationDerivative ε hε.1 hε.2 g lam hgb ⊤ ENNReal.zero_lt_top).2.2 h hh).2.comp tendsto_evenSide
  rw [cutKernelTop_ofReal ε hR] at hp
  rw [cutKernelTop_top] at hp0 hm
  have hside : Tendsto (fun i => ((evenSide i : ℕ+) : ℕ)) atTop atTop := tendsto_PNat_val_atTop_atTop.comp tendsto_evenSide
  -- the sum over the momenta
  have hs := singularRiemannSum ε hε.1 (hε.2.trans_lt (by norm_num)) (fun p => Real.exp (-R ^ 2 * lapSymbol p))
    (Real.continuous_exp.comp (continuous_const.mul Fourier.continuous_lapSymbol)) (fun p z => by simp only [Fourier.lapSymbol_add_period]) (fun i => ((evenSide i : ℕ+) : ℕ)) hside
  -- the momentum zero
  have hz : Tendsto (fun i => (((evenSide i : ℕ+) : ℕ) : ℝ)⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hside).pow 3
  have hlim := le_of_tendsto_of_tendsto' hp0 (((hp.add ((hm.pow 2).const_mul (cutMass ε R / 2))).add (hm.const_mul (h - h'))).add
    (((hs.const_mul (cutMass ε R)).add (hz.mul ((hm.div_const h).const_mul (cutMass ε R)))).div_const 2)) fun i =>
      torus_upper hε hgb (N := ((evenSide i : ℕ+) : ℕ)) (even_two_mul (i + 1)) hR hh h'
  refine hlim.trans ((add_le_add_iff_left _).2 ?_)
  rw [zero_mul, add_zero]
  have hΓ := (hG (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [hε.1, hε.2])).1
  have hd : cutMass ε R ≤ R ^ (-alphaExp ε) / m := by
    unfold cutMass
    gcongr
  have hd0 : 0 ≤ cutMass ε R := div_nonneg (Real.rpow_nonneg hR.le _) (hm0.le.trans hΓ)
  have e : R ^ (-alphaExp ε) * R ^ (alphaExp ε - 3) = (R ^ 3)⁻¹ := by
    rw [← Real.rpow_add hR, ← Real.rpow_natCast, ← Real.rpow_neg hR.le]
    congr 1
    push_cast
    ring
  calc _ ≤ cutMass ε R * (C * R ^ (alphaExp ε - 3)) / 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (H ε hε R hR) hd0) zero_le_two
    _ ≤ R ^ (-alphaExp ε) / m * (C * R ^ (alphaExp ε - 3)) / 2 := by gcongr
    _ = C / m / 2 * (R ^ (-alphaExp ε) * R ^ (alphaExp ε - 3)) := by ring
    _ = C / m / 2 / R ^ 3 := by rw [e, div_eq_mul_inv _ (R ^ 3)]

end Phi44Eps.Proofs.PressureComparison
