module

public import KPZ.Statements.SHF.FreeEnergy
public import KPZ.Defs.Strong.Units
import KPZ.Proofs.SHF.FreeEnergy.Mollified.Rate
import KPZ.Proofs.SHF.FreeEnergy.Mollified.Transform
import KPZ.Proofs.SHF.FreeEnergy.Mollified.Bound
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Velocity
import Mathlib.Analysis.PSeries

/-!
# Theorem 6.3 of the SHF paper (Free energy of the mollified equation)

Source: `paper-shf/sections/06-fluctuations.tex:222-268` (Theorem 6.3 `t.moll` and its proof).

* `mollifiedFreeEnergy`: parts (a), (b) and (d) (`MollifiedFreeEnergy.Stmt`);
* `mollifiedFreeEnergy_partAsymptotics_of`: part (c) along sequences
  (`MollifiedFreeEnergy.partAsymptotics.Stmt`), from the first half of (e.D.exchange) along
  sequences (`TheoremD.partExchange.Stmt`), which is not proved here.

Proof: by Step 1 (`MollifiedEnds.variable_eq_gainOf`) each variable is, at every sample point, the
gain `G^{[0,S]}_{0,S}[μ]` of the equation in units of `R_* = ε e^{2π/v}` for a regular white noise
on the plane, `S = T/R_*²`; Steps 2-5 give (e.E.goal) (`MollifiedEnds.core_bound`); the free
energy and the growth size do not depend on the noise (`Strong.velocity_congr`,
`Strong.twoEndedGrowthSize_congr`). Theorem A of paper 2 gives `A_v(S) ≤ C S^{1/2-δ}`
(`MollifiedEnds.growth_bound`), hence `‖P_T/T - ε^{-2}p_ρ‖_p ≤ K T^{-(1/2+δ)}`
(`MollifiedEnds.rate`), the convergence in every `L^p`, and (with `p = 2`, summable along the
integers) the almost sure convergence along the integers. Part (b) is Theorem 1.3 of paper 2
(`Strong.negativeVelocity`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF

namespace MollifiedEnds

variable {η : Mollifier} {Ω : Type} [MeasurableSpace Ω]

/-- The cutoff of the reference equation is that of the units of `R_*`. -/
theorem refCutoff_eq (v : ℝ) : refCutoff v = Strong.starCutoff v := rfl

/-- Theorem 6.3(a), (d): convergence in `L^p`. -/
theorem lp_tendsto {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v) (i : Fin 3) {p : ℝ}
    (hp : 1 ≤ p) :
    Tendsto (fun T => eLpNorm (fun ω => freeEnergyVariable i η ε v ξ T ω / T -
        (ε ^ 2)⁻¹ * (velocity η (Strong.starCutoff v) v P ξ * Real.exp (-(4 * Real.pi / v))))
      (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  obtain ⟨K, δ, T₀, -, hδ, -, hb⟩ := rate (η := η) hξ hε hv i hp
  have hlim : Tendsto (fun T : ℝ => ENNReal.ofReal (K * T ^ (-(1 / 2 + δ)))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 / 2 + δ)).const_mul K
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (eventually_atTop.2 ⟨T₀, hb⟩)

/-- `(K T^{-(1/2+δ)})² = K² (T^{1+2δ})⁻¹`. -/
theorem sq_rate {K δ T : ℝ} (hT : 0 < T) :
    (K * T ^ (-(1 / 2 + δ))) ^ (2 : ℝ) = K ^ 2 * (T ^ (1 + 2 * δ))⁻¹ := by
  rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT.le,
    ← Real.rpow_neg hT.le]
  congr 2
  push_cast
  ring

/-- Theorem 6.3(a), (d): almost sure convergence along the integers. -/
theorem ae_tendsto {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v) (i : Fin 3) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => freeEnergyVariable i η ε v ξ n ω / n) atTop
      (𝓝 ((ε ^ 2)⁻¹ *
        (velocity η (Strong.starCutoff v) v P ξ * Real.exp (-(4 * Real.pi / v))))) := by
  set L := (ε ^ 2)⁻¹ * (velocity η (Strong.starCutoff v) v P ξ * Real.exp (-(4 * Real.pi / v)))
  obtain ⟨K, δ, T₀, hK, hδ, hT₀, hb⟩ := rate (η := η) hξ hε hv i (p := 2) (by norm_num)
  set N := ⌈T₀⌉₊
  have hN : ∀ n : ℕ, T₀ ≤ ((n + N : ℕ) : ℝ) := fun n => by
    have := Nat.le_ceil T₀
    push_cast
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hpos : ∀ n : ℕ, 0 < ((n + N : ℕ) : ℝ) := fun n => by linarith [hN n]
  set Y : ℕ → Ω → ℝ := fun n ω =>
    freeEnergyVariable i η ε v ξ ((n + N : ℕ) : ℝ) ω / ((n + N : ℕ) : ℝ) - L
  have hm : ∀ n, AEMeasurable (Y n) P := fun n =>
    (((measurable_freeEnergyVariable hξ hε hv (hpos n) i).div_const _).sub_const _).aemeasurable
  set f : ℕ → ℝ := fun n => K ^ 2 * ((((n + N : ℕ) : ℝ)) ^ (1 + 2 * δ))⁻¹
  have hf : Summable f := by
    refine Summable.mul_left _ ?_
    exact (summable_nat_add_iff (f := fun n : ℕ => (((n : ℕ) : ℝ) ^ (1 + 2 * δ))⁻¹) N).2
      (Real.summable_nat_rpow_inv.2 (by linarith))
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    have := hpos n
    positivity
  have hs : ∑' n, eLpNorm (Y n) (ENNReal.ofReal 2) P ^ (2 : ℝ) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, f n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hf0 hf]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have h := hb _ (hN n)
    calc eLpNorm (Y n) (ENNReal.ofReal 2) P ^ (2 : ℝ)
        ≤ ENNReal.ofReal (K * ((n + N : ℕ) : ℝ) ^ (-(1 / 2 + δ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal (f n) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by have := hpos n; positivity) (by norm_num),
            sq_rate (hpos n)]
  filter_upwards [ae_tendsto_of_tsum hm hs] with ω hω
  have h := hω.add_const L
  simp only [zero_add, Y, sub_add_cancel] at h
  exact (tendsto_add_atTop_iff_nat (f := fun n : ℕ => freeEnergyVariable i η ε v ξ n ω / n) N).1 h

end MollifiedEnds

open MollifiedEnds in
/-- **Theorem 6.3(a), (b), (d) (Free energy of the mollified equation).** -/
theorem mollifiedFreeEnergy : MollifiedFreeEnergy.Stmt := by
  refine ⟨fun η v ε hv hε Ω _ P _ ξ hξ => ?_, ?_⟩
  · simp only [refCutoff_eq]
    exact fun i => ⟨fun p hp => lp_tendsto hξ hε hv i hp, ae_tendsto hξ hε hv i⟩
  intro η V hV
  obtain ⟨δ, CA, hδ, -, hCA, hG⟩ := growth_bound η hV
  obtain ⟨Cn, c, hCn, hc, hN⟩ := Strong.NegativeVelocity.proof η V hV
  refine ⟨max CA Cn, c, δ, lt_of_lt_of_le hCn (le_max_right _ _), hc, hδ,
    fun p => coreConst η V (max p 1), fun p => coreConst_pos η (le_max_right _ _), ?_⟩
  intro v hv hvV Ω _ P _ ξ hξ pρ A
  simp only [pρ, A, refCutoff_eq]
  have hE : 0 < Real.exp (-(4 * Real.pi / v)) := Real.exp_pos _
  obtain ⟨-, hlo, hup⟩ := hN Ω P ξ hξ.toIsWhiteNoise v hv hvV
  refine ⟨fun i T p hT hp => ?_, fun S hS => ?_, ?_, ?_⟩
  · have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
    obtain ⟨ξ', b, hξ', he⟩ := variable_eq_gainOf (η := η) hξ one_pos hv hT0 i
    have hSeq : T / (1 * Real.exp (2 * Real.pi / v)) ^ 2 = T * Real.exp (-(4 * Real.pi / v)) := by
      rw [one_mul, Real.exp_neg, sq, ← Real.exp_add, div_eq_mul_inv]
      congr 3
      ring
    rw [hSeq] at he
    set S := T * Real.exp (-(4 * Real.pi / v))
    have hS : 2 ≤ S := by
      have h4 : Real.exp (4 * Real.pi / v) * Real.exp (-(4 * Real.pi / v)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have := mul_le_mul_of_nonneg_right hT hE.le
      rw [mul_assoc, h4, mul_one] at this
      exact this
    have hcore := core_bound (η := η) hV hp hv hvV hξ' hS b
    have hd : 0 < Strong.starCutoff v := Real.exp_pos _
    rw [Strong.velocity_congr hd hv.le hξ'.toIsWhiteNoise hξ.toIsWhiteNoise,
      Strong.twoEndedGrowthSize_congr hd hv.le hξ'.toIsWhiteNoise hξ.toIsWhiteNoise hS] at hcore
    rw [max_eq_left hp]
    convert hcore using 3 with ω
    rw [he ω, mul_assoc, mul_comm (Real.exp _) T]
  · exact (hG Ω P ξ hξ.toIsWhiteNoise v hv hvV S (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  · exact mul_le_mul_of_nonneg_right (by linarith [le_max_right CA Cn]) hE.le
  · exact mul_le_mul_of_nonneg_right hup hE.le

/-- **Theorem 6.3(c) along sequences**, from (e.D.exchange) along sequences:
`p_ρ(v_k) e^{4π/v_k} = γ(v_k) → γ₀ e^{-c_ρ}`. -/
theorem mollifiedFreeEnergy_partAsymptotics_of (h : TheoremD.partExchange.Stmt) :
    MollifiedFreeEnergy.partAsymptotics.Stmt := by
  intro η v hv hv0 N Ω _ P _ Z₀ hZ hF
  obtain ⟨h1, -⟩ := h η v hv hv0 N Ω P Z₀ hZ hF
  refine h1.congr fun k => ?_
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end KPZ.SHF
