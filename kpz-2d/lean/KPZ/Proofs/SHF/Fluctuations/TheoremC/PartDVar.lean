module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartsAB
public import KPZ.Proofs.SHF.Fluctuations.TheoremC.FixedCenter
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartDBound
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartC
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Translate
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.KernelLimit.All

/-!
# Theorem C(d) of the SHF paper: the moments and the variance, for a reference limit point

Source: `paper-shf/sections/06-fluctuations.tex:37-72` (proof of Theorem C(d)), in the units of
the reference limit point: `G = G^{*,bT}_{0,T}(0,0)`, `s = bT - 1`, `T' = T - 2s`, `A = A_*(T')`.

* "By Proposition 2.4(iii), `c(b) A_*(T) ≤ A ≤ C A_*(T)`" (`size_compare`).
* (e.fixed.mean): `‖G - γ_*(1-2b)T‖_p ≤ C(p,b) A_*(T)` and `E[G] ≤ γ_*T' + C(b) A`
  (`fixed_lp`, from `lp_bound`, and `integral_le_of_eLpNorm_one`); "In particular
  `1 + Var[G]^{1/2} ≤ C(b) A_*(T)`" (`fixed_upper`, `variance_le_of_eLpNorm_two`).
* "For the variance from below ... `G ≥ G^*_{s,T-s}(0,0) - 2 log T - C` ... `z = C(b) + 3` ...
  `G^*_{s,T-s}(0,0) ≥ γ_*T' + zA` with probability at least `e^{-C(1+z)²}` ...
  `2 log T + C ≤ 2A` for `T ≥ T_1(b)`. Then `G - E[G] ≥ A` with a probability that is bounded
  below ..., and `Var[G] ≥ c(b) A² ≥ c(b) A_*(T)²`" (`fixed_lower`, with Chebyshev's inequality
  in `mul_sq_le_variance`). The condition on `T` is the hypothesis
  `2 log T + C₀ ≤ 2C⁻¹((1-2b)T)^δ`, which gives `2 log T + C₀ ≤ 2A` by (iii) at the times
  `1 ≤ T'`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier}

/-- `Var[f] ≤ K²` from `‖f - a‖₂ ≤ K`. -/
theorem variance_le_of_eLpNorm_two {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {a K : ℝ}
    (hK : 0 ≤ K) (h : eLpNorm (fun ω => f ω - a) (ENNReal.ofReal 2) P ≤ ENNReal.ofReal K) :
    variance f P ≤ K ^ 2 := by
  have hm : AEStronglyMeasurable (fun ω => f ω - a) P := hf.sub aestronglyMeasurable_const
  rw [← variance_sub_const hf a]
  refine (variance_le_expectation_sq hm).trans ?_
  have h2 := (eLpNorm_le_iff hm one_le_two).1 h
  rw [ENNReal.ofReal_rpow_of_nonneg hK zero_le_two, Real.rpow_two] at h2
  have h3 : ∀ ω, ENNReal.ofReal (|f ω - a| ^ (2 : ℝ)) =
      ENNReal.ofReal (((fun ω => f ω - a) ^ 2) ω) := fun ω => by
    rw [Real.rpow_two, sq_abs]
    rfl
  simp_rw [h3] at h2
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => by simp only [Pi.pow_apply, Pi.zero_apply]; exact sq_nonneg _)
    (hm.pow 2)]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg K) h2

/-- `E[f] ≤ a + K` from `‖f - a‖₁ ≤ K`. -/
theorem integral_le_of_eLpNorm_one {f : Ω → ℝ} (hf : Integrable f P)
    {a K : ℝ} (hK : 0 ≤ K) (h : eLpNorm (fun ω => f ω - a) 1 P ≤ ENNReal.ofReal K) :
    ∫ ω, f ω ∂P ≤ a + K := by
  have hm : AEStronglyMeasurable (fun ω => f ω - a) P := hf.1.sub aestronglyMeasurable_const
  have h1 : ∫ ω, (f ω - a) ∂P = ∫ ω, f ω ∂P - a := by
    rw [integral_sub hf (integrable_const a)]
    simp
  have h2 : ∫ ω, (f ω - a) ∂P ≤ ∫ ω, ‖f ω - a‖ ∂P :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _))
  rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm] at h2
  have h3 := ENNReal.toReal_le_of_le_ofReal hK h
  linarith

/-- **Chebyshev**: if `X ≥ E[X] + a` on an event of probability at least `e`, then
`e a² ≤ Var[X]`. -/
theorem mul_sq_le_variance {X : Ω → ℝ} (hX : MemLp X 2 P) {E : Set Ω} {e a : ℝ} (ha : 0 < a)
    (hE : ENNReal.ofReal e ≤ P E) (hEX : ∀ᵐ ω ∂P, ω ∈ E → ∫ ω', X ω' ∂P + a ≤ X ω) :
    e * a ^ 2 ≤ variance X P := by
  have h1 : P E ≤ P {ω | a ≤ |X ω - ∫ ω', X ω' ∂P|} := by
    refine measure_mono_ae (hEX.mono fun ω h hω => ?_)
    have := h hω
    show a ≤ |X ω - ∫ ω', X ω' ∂P|
    exact (by linarith : a ≤ X ω - ∫ ω', X ω' ∂P).trans (le_abs_self _)
  have h2 := (hE.trans h1).trans (meas_ge_le_variance_div_sq hX ha)
  rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg (variance_nonneg _ _) (sq_nonneg a))] at h2
  rwa [le_div_iff₀ (by positivity)] at h2

omit [IsProbabilityMeasure P] in
/-- **Proposition 2.4(iii) at the times `S ≤ T ≤ KS`.** -/
theorem size_compare {Z₀ : Flow Ω} {δ C : ℝ} (hg : GrowthBound P Z₀ δ C) (hC : 0 < C)
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4) {S T K : ℝ} (hS : 1 ≤ S) (hST : S ≤ T) (hK : T ≤ K * S) :
    flowSize P Z₀ 1 S ≤ C * flowSize P Z₀ 1 T ∧
      flowSize P Z₀ 1 T ≤ C * K * flowSize P Z₀ 1 S := by
  obtain ⟨h1, h2⟩ := hg S T hS hST
  have hAS : 0 < flowSize P Z₀ 1 S := by linarith [Transfer.one_le_flowSize P Z₀ 1 S]
  have hS0 : 0 < S := by linarith
  have hTS : 1 ≤ T / S := (one_le_div hS0).2 hST
  constructor
  · have h3 : C⁻¹ ≤ flowSize P Z₀ 1 T / flowSize P Z₀ 1 S :=
      le_trans (le_mul_of_one_le_right (inv_nonneg.2 hC.le) (Real.one_le_rpow hTS hδ.le)) h1
    rw [le_div_iff₀ hAS] at h3
    have := mul_le_mul_of_nonneg_left h3 hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
  · have h3 : (T / S) ^ (1 / 2 - δ) ≤ K := by
      calc (T / S) ^ (1 / 2 - δ) ≤ (T / S) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hTS (by linarith)
        _ = T / S := Real.rpow_one _
        _ ≤ K := (div_le_iff₀ hS0).2 hK
    rw [div_le_iff₀ hAS] at h2
    calc _ ≤ _ := h2
      _ ≤ C * K * flowSize P Z₀ 1 S := by gcongr

/-- `‖f - (a - d)‖_p ≤ K + |d|` from `‖f - a‖_p ≤ K`. -/
theorem eLpNorm_shift {f : Ω → ℝ} {a d K p : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (h : eLpNorm (fun ω => f ω - a) (ENNReal.ofReal p) P ≤ ENNReal.ofReal K) :
    eLpNorm (fun ω => f ω - (a - d)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (K + |d|) := by
  have hfun : (fun ω => f ω - (a - d)) = (fun ω => f ω - a) + fun _ => d := by
    funext ω
    simp only [Pi.add_apply]
    ring
  rw [hfun, ENNReal.ofReal_add hK (abs_nonneg d)]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp)).trans (add_le_add h ?_)
  rw [eLpNorm_const _ (by simp; linarith) (IsProbabilityMeasure.ne_zero P), measure_univ,
    ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]

/-- The constant of `lp_bound` with `4B/T' ≤ 4b/(1-2b)`. -/
noncomputable def lbConst (Cpα : ℝ → ℝ → ℝ) (b p : ℝ) : ℝ :=
  Cpα (2 * p) 1 + 4 * b / (1 - 2 * b) * Cpα (2 * p) 1 ^ 2 + Real.log 2

/-- The constant `C(p,b)` of (e.fixed.mean). -/
noncomputable def kpConst (C : ℝ) (Cpα : ℝ → ℝ → ℝ) (b p : ℝ) : ℝ :=
  (lbConst Cpα b p + 2 * C) * C

/-- The constant of the lower bound on the variance. -/
noncomputable def lowConst (C : ℝ) (Cpα : ℝ → ℝ → ℝ) (b : ℝ) : ℝ :=
  C * (1 - 2 * b)⁻¹ * (Real.sqrt (Real.exp (-C * (1 + (lbConst Cpα b 1 + 3)) ^ 2)))⁻¹

theorem lbConst_pos {Cpα : ℝ → ℝ → ℝ} (hCpα : ∀ p α, 0 < Cpα p α) {b : ℝ} (hb : 0 < b)
    (hb2 : b < 1 / 2) (p : ℝ) : 0 < lbConst Cpα b p := by
  unfold lbConst
  have := hCpα (2 * p) 1
  have : 0 < 1 - 2 * b := by linarith
  have := Real.log_pos one_lt_two
  positivity

theorem kpConst_pos {C : ℝ} (hC : 0 < C) {Cpα : ℝ → ℝ → ℝ} (hCpα : ∀ p α, 0 < Cpα p α) {b : ℝ}
    (hb : 0 < b) (hb2 : b < 1 / 2) (p : ℝ) : 0 < kpConst C Cpα b p := by
  unfold kpConst
  have := lbConst_pos hCpα hb hb2 p
  positivity

theorem lowConst_pos {C : ℝ} (hC : 0 < C) (Cpα : ℝ → ℝ → ℝ) {b : ℝ} (hb2 : b < 1 / 2) :
    0 < lowConst C Cpα b := by
  unfold lowConst
  have : 0 < 1 - 2 * b := by linarith
  have := Real.exp_pos (-C * (1 + (lbConst Cpα b 1 + 3)) ^ 2)
  positivity

/-- The times of the proof: `B = bT ≥ 2`, `2B < T`, `T' = T - 2(B-1)` with
`(1-2b)T ≤ T' ≤ T`. -/
theorem fixed_times {b T : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hB : 2 ≤ b * T) :
    0 < T ∧ 2 * (b * T) < T ∧ (1 - 2 * b) * T ≤ T - 2 * (b * T - 1) ∧
      2 ≤ T - 2 * (b * T - 1) ∧ T - 2 * (b * T - 1) ≤ T ∧
      T ≤ (1 - 2 * b)⁻¹ * (T - 2 * (b * T - 1)) := by
  have hT : 0 < T := by
    by_contra h
    nlinarith
  have h12 : 0 < 1 - 2 * b := by linarith
  refine ⟨hT, by nlinarith, by linarith, by nlinarith, by linarith, ?_⟩
  rw [le_inv_mul_iff₀ h12]
  linarith

/-- **(e.fixed.mean)**: `‖G - γ_*(1-2b)T‖_p ≤ C(p,b) A_*(T)`. -/
theorem fixed_lp {δ C : ℝ} {Cpα : ℝ → ℝ → ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hC : 0 < C)
    (hCpα : ∀ p α, 0 < Cpα p α)
    (hsup : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → SupBound P Z Cpα)
    {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) (hg : GrowthBound P Z₀ δ C)
    (hγ : -C ≤ flowFreeEnergy P Z₀ 1) (hγ0 : flowFreeEnergy P Z₀ 1 ≤ 0)
    {b T : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hB : 2 ≤ b * T) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => flowGain Z₀ (b * T) 0 T 0 0 ω -
        flowFreeEnergy P Z₀ 1 * ((1 - 2 * b) * T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (kpConst C Cpα b p * flowSize P Z₀ 1 T) := by
  obtain ⟨hT, hBT, hT'1, hT'2, hT'T, hTK⟩ := fixed_times hb hb2 hB
  set T' := T - 2 * (b * T - 1)
  set γ := flowFreeEnergy P Z₀ 1
  set A' := flowSize P Z₀ 1 T'
  have hA'1 : 1 ≤ A' := Transfer.one_le_flowSize P Z₀ 1 T'
  have hcmp := (size_compare hg hC hδ hδ4 (by linarith) hT'T hTK).1
  have hlp := lp_bound hCpα hZ₀ hsup (by linarith) hBT hp
  have hc := hCpα (2 * p) 1
  have hL : Cpα (2 * p) 1 + 4 * (b * T) / T' * Cpα (2 * p) 1 ^ 2 + Real.log 2 ≤
      lbConst Cpα b p := by
    unfold lbConst
    have h4 : 4 * (b * T) / T' ≤ 4 * b / (1 - 2 * b) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (Cpα (2 * p) 1))
    linarith
  have hL0 : 0 ≤ Cpα (2 * p) 1 + 4 * (b * T) / T' * Cpα (2 * p) 1 ^ 2 + Real.log 2 := by
    have := Real.log_nonneg one_le_two
    have : 0 ≤ 4 * (b * T) / T' := by apply div_nonneg <;> linarith
    positivity
  have hshift := eLpNorm_shift (d := 2 * γ) hp (by positivity) hlp
  have hγeq : γ * T' - 2 * γ = γ * ((1 - 2 * b) * T) := by simp only [T']; ring
  rw [hγeq] at hshift
  refine hshift.trans (ENNReal.ofReal_le_ofReal ?_)
  have habs : |2 * γ| ≤ 2 * C := by rw [abs_le]; constructor <;> linarith
  unfold kpConst
  have hA0 : 0 ≤ flowSize P Z₀ 1 T := by linarith [Transfer.one_le_flowSize P Z₀ 1 T]
  calc _ ≤ lbConst Cpα b p * A' + 2 * C * A' := by
        have := mul_le_mul_of_nonneg_right hL (by linarith : (0 : ℝ) ≤ A')
        nlinarith
    _ = (lbConst Cpα b p + 2 * C) * A' := by ring
    _ ≤ (lbConst Cpα b p + 2 * C) * (C * flowSize P Z₀ 1 T) := by
        have := lbConst_pos hCpα hb hb2 p
        gcongr
    _ = _ := by ring

end KPZ.SHF.TheoremCProof
