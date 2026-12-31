module

public import Phi44Eps.Statements.S19.ConstantStatements
import Phi44Eps.Proofs.Foundations.GammaTwo.Double
import Phi44Eps.Proofs.Foundations.GammaTwo.Homogeneous
import Phi44Eps.Proofs.Foundations.GammaTwo.Kernel
import Phi44Eps.Proofs.S19.Constant.Pointwise
import Phi44Eps.Proofs.S19.Constant.Radial
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lemma 19.2, the integral over shells (e.upper.log)

Paper `paper/phi44eps.tex`, lines 8039–8043 and 8056–8074. The target is `upperConstantLog`. With `f = max(|q₁|,|q₂|)`, the norm of `Space × Space`, the kernel `f^{4α-6} Q_α` is
homogeneous of degree `-6`, so its integral over the shell `1 ≤ f ≤ e^ℓ` is `ℓ` times the integral over the shell with `ℓ = 1` (`lintegral_shell`). For `α = 3/2` this is `γ₂ ℓ`, by
`gammaTwo_eq_kernel`. On the shell `1 ≤ f ≤ e` the increment in `α` is at most `9(α - 3/2)(|q₁|^{-9/5} + |q₂|^{-9/5})` (`shellKernel_increment`), which is integrable there.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

open GammaTwo

namespace GammaConstant

/-- `f^{4α-6} Q_α` as a function of the three lengths. -/
private noncomputable def shellKernel (α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  max p.1 p.2.1 ^ (4 * α - 6) / (p.1 ^ α * p.2.1 ^ α * (p.1 ^ α + p.2.1 ^ α + p.2.2 ^ α) ^ 2)

private theorem measurable_shellKernel (α : ℝ) : Measurable (shellKernel α) := by unfold shellKernel; fun_prop

private theorem shellKernel_smul (α : ℝ) {c : ℝ} {p : ℝ × ℝ × ℝ} (hc : 0 < c) (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2.1) (h3 : 0 ≤ p.2.2) :
    shellKernel α (c • p) = c ^ (-6 : ℝ) * shellKernel α p := by
  have hcα := Real.rpow_pos_of_pos hc α
  have h4 : c ^ (4 * α - 6) = c ^ (-6 : ℝ) * (c ^ α) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]; congr 1; push_cast; ring
  simp only [shellKernel, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← mul_max_of_nonneg _ _ hc.le, Real.mul_rpow hc.le (le_max_of_le_left h1), Real.mul_rpow hc.le h1, Real.mul_rpow hc.le h2, Real.mul_rpow hc.le h3, h4]
  calc _ = (c ^ α) ^ 4 * (c ^ (-6 : ℝ) * max p.1 p.2.1 ^ (4 * α - 6)) / ((c ^ α) ^ 4 * (p.1 ^ α * p.2.1 ^ α * (p.1 ^ α + p.2.1 ^ α + p.2.2 ^ α) ^ 2)) := by
        congr 1 <;> ring
    _ = _ := by rw [mul_div_mul_left _ _ (by positivity), mul_div_assoc]

private theorem shellKernel_swap (α a b d : ℝ) : shellKernel α (a, b, d) = shellKernel α (b, a, d) := by
  simp only [shellKernel]
  rw [max_comm, mul_comm (a ^ α), add_comm (a ^ α)]

private theorem shellKernel_threeHalves (p : ℝ × ℝ × ℝ) : shellKernel (3 / 2) p = 1 / (p.1 ^ (3 / 2 : ℝ) * p.2.1 ^ (3 / 2 : ℝ) * sig p ^ 2) := by
  rw [shellKernel, show (4 * (3 / 2) - 6 : ℝ) = 0 by norm_num, Real.rpow_zero, sig]

private theorem increment_of_le {α a b d : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hb : 0 < b) (hd : 0 < d) (hba : b ≤ a) (ha1 : 1 ≤ a) :
    shellKernel α (a, b, d) ≤ shellKernel (3 / 2) (a, b, d) + 9 * (α - 3 / 2) * b ^ (-(9 / 5) : ℝ) := by
  have ha : 0 < a := hb.trans_le hba
  have hm : 0 < b / a := div_pos hb ha
  have hm1 : b / a ≤ 1 := (div_le_one ha).2 hba
  have hz : 0 < d / a := div_pos hd ha
  have hp : (a, b, d) = a • ((1, b / a, d / a) : ℝ × ℝ × ℝ) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_div_cancel₀ _ ha.ne']
  have hk (β : ℝ) : shellKernel β (a, b, d) = a ^ (-6 : ℝ) * (1 / ((b / a) ^ β * (1 + (b / a) ^ β + (d / a) ^ β) ^ 2)) := by
    rw [hp, shellKernel_smul β ha zero_le_one hm.le hz.le, shellKernel]
    simp only [max_eq_left hm1, Real.one_rpow, one_mul]
  have h1 := kernel_increment hm hm1 hz hα.1 hα.2
  have h2 : a ^ (-6 : ℝ) * (b / a) ^ (-(9 / 5) : ℝ) ≤ b ^ (-(9 / 5) : ℝ) := by
    calc a ^ (-6 : ℝ) * (b / a) ^ (-(9 / 5) : ℝ) = b ^ (-(9 / 5) : ℝ) * a ^ (-(21 / 5) : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hb.le (by positivity), Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, mul_left_comm, ← Real.rpow_add ha]
          norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num))
  have hδ : 0 ≤ 9 * (α - 3 / 2) := by linarith [hα.1]
  rw [hk, hk]
  calc _ ≤ a ^ (-6 : ℝ) * (1 / ((b / a) ^ (3 / 2 : ℝ) * (1 + (b / a) ^ (3 / 2 : ℝ) + (d / a) ^ (3 / 2 : ℝ)) ^ 2) + 9 * (α - 3 / 2) * (b / a) ^ (-(9 / 5) : ℝ)) := by
        gcongr
    _ = a ^ (-6 : ℝ) * (1 / ((b / a) ^ (3 / 2 : ℝ) * (1 + (b / a) ^ (3 / 2 : ℝ) + (d / a) ^ (3 / 2 : ℝ)) ^ 2)) +
          9 * (α - 3 / 2) * (a ^ (-6 : ℝ) * (b / a) ^ (-(9 / 5) : ℝ)) := by ring
    _ ≤ _ := by gcongr

/-- **The increment in `α`** where `max(|q₁|,|q₂|) ≥ 1`. -/
private theorem shellKernel_increment {α a b d : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : 1 ≤ max a b) :
    shellKernel α (a, b, d) ≤ shellKernel (3 / 2) (a, b, d) + 9 * (α - 3 / 2) * (a ^ (-(9 / 5) : ℝ) + b ^ (-(9 / 5) : ℝ)) := by
  have hδ : 0 ≤ 9 * (α - 3 / 2) := by linarith [hα.1]
  have h1 := mul_nonneg hδ (Real.rpow_nonneg ha.le (-(9 / 5)))
  have h2 := mul_nonneg hδ (Real.rpow_nonneg hb.le (-(9 / 5)))
  rw [mul_add]
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba] at h
    linarith [increment_of_le hα hb hd hba h]
  · rw [max_eq_right hab] at h
    rw [shellKernel_swap α, shellKernel_swap (3 / 2)]
    linarith [increment_of_le hα ha hd hab h]

/-! ### Integrals over shells -/

private noncomputable def kern (α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ≥0∞ := .ofReal (shellKernel α p)

private theorem measurable_kern (α : ℝ) : Measurable (kern α) := (measurable_shellKernel α).ennreal_ofReal

private theorem homKernel_kern (α : ℝ) : HomKernel (kern α) := fun c p hc h1 h2 h3 => by
  rw [kern, kern, shellKernel_smul α hc h1 h2 h3, ENNReal.ofReal_mul (by positivity)]

private theorem sum_kern : ∀ᵐ q, kern (3 / 2) (lengths q) + kern (3 / 2) (rot (lengths q)) + kern (3 / 2) (rot (rot (lengths q))) = .ofReal (symKernel (lengths q)) := by
  filter_upwards [ae_pos] with q ⟨ha, hb, hd⟩
  have hs : 0 < sig (lengths q) := by unfold sig lengths; positivity
  have hS : sig (lengths q) = ‖q.1‖ ^ (3 / 2 : ℝ) + ‖q.2‖ ^ (3 / 2 : ℝ) + ‖q.1 + q.2‖ ^ (3 / 2 : ℝ) := rfl
  unfold kern symKernel
  simp only [shellKernel_threeHalves, sig_rot]
  simp only [rot]
  generalize sig (lengths q) = S at hs hS
  simp only [lengths]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hx := Real.rpow_pos_of_pos ha (3 / 2)
  have hy := Real.rpow_pos_of_pos hb (3 / 2)
  have hz := Real.rpow_pos_of_pos hd (3 / 2)
  field_simp
  rw [hS]
  ring

/-- The number `⟨f^{4α-6} Q_α⟩`. -/
private noncomputable def mass (α : ℝ) : ℝ≥0∞ := .ofReal (8 * Real.pi ^ 2) * ∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * kern α (1, t)

private theorem measurableSet_logShell (ℓ : ℝ) : MeasurableSet (logShell ℓ) := by
  have hm : Measurable fun q : Space × Space => max ‖q.1‖ ‖q.2‖ := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private theorem lintegral_shell (α ℓ : ℝ) : ∫⁻ q in logShell ℓ, kern α (lengths q) = mass α * .ofReal ℓ := by
  let G : ℝ → ℝ≥0∞ := (Icc 1 (Real.exp ℓ)).indicator 1
  have hG : Measurable G := measurable_one.indicator measurableSet_Icc
  have hG1 : ∫⁻ t in Ioi (0 : ℝ), G t * .ofReal t⁻¹ = .ofReal ℓ := by
    rw [lintegral_inv_eq_exp]
    have : (fun u => G (Real.exp u)) = (Icc (0 : ℝ) ℓ).indicator 1 := by
      funext u
      simp only [G, indicator, mem_Icc, Real.exp_le_exp, Real.one_le_exp_iff, Pi.one_apply]
    rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero]
  have h := lintegral_kernel (measurable_kern α) (homKernel_kern α) (f := fun q => ‖q‖) measurable_norm
    (fun c q hc => by rw [norm_smul, Real.norm_of_nonneg hc.le]) (ae_pos.mono fun q hq => hq.1.trans_le (norm_fst_le q)) hG
  rw [hG1] at h
  rw [mass, ← h, ← lintegral_indicator (measurableSet_logShell ℓ)]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ logShell ℓ
  · rw [indicator_of_mem hq]
    simp only [G]
    rw [indicator_of_mem (show ‖q‖ ∈ Icc 1 (Real.exp ℓ) from hq), Pi.one_apply, mul_one]
  · rw [indicator_of_notMem hq]
    simp only [G]
    rw [indicator_of_notMem (show ‖q‖ ∉ Icc 1 (Real.exp ℓ) from hq), mul_zero]

/-! ### The case `α = 3/2` -/

private theorem mass_threeHalves_ne_top : mass (3 / 2) ≠ ∞ := by
  have h1 := lintegral_gammaTwoIntegrand (measurable_kern (3 / 2)) (homKernel_kern (3 / 2)) sum_kern
  have h2 := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall gammaTwoIntegrand_nonneg)).1 gammaTwoDouble.1.2
  rw [h1] at h2
  refine ne_top_of_le_ne_top h2.ne (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  nlinarith [sq_nonneg Real.pi]

private theorem mass_threeHalves : (mass (3 / 2)).toReal = 72 * Real.pi ^ 2 * gammaTwo := by
  rw [gammaTwo_eq_kernel (measurable_kern (3 / 2)) (homKernel_kern (3 / 2)) sum_kern, mass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### The error for `α > 3/2` -/

/-- The integral of `|q₁|^{-9/5} + |q₂|^{-9/5}` over the first shell. -/
private noncomputable def errorMass : ℝ≥0∞ := ∫⁻ q in logShell 1, .ofReal (‖q.1‖ ^ (-(9 / 5) : ℝ) + ‖q.2‖ ^ (-(9 / 5) : ℝ))

private theorem errorMass_ne_top : errorMass ≠ ∞ := by
  have hm (β : ℝ) : Measurable fun x : Space => ballProfile (Real.exp 1) β ‖x‖ := (measurable_ballProfile _ β).comp measurable_norm
  have hf {β : ℝ} (hβ : β ≤ 2) : ∫⁻ x : Space, ballProfile (Real.exp 1) β ‖x‖ < ∞ :=
    (lintegral_ballProfile_le (Real.exp_pos 1) hβ).trans_lt ENNReal.ofReal_lt_top
  have hprod {β γ : ℝ} (hβ : β ≤ 2) (hγ : γ ≤ 2) :
      ∫⁻ q : Space × Space, ballProfile (Real.exp 1) β ‖q.1‖ * ballProfile (Real.exp 1) γ ‖q.2‖ < ∞ := by
    rw [Measure.volume_eq_prod, lintegral_prod_mul (hm β).aemeasurable (hm γ).aemeasurable]
    exact ENNReal.mul_lt_top (hf hβ) (hf hγ)
  have hm1 : Measurable fun q : Space × Space => ballProfile (Real.exp 1) (9 / 5) ‖q.1‖ * ballProfile (Real.exp 1) 0 ‖q.2‖ :=
    ((hm _).comp measurable_fst).mul ((hm _).comp measurable_snd)
  refine ((setLIntegral_mono' (measurableSet_logShell 1) fun q hq => ?_).trans (setLIntegral_le_lintegral _ _)).trans_lt
    ((lintegral_add_left hm1 fun q : Space × Space => ballProfile (Real.exp 1) 0 ‖q.1‖ * ballProfile (Real.exp 1) (9 / 5) ‖q.2‖).trans_lt
      (ENNReal.add_lt_top.2 ⟨hprod (by norm_num) (by norm_num), hprod (by norm_num) (by norm_num)⟩)) |>.ne
  have h1 : ‖q.1‖ ∈ Iic (Real.exp 1) := (le_max_left _ _).trans hq.2
  have h2 : ‖q.2‖ ∈ Iic (Real.exp 1) := (le_max_right _ _).trans hq.2
  simp only [ballProfile, indicator_of_mem h1, indicator_of_mem h2, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul]
  exact ENNReal.ofReal_add_le

private theorem mass_le {α : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) : mass α ≤ mass (3 / 2) + .ofReal (9 * (α - 3 / 2)) * errorMass := by
  have h1 (β : ℝ) : mass β = ∫⁻ q in logShell 1, kern β (lengths q) := by rw [lintegral_shell, ENNReal.ofReal_one, mul_one]
  have hδ : 0 ≤ 9 * (α - 3 / 2) := by linarith [hα.1]
  have hm : Measurable fun q => kern (3 / 2) (lengths q) := (measurable_kern _).comp measurable_lengths
  rw [h1, h1, errorMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_logShell 1), ae_restrict_of_ae ae_pos] with q hq ⟨ha, hb, hd⟩
  rw [← ENNReal.ofReal_mul hδ]
  exact (ENNReal.ofReal_le_ofReal (shellKernel_increment hα ha hb hd hq.1)).trans ENNReal.ofReal_add_le

/-! ### The integrand of the paper -/

private theorem measurable_logIntegrand (α : ℝ) : Measurable (logIntegrand α) := by unfold logIntegrand; fun_prop

private theorem logIntegrand_nonneg (α : ℝ) (q : Space × Space) : 0 ≤ logIntegrand α q := by unfold logIntegrand; positivity

private theorem shellKernel_lengths (α : ℝ) (q : Space × Space) : shellKernel α (lengths q) = max ‖q.1‖ ‖q.2‖ ^ (4 * α - 6) * logIntegrand α q := by
  have hn : ‖-q.1 - q.2‖ = ‖q.1 + q.2‖ := by rw [← norm_neg]; congr 1; abel
  rw [logIntegrand, hn, mul_one_div]
  rfl

private theorem lintegral_log_le {α : ℝ} (hα : 3 / 2 ≤ α) (ℓ : ℝ) : ∫⁻ q in logShell ℓ, .ofReal (logIntegrand α q) ≤ mass α * .ofReal ℓ := by
  rw [← lintegral_shell]
  refine setLIntegral_mono' (measurableSet_logShell ℓ) fun q hq => ENNReal.ofReal_le_ofReal ?_
  rw [shellKernel_lengths]
  exact le_mul_of_one_le_left (logIntegrand_nonneg α q) (Real.one_le_rpow hq.1 (by linarith))

private theorem lintegral_log_threeHalves (ℓ : ℝ) : ∫⁻ q in logShell ℓ, .ofReal (logIntegrand (3 / 2) q) = mass (3 / 2) * .ofReal ℓ := by
  rw [← lintegral_shell]
  refine lintegral_congr fun q => ?_
  rw [kern, shellKernel_lengths, show (4 * (3 / 2) - 6 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul]

private theorem integral_logShell (α ℓ : ℝ) : ∫ q in logShell ℓ, logIntegrand α q = (∫⁻ q in logShell ℓ, .ofReal (logIntegrand α q)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (logIntegrand_nonneg α)) (measurable_logIntegrand α).aestronglyMeasurable

end GammaConstant

open GammaConstant

theorem upperConstantLog : Phi44Eps.UpperConstant.partLog.Stmt := by
  have hπ := Real.pi_pos
  refine ⟨8 * Real.pi ^ 4 * errorMass.toReal / (2 * Real.pi) ^ 6, fun ℓ hℓ => ⟨fun α hα => ?_, ?_⟩⟩
  · have hδ : 0 ≤ 9 * (α - 3 / 2) := by linarith [hα.1]
    have htop : mass (3 / 2) + .ofReal (9 * (α - 3 / 2)) * errorMass ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨mass_threeHalves_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top errorMass_ne_top⟩
    have hle : ∫⁻ q in logShell ℓ, .ofReal (logIntegrand α q) ≤ (mass (3 / 2) + .ofReal (9 * (α - 3 / 2)) * errorMass) * .ofReal ℓ :=
      (lintegral_log_le hα.1 ℓ).trans (mul_le_mul_left (mass_le hα) _)
    have htop' := ENNReal.mul_ne_top htop (ENNReal.ofReal_ne_top (r := ℓ))
    refine ⟨⟨(measurable_logIntegrand α).aestronglyMeasurable, ?_⟩, ?_⟩
    · exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (logIntegrand_nonneg α))).2 (hle.trans_lt htop'.lt_top)
    · have h1 := ENNReal.toReal_mono htop' hle
      rw [← integral_logShell, ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ.le,
        ENNReal.toReal_add mass_threeHalves_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top errorMass_ne_top), ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ,
        mass_threeHalves] at h1
      calc _ ≤ 8 * Real.pi ^ 4 / 9 * ((72 * Real.pi ^ 2 * gammaTwo + 9 * (α - 3 / 2) * errorMass.toReal) * ℓ / (2 * Real.pi) ^ 6) := by gcongr
        _ = _ := by field_simp; ring
  · rw [integral_logShell, lintegral_log_threeHalves, ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ.le, mass_threeHalves]
    field_simp
    ring

end Phi44Eps.Proofs
