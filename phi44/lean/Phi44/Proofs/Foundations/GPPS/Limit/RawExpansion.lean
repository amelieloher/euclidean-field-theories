module

public import Phi44.Proofs.Foundations.GPPS.Limit.Assignment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Sym.Sym2

/-! # The unnormalized finite-volume current expansion

The coefficients are integrated before division by the sourceless mass
(GPPS (3.1)–(3.2)). This form keeps the partition-function ratio used in
the exact bond-removal calculation (5.1).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit.RawExpansion

/-- The negative of the reference-spin potential in phi44.tex, line 2701. -/
private def logDensity (g lam s : ℝ) : ℝ :=
  -(g / 4) * s ^ 4 - ((8 + lam) / 2) * s ^ 2

/-- Gaussian domination after adding any quadratic tilt to the quartic potential. -/
private theorem integrable_quadratic_tilt {g : ℝ} (hg : 0 < g) (lam b : ℝ) :
    Integrable (fun z : ℝ => Real.exp (logDensity g lam z + b * z ^ 2)) := by
  let d := b - (8 + lam) / 2 + 1
  let C := d ^ 2 / g
  have gaussian : Integrable (fun z : ℝ => Real.exp (-(z ^ 2))) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  refine (gaussian.const_mul (Real.exp C)).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · unfold logDensity
    exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have hC : g * C = d ^ 2 := by dsimp [C]; field_simp
  apply le_of_mul_le_mul_left _ hg
  rw [mul_add, mul_add, hC]
  have hd : (g * z ^ 2 / 2 - d) ^ 2 = g ^ 2 * z ^ 4 / 4 - g * z ^ 2 * d + d ^ 2 := by ring
  have hs := sq_nonneg (g * z ^ 2 / 2 - d)
  rw [hd] at hs
  unfold logDensity
  dsimp only [d] at hs ⊢
  nlinarith only [hs]

private theorem integrable_single_density {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    Integrable (fun s => Real.exp (logDensity g lam s)) := by
  simpa only [zero_mul, add_zero] using integrable_quadratic_tilt hg lam 0

/-- The two density normalizations agree once the exponential is integrable. -/
private theorem normalizedDensity_eq_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NeZero μ] {f : Ω → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => Real.exp (f x)) μ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ)⁻¹ •
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) = μ.tilted f := by
  have hp : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ =>
    (Real.exp_pos _).le), ← withDensity_smul _ (by fun_prop), Measure.tilted]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv]

private theorem singleLaw_eq_tilted {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    GPPS.singleLaw g lam = volume.tilted (logDensity g lam) := by
  unfold GPPS.singleLaw GPPS.singleWeight
  exact normalizedDensity_eq_tilted (by fun_prop)
    (integrable_single_density hg lam)

private theorem abs_le_exp_sq (s : ℝ) : |s| ≤ Real.exp (s ^ 2) := by
  have h := Real.add_one_le_exp (s ^ 2)
  rw [← sq_abs s] at h ⊢
  nlinarith only [h, sq_nonneg (|s| - 1)]

private theorem singleMoment_odd {g : ℝ} (hg : 0 < g) (lam : ℝ) {k : ℕ} (hk : Odd k) :
    GPPS.singleMoment g lam k = 0 := by
  rw [GPPS.singleMoment, singleLaw_eq_tilted hg, integral_tilted]
  let F : ℝ → ℝ := fun s => (Real.exp (logDensity g lam s) /
    ∫ t, Real.exp (logDensity g lam t)) * s ^ k
  change (∫ s, F s) = 0
  have he (s : ℝ) : logDensity g lam (-s) = logDensity g lam s := by unfold logDensity; ring
  have hF (s : ℝ) : F (-s) = -F s := by
    simp only [F, he, hk.neg_pow, mul_neg]
  have hi := integral_neg_eq_self F (volume : Measure ℝ)
  change (∫ s, F (-s)) = (∫ s, F s) at hi
  simp_rw [hF, integral_neg] at hi
  linarith only [hi]

end Phi44.Proofs.GPPSLimit.RawExpansion

open MeasureTheory
open scoped BigOperators

namespace Phi44.Proofs.GPPSLimit.RawExpansion

private theorem hasSum_exp_fin : ∀ {d : ℕ} (a : Fin d → ℝ),
    HasSum (fun n : Fin d → ℕ => ∏ i, a i ^ n i / (n i).factorial)
      (Real.exp (∑ i, a i)) ∧
    HasSum (fun n : Fin d → ℕ => ‖∏ i, a i ^ n i / (n i).factorial‖)
      (Real.exp (∑ i, |a i|)) := by
  intro d
  induction d with
  | zero =>
    intro a
    let : Unique (Fin 0 → ℕ) := ⟨⟨fun _ => 0⟩, fun n => funext fun i => i.elim0⟩
    constructor <;> simp
  | succ d ih =>
    intro a
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
    have h₀ (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have h₁ : HasSum (fun n : ℕ => ‖a 0 ^ n / (n.factorial : ℝ)‖) (Real.exp |a 0|) := by
      simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
        using h₀ |a 0|
    obtain ⟨ht, ht'⟩ := ih (fun i => a i.succ)
    let f (n : ℕ) := a 0 ^ n / (n.factorial : ℝ)
    let k (n : Fin d → ℕ) := ∏ i, a i.succ ^ n i / ((n i).factorial : ℝ)
    have hnormF : Summable (fun n => ‖f n‖) := h₁.summable
    have hnormK : Summable (fun n => ‖k n‖) := ht'.summable
    have hm : HasSum (fun p : ℕ × (Fin d → ℕ) => f p.1 * k p.2)
        (Real.exp (a 0) * Real.exp (∑ i : Fin d, a i.succ)) :=
      (h₀ (a 0)).mul ht (summable_mul_of_summable_norm hnormF hnormK)
    have hp : Summable (fun p : ℕ × (Fin d → ℕ) => ‖f p.1‖ * ‖k p.2‖) :=
      hnormF.mul_of_nonneg (f := fun n => ‖f n‖) (g := fun n => ‖k n‖) hnormK
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hm' : HasSum (fun p : ℕ × (Fin d → ℕ) => ‖f p.1‖ * ‖k p.2‖)
        (Real.exp |a 0| * Real.exp (∑ i : Fin d, |a i.succ|)) :=
      h₁.mul (f := fun n => ‖f n‖) (g := fun n => ‖k n‖) ht' hp
    constructor
    · apply e.hasSum_iff.mp
      simpa only [Function.comp_def, Fin.sum_univ_succ, Real.exp_add, Fin.prod_univ_succ,
        e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, f, k] using hm
    · apply e.hasSum_iff.mp
      simpa only [Function.comp_def, Fin.sum_univ_succ, Real.exp_add, Fin.prod_univ_succ,
        e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, norm_mul, f, k] using hm'

/-- The Taylor series on a finite set of bonds, together with the sum of its absolute values. -/
private theorem hasSum_exp_bonds {E : Type*} [Fintype E] (a : E → ℝ) :
    HasSum (fun n : E → ℕ => ∏ i, a i ^ n i / (n i).factorial)
      (Real.exp (∑ i, a i)) ∧
    HasSum (fun n : E → ℕ => ‖∏ i, a i ^ n i / (n i).factorial‖)
      (Real.exp (∑ i, |a i|)) := by
  let e := (Fintype.equivFin E).symm
  let en := Equiv.piCongrLeft' (fun _ : E => ℕ) e.symm
  obtain ⟨h, hn⟩ := hasSum_exp_fin (a ∘ e)
  constructor
  · apply en.symm.hasSum_iff.mp
    simpa only [en, Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Function.comp_def, ← e.prod_comp, ← e.sum_comp] using h
  · apply en.symm.hasSum_iff.mp
    simpa only [en, Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Function.comp_def, ← e.prod_comp, ← e.sum_comp] using hn

/-- Integrating the Taylor expansion with an integrable absolute majorant. -/
private theorem hasSum_integral_exp_bonds {X E : Type*} [MeasurableSpace X] [Fintype E]
    {μ : Measure X} {m : X → ℝ} {a : E → X → ℝ} (hm : Measurable m)
    (ha : ∀ i, Measurable (a i))
    (hbound : Integrable (fun x => ‖m x‖ * Real.exp (∑ i, |a i x|)) μ) :
    HasSum (fun n : E → ℕ => ∫ x, m x * ∏ i, a i x ^ n i / (n i).factorial ∂μ)
      (∫ x, m x * Real.exp (∑ i, a i x) ∂μ) := by
  let F (n : E → ℕ) (x : X) := m x * ∏ i, a i x ^ n i / (n i).factorial
  have hs (x : X) := hasSum_exp_bonds (fun i => a i x)
  have hn (x : X) : HasSum (fun n => ‖F n x‖) (‖m x‖ * Real.exp (∑ i, |a i x|)) := by
    simpa only [F, norm_mul] using (hs x).2.mul_left ‖m x‖
  change HasSum (fun n => ∫ x, F n x ∂μ) _
  apply hasSum_integral_of_dominated_convergence (fun n x => ‖F n x‖)
  · intro n
    exact (hm.mul (Finset.measurable_prod _ fun i _ =>
      ((ha i).pow_const _).div_const _)).aestronglyMeasurable
  · exact fun _ => Filter.Eventually.of_forall fun _ => le_rfl
  · exact Filter.Eventually.of_forall fun x => (hn x).summable
  · simpa only [funext fun x => (hn x).tsum_eq] using hbound
  · exact Filter.Eventually.of_forall fun x => (hs x).1.mul_left (m x)

end Phi44.Proofs.GPPSLimit.RawExpansion

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit.RawExpansion

variable {I : Type*}

/-- Evaluation with the ghost spin pinned to one. -/
private def pinned (φ : I → ℝ) (i : Option I) : ℝ := i.elim 1 φ

private theorem continuous_pinned (i : Option I) : Continuous (fun φ : I → ℝ => pinned φ i) := by
  cases i with
  | none => exact continuous_const
  | some i => exact continuous_apply i

variable [Fintype I]

private theorem pinned_sq_le (φ : I → ℝ) (i : Option I) :
    pinned φ i ^ 2 ≤ 1 + ∑ j, φ j ^ 2 := by
  classical
  cases i with
  | none =>
    have h : 0 ≤ ∑ j, φ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change (1 : ℝ) ^ 2 ≤ _
    linarith only [h]
  | some i =>
    have h : φ i ^ 2 ≤ ∑ j, φ j ^ 2 :=
      Finset.single_le_sum (f := fun j => φ j ^ 2) (fun j _ => sq_nonneg (φ j))
        (Finset.mem_univ i)
    change φ i ^ 2 ≤ _
    linarith only [h]

private theorem abs_pinned_mul_le (φ : I → ℝ) (i j : Option I) :
    |pinned φ i * pinned φ j| ≤ 1 + ∑ k, φ k ^ 2 := by
  rw [abs_mul]
  have hi := pinned_sq_le φ i
  have hj := pinned_sq_le φ j
  rw [← sq_abs (pinned φ i)] at hi
  rw [← sq_abs (pinned φ j)] at hj
  nlinarith only [hi, hj, sq_nonneg (|pinned φ i| - |pinned φ j|)]

omit [Fintype I] in
/-- The factor for one oriented representative of an unordered bond. -/
private def interaction {E : Type*} (l r : E → Option I) (K : E → ℝ) (e : E) (φ : I → ℝ) : ℝ :=
  K e * (pinned φ (l e) * pinned φ (r e))

omit [Fintype I] in
private theorem continuous_interaction {E : Type*} (l r : E → Option I) (K : E → ℝ) (e : E) :
    Continuous (interaction l r K e) :=
  continuous_const.mul ((continuous_pinned _).mul (continuous_pinned _))

/-- The additive log density of the independent reference spins. -/
private def referenceLog (g lam : ℝ) (φ : I → ℝ) : ℝ := ∑ i, logDensity g lam (φ i)

/-- The product moment in the finite set of ordinary coordinates. -/
private def spinPower (A : I → ℕ) (φ : I → ℝ) : ℝ := ∏ i, φ i ^ A i

private theorem continuous_referenceLog (g lam : ℝ) : Continuous (referenceLog (I := I) g lam) := by
  unfold referenceLog logDensity
  fun_prop

private theorem continuous_spinPower (A : I → ℕ) : Continuous (spinPower A) := by
  unfold spinPower
  fun_prop

private theorem norm_spinPower_le (A : I → ℕ) (φ : I → ℝ) :
    ‖spinPower A φ‖ ≤ Real.exp (∑ i, (A i : ℝ) * φ i ^ 2) := by
  rw [spinPower, Real.norm_eq_abs, Finset.abs_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_exp_sq _) _

private theorem integrable_absolute_interaction {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    Integrable (fun φ => ‖Real.exp (referenceLog g lam φ) * spinPower A φ‖ *
      Real.exp (∑ e, |interaction l r K e φ|)) := by
  let C := ∑ e, |K e|
  have hp : Integrable (fun φ : I → ℝ =>
      ∏ i, Real.exp (logDensity g lam (φ i) + (C + A i) * φ i ^ 2)) :=
    Integrable.fintype_prod (μ := fun _ => volume) fun i =>
      integrable_quadratic_tilt hg lam (C + A i)
  refine (hp.const_mul (Real.exp C)).mono' ?_ (Filter.Eventually.of_forall fun φ => ?_)
  · exact (((Real.continuous_exp.comp (continuous_referenceLog g lam)).mul
      (continuous_spinPower A)).norm.mul (Real.continuous_exp.comp
        (continuous_finsetSum Finset.univ fun e _ => (continuous_interaction l r K e).abs))).aestronglyMeasurable
  have hK : ∑ e, |interaction l r K e φ| ≤ C * (1 + ∑ i, φ i ^ 2) := by
    dsimp only [C]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [interaction, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_pinned_mul_le φ _ _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (referenceLog g lam φ) * Real.exp (∑ i, (A i : ℝ) * φ i ^ 2) *
          Real.exp (∑ e, |interaction l r K e φ|) := by
      gcongr
      simpa only [Real.norm_eq_abs] using norm_spinPower_le A φ
    _ ≤ Real.exp (referenceLog g lam φ) * Real.exp (∑ i, (A i : ℝ) * φ i ^ 2) *
          Real.exp (C * (1 + ∑ i, φ i ^ 2)) := by gcongr
    _ = _ := by
      rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [referenceLog, mul_add, mul_one, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      ring

/-- The absolutely dominated Taylor series integrated against unnormalized reference weights. -/
private theorem hasSum_volume_interaction {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    HasSum (fun n : E → ℕ => ∫ φ, (Real.exp (referenceLog g lam φ) * spinPower A φ) *
      ∏ e, interaction l r K e φ ^ n e / (n e).factorial)
      (∫ φ, Real.exp (referenceLog g lam φ + ∑ e, interaction l r K e φ) * spinPower A φ) := by
  have hm : Measurable (fun φ => Real.exp (referenceLog g lam φ) * spinPower A φ) :=
    ((Real.continuous_exp.comp (continuous_referenceLog (I := I) g lam)).mul
    (continuous_spinPower A)).measurable
  have h := hasSum_integral_exp_bonds hm (fun e => (continuous_interaction l r K e).measurable)
    (integrable_absolute_interaction hg lam l r K A)
  simp only [Real.exp_add]
  simpa only [mul_right_comm] using h

/-- The spin monomial is integrable against the full unnormalized density. -/
private theorem integrable_volume_interaction {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    Integrable (fun φ => Real.exp (referenceLog g lam φ + ∑ e, interaction l r K e φ) *
      spinPower A φ) := by
  have hc : Continuous (fun φ => Real.exp (referenceLog g lam φ +
      ∑ e, interaction l r K e φ) * spinPower A φ) := (Real.continuous_exp.comp ((continuous_referenceLog (I := I) g lam).add
    (continuous_finsetSum Finset.univ fun e _ => continuous_interaction l r K e))).mul (continuous_spinPower A)
  refine (integrable_absolute_interaction hg lam l r K A).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun φ => ?_)
  rw [Real.exp_add, mul_right_comm, norm_mul]
  rw [Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  gcongr with e _
  exact le_abs_self (interaction l r K e φ)

variable [DecidableEq I]

/-- The number of endpoints at one ordinary vertex in a finite bond expansion. -/
private def endpointCount {E : Type*} [Fintype E] (l r : E → Option I)
    (n : E → ℕ) (i : I) : ℕ :=
  ∑ e, ((if some i = l e then n e else 0) + (if some i = r e then n e else 0))

private theorem pinned_pow_prod (φ : I → ℝ) (j : Option I) (k : ℕ) :
    pinned φ j ^ k = ∏ i : I, φ i ^ (if some i = j then k else 0) := by
  classical
  cases j with
  | none => simp [pinned]
  | some i =>
    rw [Finset.prod_eq_single i]
    · simp [pinned]
    · intro j _ hj
      simp [hj]
    · simp

private theorem taylor_monomial {E : Type*} [Fintype E]
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) (n : E → ℕ) (φ : I → ℝ) :
    spinPower A φ * (∏ e, interaction l r K e φ ^ n e / (n e).factorial) =
      (∏ e, K e ^ n e / (n e).factorial) *
        ∏ i, φ i ^ (endpointCount l r n i + A i) := by
  classical
  have he (e : E) : interaction l r K e φ ^ n e / (n e).factorial =
      (K e ^ n e / (n e).factorial) *
        ∏ i, φ i ^ ((if some i = l e then n e else 0) + (if some i = r e then n e else 0)) := by
    rw [interaction, mul_pow, mul_pow, mul_div_right_comm]
    simp_rw [pow_add]
    rw [Finset.prod_mul_distrib, ← pinned_pow_prod, ← pinned_pow_prod]
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset I))]
  simp only [endpointCount, pow_add, Finset.prod_mul_distrib, spinPower, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib]
  ring

/-- The one-site partition function used to convert raw integrals to reference moments. -/
private def singlePartition (g lam : ℝ) : ℝ := ∫ s, Real.exp (logDensity g lam s)

private theorem singlePartition_pos {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    0 < singlePartition g lam := integral_exp_pos (integrable_single_density hg lam)

private theorem integral_single_raw {g : ℝ} (hg : 0 < g) (lam : ℝ) (k : ℕ) :
    (∫ s, Real.exp (logDensity g lam s) * s ^ k) = singlePartition g lam * GPPS.singleMoment g lam k := by
  rw [GPPS.singleMoment, singleLaw_eq_tilted hg, integral_tilted, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [smul_eq_mul]
  change _ = singlePartition g lam * (Real.exp (logDensity g lam s) / singlePartition g lam * s ^ k)
  field_simp [(singlePartition_pos hg lam).ne']

/-- The Taylor coefficients after integrating out each ordinary spin. -/
private theorem hasSum_volume_moments {E : Type*} [Fintype E] {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (l r : E → Option I) (K : E → ℝ) (A : I → ℕ) :
    HasSum (fun n : E → ℕ => (∏ e, K e ^ n e / (n e).factorial) *
      ∏ i, GPPS.singleMoment g lam (endpointCount l r n i + A i))
      ((∫ φ, Real.exp (referenceLog g lam φ + ∑ e, interaction l r K e φ) * spinPower A φ) /
        (singlePartition g lam ^ Fintype.card I)) := by
  have h := (hasSum_volume_interaction hg lam l r K A).div_const
    (singlePartition g lam ^ Fintype.card I)
  convert h using 1
  funext n
  symm
  let B := ∏ e, K e ^ n e / ((n e).factorial : ℝ)
  let k := fun i => endpointCount l r n i + A i
  have hf (φ : I → ℝ) : (Real.exp (referenceLog g lam φ) * spinPower A φ) *
      (∏ e, interaction l r K e φ ^ n e / (n e).factorial) =
        B * (∏ i, Real.exp (logDensity g lam (φ i)) * φ i ^ k i) := by
    rw [mul_assoc, taylor_monomial, referenceLog, Real.exp_sum, Finset.prod_mul_distrib]
    dsimp only [B, k]
    ring
  simp_rw [hf, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun i s => Real.exp (logDensity g lam s) * s ^ k i),
    integral_single_raw hg lam,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  change B * (singlePartition g lam ^ Fintype.card I * ∏ i, GPPS.singleMoment g lam (k i)) /
      singlePartition g lam ^ Fintype.card I = B * ∏ i, GPPS.singleMoment g lam (k i)
  field_simp [(singlePartition_pos hg lam).ne']

end Phi44.Proofs.GPPSLimit.RawExpansion

open scoped BigOperators

namespace Phi44.Proofs.GPPSLimit.RawExpansion

open GPPS

/-- Nondiagonal unordered bonds on the ordinary vertices and the ghost. -/
private abbrev Bond (I : Type*) := {e : Sym2 (Option I) // ¬ e.IsDiag}

private instance {I : Type*} [Finite I] : Fintype (Bond I) := Fintype.ofFinite _

/-- The first endpoint of a representative of the unordered pair. -/
private def left {I : Type*} (e : Bond I) : Option I := e.val.out.1

/-- The second endpoint of the same representative. -/
private def right {I : Type*} (e : Bond I) : Option I := e.val.out.2

private theorem bond_mk_endpoints {I : Type*} (e : Bond I) : s(left e, right e) = e.val := Quot.out_eq _

private theorem left_ne_right {I : Type*} (e : Bond I) : left e ≠ right e := by
  intro h
  exact e.property (bond_mk_endpoints e ▸ Sym2.mk_isDiag_iff.mpr h)

variable {V : Type} {U : Finset V}

private theorem map_val_injective : Function.Injective (Option.map (Subtype.val : U → V)) := by
  intro x y h
  cases x with
  | none => cases y with
    | none => rfl
    | some y => cases h
  | some x => cases y with
    | none => cases h
    | some y => exact congrArg some (Subtype.ext (Option.some.inj h))

/-- View the finite unordered bonds as ambient unordered bonds. -/
private def bondEmbedding (U : Finset V) : Bond U ↪ Edge (Option V) where
  toFun e := e.val.map (Option.map Subtype.val)
  inj' := fun _ _ h => Subtype.ext (Sym2.map.injective map_val_injective h)

private theorem bondEmbedding_not_diag (e : Bond U) : ¬ (bondEmbedding U e).IsDiag :=
  fun h => e.property ((Sym2.isDiag_map map_val_injective).mp h)

private theorem range_map_val (x : Option V) :
    x ∈ Set.range (Option.map (Subtype.val : U → V)) ↔ x.elim True (· ∈ U) := by
  cases x with
  | none => exact iff_true_intro ⟨none, rfl⟩
  | some x =>
    constructor
    · rintro ⟨(_ | y), hy⟩
      · cases hy
      · exact Option.some.inj hy ▸ y.property
    · intro hx
      exact ⟨some ⟨x, hx⟩, rfl⟩

private theorem mem_range_bondEmbedding (e : Edge (Option V)) :
    e ∈ Set.range (bondEmbedding U) ↔ ¬ e.IsDiag ∧ ∀ z ∈ e, z.elim True (· ∈ U) := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨bondEmbedding_not_diag b, ?_⟩
    intro z hz
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hz
    exact (range_map_val _).mp ⟨x, rfl⟩
  · rcases e with ⟨⟨x, y⟩⟩
    rintro ⟨hd, hm⟩
    obtain ⟨a, ha⟩ := (range_map_val (U := U) x).mpr (hm x (Sym2.mem_mk_left _ _))
    obtain ⟨b, hb⟩ := (range_map_val (U := U) y).mpr (hm y (Sym2.mem_mk_right _ _))
    have hmap : s(a, b).map (Option.map (Subtype.val : U → V)) = s(x, y) := by
      rw [Sym2.map_mk, ha, hb]
    have hab : ¬ s(a, b).IsDiag := fun h => hd (show s(x, y).IsDiag from hmap ▸ h.map)
    exact ⟨⟨s(a, b), hab⟩, hmap⟩

/-- Extend finite bond occupations by zero on the ambient graph. -/
private def toCurrent (U : Finset V) (n : Bond U → ℕ) : Current (Option V) :=
  Finsupp.embDomain (bondEmbedding U) (Finsupp.equivFunOnFinite.symm n)

private theorem toCurrent_injective (U : Finset V) : Function.Injective (toCurrent U) :=
  (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective

private theorem mem_range_toCurrent (n : Current (Option V)) :
    n ∈ Set.range (toCurrent U) ↔ ↑n.support ⊆ Set.range (bondEmbedding U) := by
  constructor
  · rintro ⟨m, rfl⟩ e he
    rw [SetLike.mem_coe, toCurrent, Finsupp.support_embDomain, Finset.mem_map] at he
    obtain ⟨b, _, rfl⟩ := he
    exact ⟨b, rfl⟩
  · intro hn
    refine ⟨Finsupp.comapDomain (bondEmbedding U) n (bondEmbedding U).injective.injOn, ?_⟩
    rw [toCurrent, Finsupp.equivFunOnFinite_symm_coe, Finsupp.embDomain_comapDomain hn]

private theorem toCurrent_degree [DecidableEq U] (n : Bond U → ℕ) (i : U) :
    degree (toCurrent U n) (some i.val) = endpointCount left right n i := by
  classical
  rw [degree, toCurrent, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  unfold endpointCount
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm]
  have hm : some i.val ∈ bondEmbedding U e ↔ some i = left e ∨ some i = right e := by
    change some i.val ∈ e.val.map (Option.map Subtype.val) ↔ _
    rw [← bond_mk_endpoints e]
    rw [Sym2.map_mk, Sym2.mem_iff]
    exact or_congr (map_val_injective.eq_iff (a := some i)) (map_val_injective.eq_iff (a := some i))
  simp only [bondEmbedding_not_diag, not_false_eq_true, and_true, hm]
  by_cases hl : some i = left e <;> by_cases hr : some i = right e
  · exact (left_ne_right e (hl.symm.trans hr)).elim
  · simp [hl, left_ne_right e]
  · simp [hr, (left_ne_right e).symm]
  · simp [hl, hr]

/-- Each nondiagonal unordered pair has exactly two ordered representatives. -/
private theorem sum_unordered {X : Type*} [Fintype X] [DecidableEq X] (F : Sym2 X → ℝ)
    [Fintype {e : Sym2 X // ¬ e.IsDiag}] :
    (∑ e : {e : Sym2 X // ¬ e.IsDiag}, F e.val) =
      (∑ p ∈ Finset.univ.filter (fun p : X × X => p.1 ≠ p.2), F s(p.1, p.2)) / 2 := by
  classical
  let : Fintype (Sym2 X) := Fintype.ofFinite _
  let S := (Finset.univ : Finset (Sym2 X)).filter fun e => ¬ e.IsDiag
  let m := fun p : X × X => s(p.1, p.2)
  have he (e : Sym2 X) (h : e ∈ S) :
      ∑ p ∈ Finset.univ.filter (fun p => m p = e), F e = 2 * F e := by
    obtain ⟨⟨a, b⟩⟩ := e
    have h' : s(a, b) ∈ S := h
    have hab := mt Sym2.mk_isDiag_iff.mpr (Finset.mem_filter.mp h').2
    have hf : Finset.univ.filter (fun p => m p = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp [m]
    rw [hf, Finset.sum_insert (by simp [hab])]
    simp only [Finset.sum_singleton, two_mul]
  have h := Finset.sum_fiberwise_eq_sum_filter' (Finset.univ : Finset (X × X)) S m F
  have hf : Finset.univ.filter (fun p => m p ∈ S) =
      Finset.univ.filter (fun p : X × X => p.1 ≠ p.2) := by
    ext p
    simp [S, m]
  rw [hf] at h
  have h₂ : (∑ e ∈ S, 2 * F e) = ∑ p ∈ Finset.univ.filter
      (fun p : X × X => p.1 ≠ p.2), F s(p.1, p.2) :=
    (Finset.sum_congr rfl fun e he' => (he e he').symm).trans h
  rw [← h₂, ← Finset.mul_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (Finset.sum_subtype S (by simp [S]) F).symm

end Phi44.Proofs.GPPSLimit.RawExpansion

open MeasureTheory
open scoped ENNReal Classical

namespace Phi44.Proofs.GPPSLimit.RawExpansion

open GPPS

variable {V : Type} {U : Finset V}

/-- Admissible ambient bonds for the finite volume with the ghost present. -/
private def admissible (U : Finset V) (e : Edge (Option V)) : Prop :=
  ¬ e.IsDiag ∧ ∀ z ∈ e, z.elim True (· ∈ U)

/-- Real current coefficients with zero factors on inadmissible occupied bonds. -/
private def realWeight (g lam : ℝ) (U : Finset V) (K : Edge (Option V) → ℝ)
    (A : Moment V) (n : Current (Option V)) : ℝ := by
  classical
  exact if HasSources U A n then
    (n.prod fun e k => if admissible U e then K e ^ k / (k.factorial : ℝ) else 0) *
      ∏ x ∈ U, singleMoment g lam (degree n (some x) + A x)
  else 0

/-- The full log density obtained from the unordered bonds. -/
private def volumeLog (g lam : ℝ) (U : Finset V) (K : Edge (Option V) → ℝ) (φ : U → ℝ) : ℝ :=
  referenceLog g lam φ + ∑ e : Bond U, interaction left right (K ∘ bondEmbedding U) e φ

private theorem continuous_volumeLog (g lam : ℝ) (U : Finset V) (K : Edge (Option V) → ℝ) :
    Continuous (volumeLog g lam U K) :=
  (continuous_referenceLog g lam).add
    (continuous_finsetSum Finset.univ fun e _ => continuous_interaction left right _ e)

private theorem integrable_volumeLog_monomial {g : ℝ} (hg : 0 < g) (lam : ℝ) (K : Edge (Option V) → ℝ)
    (A : Moment V) :
    Integrable (fun φ => Real.exp (volumeLog g lam U K φ) * monomial U A φ) :=
  integrable_volume_interaction hg lam left right (K ∘ bondEmbedding U) (fun i => A i.val)

private theorem integrable_volumeLog {g : ℝ} (hg : 0 < g) (lam : ℝ) (K : Edge (Option V) → ℝ) :
    Integrable (fun φ => Real.exp (volumeLog g lam U K φ)) := by
  simpa only [monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] using
    integrable_volumeLog_monomial (U := U) hg lam K 0

private theorem realWeight_off_range (g lam : ℝ) (K : Edge (Option V) → ℝ) (A : Moment V)
    (n : Current (Option V)) (hn : n ∉ Set.range (toCurrent U)) :
    realWeight g lam U K A n = 0 := by
  classical
  rw [mem_range_toCurrent, Set.not_subset] at hn
  obtain ⟨e, he, he'⟩ := hn
  have hea : ¬ admissible U e := mt (mem_range_bondEmbedding e).mpr he'
  unfold realWeight
  split
  · have hp : (n.prod fun e k => if admissible U e then K e ^ k / (k.factorial : ℝ) else 0) = 0 :=
      Finsupp.prod_eq_zero_iff.mpr ⟨e, he, ite_eq_right_iff.mpr (fun h => (hea h).elim)⟩
    rw [hp, zero_mul]
  · rfl

private theorem realWeight_toCurrent {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (K : Edge (Option V) → ℝ) (A : Moment V) (n : Bond U → ℕ) :
    realWeight g lam U K A (toCurrent U n) =
      (∏ e, K (bondEmbedding U e) ^ n e / (n e).factorial) *
        ∏ i : U, singleMoment g lam (endpointCount left right n i + A i.val) := by
  classical
  by_cases h : HasSources U A (toCurrent U n)
  · rw [realWeight, ite_eq_left h, ← Finset.prod_coe_sort]
    simp_rw [toCurrent_degree]
    congr 1
    rw [toCurrent, Finsupp.prod_embDomain]
    have ha (e : Bond U) : admissible U (bondEmbedding U e) :=
      (mem_range_bondEmbedding _).mp ⟨e, rfl⟩
    simp only [ha, ite_true]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
  · rw [realWeight, ite_eq_right h]
    simp only [HasSources, not_forall] at h
    obtain ⟨x, hx, hp⟩ := h
    let i : U := ⟨x, hx⟩
    have hc : endpointCount left right n i % 2 ≠ A x % 2 := by
      rwa [← toCurrent_degree]
    have ho : Odd (endpointCount left right n i + A i.val) := by
      apply Nat.odd_iff.mpr
      change (endpointCount left right n i + A x) % 2 = 1
      omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (singleMoment_odd hg lam ho), mul_zero]

/-- GPPS Proposition 3.1, p. 20. The integrated coefficients sum to the spin integral
divided by the product of reference partition functions. -/
private theorem hasSum_realWeight {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (K : Edge (Option V) → ℝ) (A : Moment V) :
    HasSum (realWeight g lam U K A)
      ((∫ φ, Real.exp (volumeLog g lam U K φ) * monomial U A φ) /
        (singlePartition g lam ^ Fintype.card U)) := by
  classical
  apply (toCurrent_injective U).hasSum_iff (realWeight_off_range g lam K A)
    |>.mp
  change HasSum (fun n => realWeight g lam U K A (toCurrent U n)) _
  simp_rw [realWeight_toCurrent hg lam]
  exact hasSum_volume_moments hg lam left right (K ∘ bondEmbedding U) (fun i => A i.val)

/-- The product of reference densities is the exponential of the sum of their logarithms. -/
private theorem prod_singleWeight (g lam : ℝ) (φ : U → ℝ) :
    (∏ x : U, singleWeight g lam (φ x)) = ENNReal.ofReal (Real.exp (referenceLog g lam φ)) := by
  unfold singleWeight referenceLog logDensity
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- The spin integrand on the pair of endpoints of an unordered bond. -/
private def edgeProduct (φ : U → ℝ) (e : Edge (Option U)) : ℝ :=
  Sym2.lift ⟨fun x y => pinned φ x * pinned φ y, fun _ _ => mul_comm _ _⟩ e

private theorem edgeProduct_mk (φ : U → ℝ) (x y : Option U) :
    edgeProduct φ s(x, y) = pinned φ x * pinned φ y := rfl

/-- Ordered-coordinate form of the bond term, used in the fixed spin densities. -/
private theorem volumeLog_pairs (g lam : ℝ) (K : Edge (Option V) → ℝ) (φ : U → ℝ) :
    volumeLog g lam U K φ = referenceLog g lam φ +
      (∑ p ∈ Finset.univ.filter (fun p : Option U × Option U => p.1 ≠ p.2),
        K s(p.1.map Subtype.val, p.2.map Subtype.val) * pinned φ p.1 * pinned φ p.2) / 2 := by
  classical
  unfold volumeLog
  congr 1
  let F : Sym2 (Option U) → ℝ :=
    fun e => K (e.map (Option.map Subtype.val)) * edgeProduct φ e
  have h := sum_unordered F
  have he (e : Bond U) : interaction left right (K ∘ bondEmbedding U) e φ = F e.val := by
    change K (bondEmbedding U e) * (pinned φ (left e) * pinned φ (right e)) =
      K (bondEmbedding U e) * edgeProduct φ e.val
    rw [← edgeProduct_mk, bond_mk_endpoints]
  simp_rw [he]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [F, Sym2.map_mk, edgeProduct_mk, mul_assoc]

end Phi44.Proofs.GPPSLimit.RawExpansion

open MeasureTheory
open scoped ENNReal NNReal Classical

namespace Phi44.Proofs.GPPSLimit.RawExpansion

open GPPS

variable {V : Type} {U : Finset V}

/-- The nonnegative spin weight uses the same unordered-coordinate log density. -/
private theorem spinWeight_exp (g lam : ℝ) (ghost : Bool) (K : Edge (Option V) → ℝ≥0) (φ : U → ℝ) :
    spinWeight g lam U ghost K φ =
      ENNReal.ofReal (Real.exp (volumeLog g lam U (fun e => cutCoupling K U ghost e) φ)) := by
  rw [spinWeight, prod_singleWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    volumeLog_pairs]
  rfl

private theorem spinLaw_tilted {g : ℝ} (hg : 0 < g) (lam : ℝ) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) :
    spinLaw g lam U ghost K = volume.tilted (volumeLog g lam U (fun e => cutCoupling K U ghost e)) := by
  unfold spinLaw
  rw [funext (spinWeight_exp (U := U) g lam ghost K)]
  exact normalizedDensity_eq_tilted (continuous_volumeLog g lam U _).measurable
    (integrable_volumeLog hg lam _)

private theorem cutCoupling_eq_zero {ghost : Bool} (K : Edge (Option V) → ℝ≥0)
    {e : Edge (Option V)} (he : ¬ ∀ z ∈ e, z.elim True (· ∈ U)) :
    cutCoupling K U ghost e = 0 := by
  refine ite_eq_right (fun h => he fun z hz => ?_)
  cases z with
  | none => exact trivial
  | some z => exact h (some z) hz

private theorem evenMoment_nonneg {g lam : ℝ} {k : ℕ} (hk : Even k) :
    0 ≤ singleMoment g lam k :=
  integral_nonneg fun s => hk.pow_nonneg s

private theorem realWeight_nonneg (g lam : ℝ) {K : Edge (Option V) → ℝ}
    (hK : ∀ e, 0 ≤ K e) (A : Moment V) (n : Current (Option V)) :
    0 ≤ realWeight g lam U K A n := by
  unfold realWeight
  split
  · rename_i h
    apply mul_nonneg
    · exact Finset.prod_nonneg fun e _ =>
        ite_nonneg (div_nonneg (pow_nonneg (hK e) _) (Nat.cast_nonneg _)) le_rfl
    · refine Finset.prod_nonneg fun x hx => evenMoment_nonneg (Nat.even_iff.mpr ?_)
      have hp := h x hx
      omega
  · exact le_rfl

private theorem currentWeight_ofReal (g lam : ℝ) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (A : Moment V) (n : Current (Option V)) :
    currentWeight g lam U ghost K A n =
      ENNReal.ofReal (realWeight g lam U (fun e => cutCoupling K U ghost e) A n) := by
  unfold currentWeight realWeight
  split
  · rename_i h
    unfold bondWeight Finsupp.prod
    have hb (e : Edge (Option V)) : 0 ≤ (if admissible U e then
        (cutCoupling K U ghost e : ℝ) ^ n e / (n e).factorial else 0) :=
      ite_nonneg (by positivity) le_rfl
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun e _ => hb e)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun x hx => evenMoment_nonneg (Nat.even_iff.mpr (by
      have hp := h x hx
      omega)))]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => hb e)]
    refine Finset.prod_congr rfl fun e he => ?_
    by_cases hd : e.IsDiag
    · simp [hd, admissible]
    by_cases hb : ∀ z ∈ e, z.elim True (· ∈ U)
    · have ha : admissible U e := ⟨hd, hb⟩
      simp only [hd, ha, ite_true, ite_false]
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
      simp
    · have hk := cutCoupling_eq_zero K hb (ghost := ghost)
      have hn := Finsupp.mem_support_iff.mp he
      simp [admissible, hd, hb, hk, zero_pow hn]
  · simp

private theorem mass_ofReal {g : ℝ} (hg : 0 < g) (lam : ℝ) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) :
    currentMass g lam U ghost K A =
      ENNReal.ofReal (∑' n, realWeight g lam U (fun e => cutCoupling K U ghost e) A n) := by
  unfold currentMass
  simp_rw [currentWeight_ofReal]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => realWeight_nonneg g lam
    (fun e => NNReal.coe_nonneg (cutCoupling K U ghost e)) A n)
    (hasSum_realWeight (U := U) hg lam (fun e => cutCoupling K U ghost e) A).summable).symm

end Phi44.Proofs.GPPSLimit.RawExpansion

namespace Phi44.Proofs.GPPSLimit.RawExpansion

open MeasureTheory GPPS
open scoped ENNReal NNReal

/-- The sum of the removed interactions in the ordered-pair coordinates of
the fixed finite spin density. Each unordered interaction is counted once. -/
@[expose] public noncomputable def removedBondEnergy {V : Type} (U : Finset V) (ghost : Bool)
    (F : Finset (Edge (Option V))) (K : Edge (Option V) → ℝ≥0) (φ : U → ℝ) : ℝ := by
  classical
  exact (∑ p ∈ Finset.univ.filter (fun p : Option U × Option U => p.1 ≠ p.2),
    let e := s(p.1.map Subtype.val, p.2.map Subtype.val)
    if e ∈ F then (cutCoupling K U ghost e : ℝ) * p.1.elim 1 φ * p.2.elim 1 φ else 0) / 2

private theorem removed_volumeLog {V : Type} {U : Finset V}
    (g lam : ℝ) (ghost : Bool) (F : Finset (Edge (Option V))) (K : Edge (Option V) → ℝ≥0)
    (φ : U → ℝ) :
    volumeLog g lam U (fun e => cutCoupling K U ghost e) φ - removedBondEnergy U ghost F K φ =
      volumeLog g lam U (fun e => cutCoupling (removeCouplings F K) U ghost e) φ := by
  classical
  rw [volumeLog_pairs, volumeLog_pairs, removedBondEnergy, add_sub_assoc, ← sub_div,
    ← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  by_cases he : s(p.1.map Subtype.val, p.2.map Subtype.val) ∈ F
  · have hk : cutCoupling (removeCouplings F K) U ghost s(p.1.map Subtype.val, p.2.map Subtype.val) = 0 := by
      simp only [cutCoupling, removeCouplings, he, ite_true, ite_self]
    simp only [hk, he, ite_true, NNReal.coe_zero, zero_mul, pinned, sub_self]
  · have hk : cutCoupling (removeCouplings F K) U ghost s(p.1.map Subtype.val, p.2.map Subtype.val) =
        cutCoupling K U ghost s(p.1.map Subtype.val, p.2.map Subtype.val) := by
      simp only [cutCoupling, removeCouplings, he, ite_false]
    simp only [he, ite_false, sub_zero, hk]

/-- At fixed multiplicities the normalized atom is the finite bond factor
times the spin expectation of the full-degree monomial and the inverse
Boltzmann factor of the removed interactions. -/
public theorem exact_assignment_spin_integral {V : Type} {U : Finset V} {g : ℝ} (hg : 0 < g)
    (lam : ℝ) (ghost : Bool) (F : Finset (Edge (Option V))) (K : Edge (Option V) → ℝ≥0)
    (n : Current (Option V)) (hn : ∀ e, n e ≠ 0 → e ∈ F) :
    let A : Moment V := fun x => degree n (some x)
    let T (φ : U → ℝ) := monomial U A φ * Real.exp (-removedBondEnergy U ghost F K φ)
    Integrable T (spinLaw g lam U ghost K) ∧
    ((∑' m : {m : Current (Option V) // selectCurrent F m = n},
        currentWeight g lam U ghost K 0 m.val) / currentMass g lam U ghost K 0).toReal =
      (bondWeight (cutCoupling K U ghost) n).toReal * ∫ φ, T φ ∂spinLaw g lam U ghost K := by
  intro A T
  let L := volumeLog g lam U (fun e => cutCoupling K U ghost e)
  let L' := volumeLog g lam U (fun e => cutCoupling (removeCouplings F K) U ghost e)
  let c := singlePartition g lam ^ Fintype.card U
  have hc : 0 < c := pow_pos (singlePartition_pos hg lam) _
  have hL : Integrable (fun φ => Real.exp (L φ)) := integrable_volumeLog (U := U) hg lam _
  have hZ : 0 < ∫ φ, Real.exp (L φ) := integral_exp_pos hL
  have hs : spinLaw g lam U ghost K = volume.tilted L := spinLaw_tilted hg lam ghost K
  have hT (φ : U → ℝ) : Real.exp (L φ) * T φ = Real.exp (L' φ) * monomial U A φ := by
    change Real.exp (L φ) * (monomial U A φ * Real.exp (-removedBondEnergy U ghost F K φ)) = _
    rw [mul_comm (monomial U A φ), ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg,
      removed_volumeLog g lam ghost F K φ]
  have hi : Integrable T (spinLaw g lam U ghost K) := by
    rw [hs, integrable_tilted_iff hL]
    simpa only [smul_eq_mul, hT] using
      integrable_volumeLog_monomial (U := U) hg lam (fun e => cutCoupling (removeCouplings F K) U ghost e) A
  refine ⟨hi, ?_⟩
  have hMass (K' : Edge (Option V) → ℝ≥0) (A' : Moment V) :
      (currentMass g lam U ghost K' A').toReal =
        (∫ φ, Real.exp (volumeLog g lam U (fun e => cutCoupling K' U ghost e) φ) * monomial U A' φ) / c := by
    rw [mass_ofReal hg, ENNReal.toReal_ofReal
      (tsum_nonneg (fun _ => realWeight_nonneg g lam (fun _ => NNReal.coe_nonneg _) A' _)),
      (hasSum_realWeight hg lam (fun e => cutCoupling K' U ghost e) A').tsum_eq]
  have hm0 : (currentMass g lam U ghost K 0).toReal = (∫ φ, Real.exp (L φ)) / c := by
    simpa only [monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] using hMass K 0
  have hmean : (∫ φ, T φ ∂spinLaw g lam U ghost K) =
      (∫ φ, Real.exp (L' φ) * monomial U A φ) / ∫ φ, Real.exp (L φ) := by
    rw [hs, integral_tilted]
    simp_rw [smul_eq_mul, div_eq_mul_inv, mul_right_comm (Real.exp _), hT, integral_mul_const]
  rw [exact_assignment_weight g lam U ghost F K n hn, ENNReal.toReal_div, ENNReal.toReal_mul, hm0,
    hMass (removeCouplings F K) A, hmean]
  change _ * ((∫ φ, Real.exp (L' φ) * monomial U A φ) / c) / ((∫ φ, Real.exp (L φ)) / c) = _
  field_simp [hc.ne', hZ.ne']


/-- On a finite simple collection of ordinary interior edges, the energy
of the removed bonds can be indexed by the chosen edges themselves. -/
public theorem removed_energy_indexed {V : Type} {U : Finset V} {ι : Type*}
    (E : Finset ι) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (u v : ι → U) (hne : ∀ i ∈ E, u i ≠ v i)
    (hinj : Set.InjOn (fun i => s(some (u i).val, some (v i).val)) E)
    (φ : U → ℝ) :
    removedBondEnergy U ghost (E.image (fun i => s(some (u i).val, some (v i).val))) K φ =
      ∑ i ∈ E, (K s(some (u i).val, some (v i).val) : ℝ) * φ (u i) * φ (v i) := by
  classical
  let e (i : ι) := s(some (u i).val, some (v i).val)
  let F := E.image e
  let (g, lam) := ((1 : ℝ), (0 : ℝ))
  have hd := removed_volumeLog g lam ghost F K φ
  change removedBondEnergy U ghost F K φ = _
  rw [show removedBondEnergy U ghost F K φ =
        volumeLog g lam U (fun e => cutCoupling K U ghost e) φ -
        volumeLog g lam U (fun e => cutCoupling (removeCouplings F K) U ghost e) φ by linarith only [hd]]
  unfold volumeLog
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  let w (b : Bond U) := interaction left right (fun a => cutCoupling K U ghost (bondEmbedding U a)) b φ
  have hw (b : Bond U) :
      (interaction left right ((fun e => (cutCoupling K U ghost e : ℝ)) ∘ bondEmbedding U) b φ -
        interaction left right ((fun e => (cutCoupling (removeCouplings F K) U ghost e : ℝ)) ∘
          bondEmbedding U) b φ) = if bondEmbedding U b ∈ F then w b else 0 := by
    unfold interaction w
    simp only [Function.comp_apply]
    by_cases h : bondEmbedding U b ∈ F
    · simp only [cutCoupling, removeCouplings, h, ite_true, ite_self, NNReal.coe_zero,
        zero_mul, sub_zero]
      rfl
    · simp only [cutCoupling, removeCouplings, h, ite_false, sub_self]
  simp_rw [hw]
  rw [← Finset.sum_filter]
  symm
  let mk (i : ι) (hi : i ∈ E) : Bond U :=
    ⟨s(some (u i), some (v i)), fun h => hne i hi (Option.some.inj (Sym2.mk_isDiag_iff.mp h))⟩
  have hmk (i : ι) (hi : i ∈ E) : bondEmbedding U (mk i hi) = e i := rfl
  refine Finset.sum_bij mk ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk i hi ▸ Finset.mem_image_of_mem e hi⟩
  · intro i hi j hj hij
    exact hinj hi hj (show e i = e j by rw [← hmk i hi, ← hmk j hj, hij])
  · intro b hb
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2
    exact ⟨i, hi, (bondEmbedding U).injective ((hmk i hi).trans he)⟩
  · intro i hi
    have hc : cutCoupling K U ghost (e i) = K (e i) := by
      unfold e cutCoupling
      refine ite_eq_left ?_
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact (u i).property
      · exact (v i).property
    have hprod :
        edgeProduct φ (mk i hi).val = pinned φ (left (mk i hi)) * pinned φ (right (mk i hi)) := by
      rw [← edgeProduct_mk, bond_mk_endpoints]
    unfold w interaction
    dsimp only
    rw [← hprod, hmk i hi, hc]
    change _ = _ * (φ (u i) * φ (v i))
    rw [mul_assoc]

end Phi44.Proofs.GPPSLimit.RawExpansion
