module

public import KPZ.Statements.Strong.Semigroup
public import KPZ.Statements.Foundations.GeneralAnalysis
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.MomentKernels.FreeResolvent
import KPZ.Proofs.Sec08.Resolvent.BlockKernel
import KPZ.Proofs.Sec08.Resolvent
import KPZ.Proofs.Foundations.FormBound

/-!
# Paper 2, Lemma 4.3(ii) for all times

Proof of `KPZ.Strong.SemigroupAllTimes.Stmt`. The proof is that of `moments_partSemigroup_of`
(`KPZ/Proofs/Sec08/MomentKernels/Semigroup.lean`), whose private lemmas are copied here: the
margin (8.10) (`resolventMargin`) gives the form bound with the constant `λ`, and the
Feynman–Kac form bound (`Foundations.feynmanKacFormBound`) gives the norm `e^{λt}` at every time.
The restriction `t ≤ 4` of the statement is used only to bound `e^{λt}` by `e^{4λ}`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Strong


private theorem moments_pairing_sum
    {X I : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] [Fintype I]
    {K : X → X → ℝ≥0∞} (hK : Measurable (fun p : X × X => K p.1 p.2))
    {g : I → X → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    (∫⁻ x, ∫⁻ y, (∑ i, g i x) * K x y * (∑ j, g j y) ∂μ ∂μ) =
      ∑ i, ∑ j, ∫⁻ x, ∫⁻ y, g i x * K x y * g j y ∂μ ∂μ := by
  classical
  have hp (x y : X) :
      (∑ i, g i x) * K x y * (∑ j, g j y) =
        ∑ i, ∑ j, g i x * K x y * g j y := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hm (i j : I) : Measurable (fun p : X × X => g i p.1 * K p.1 p.2 * g j p.2) :=
    (((hg i).comp measurable_fst).mul hK).mul ((hg j).comp measurable_snd)
  have hy (x : X) (i j : I) : Measurable (fun y => g i x * K x y * g j y) :=
    (hm i j).comp (measurable_const.prodMk measurable_id)
  have hx (i j : I) : Measurable (fun x => ∫⁻ y, g i x * K x y * g j y ∂μ) :=
    (hm i j).lintegral_prod_right'
  simp_rw [hp, lintegral_finsetSum _ (fun i _ =>
    Finset.measurable_sum _ (fun j _ => hy _ i j)),
    lintegral_finsetSum _ (fun j _ => hy _ _ j)]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hx i j))]
  exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ (fun j _ => hx i j)

private noncomputable def moments_pairWeight {n : ℕ} (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (x : Fin n → Plane) : ℝ :=
  ∑ e, pairFactor η d l e x ^ 2

private theorem moments_pairWeight_nonneg {n : ℕ} (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (x : Fin n → Plane) : 0 ≤ moments_pairWeight η d l x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem moments_pairWeight_continuous {n : ℕ} (η : Mollifier) {d : ℝ}
    (hd : 0 < d) {l : ℝ≥0∞} (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) :
    Continuous (moments_pairWeight (n := n) η d l) := by
  have he : pairSumPotential η d 1 l = moments_pairWeight (n := n) η d l := by
    funext x
    simpa only [one_mul, moments_pairWeight] using moments_pairSumPotential_eq_sum η 1 hd hl hdl x
  rw [← he]
  exact moments_continuous_pairSumPotential η hd hl n

private noncomputable def moments_pairTest {n : ℕ} (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (f : (Fin n → Plane) → ℝ) (e : {p : Fin n × Fin n // p.1 < p.2}) (x : Fin n → Plane) :
    ℝ≥0∞ :=
  ENNReal.ofReal (pairFactor η d l e x) * ENNReal.ofReal |f x|

private theorem moments_pairTest_measurable {n : ℕ} (η : Mollifier) {d : ℝ} (hd : 0 < d)
    {l : ℝ≥0∞} (hl : 0 < l) {f : (Fin n → Plane) → ℝ} (hf : Continuous f)
    (e : {p : Fin n × Fin n // p.1 < p.2}) : Measurable (moments_pairTest η d l f e) :=
  (resolvent_measurable_pairFactor η hd hl e).mul hf.abs.measurable.ennreal_ofReal

private theorem moments_pairTest_pointwise {n : ℕ} (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (f : (Fin n → Plane) → ℝ) (x : Fin n → Plane) :
    (∑ e, moments_pairTest η d l f e x ^ 2) =
      ENNReal.ofReal (moments_pairWeight η d l x * f x ^ 2) := by
  unfold moments_pairWeight
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_congr rfl
  intro e _
  have hp : 0 ≤ pairFactor η d l e x := Real.sqrt_nonneg _
  rw [moments_pairTest, ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_pow (mul_nonneg hp (abs_nonneg _)), mul_pow, sq_abs]

private theorem moments_pairTest_mass {n : ℕ} (η : Mollifier) {d : ℝ} (hd : 0 < d)
    {l : ℝ≥0∞} (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) {f : (Fin n → Plane) → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∑ e, ∫⁻ x, moments_pairTest η d l f e x ^ 2) =
      ENNReal.ofReal (∫ x, moments_pairWeight η d l x * f x ^ 2) := by
  rw [← lintegral_finsetSum _ (fun e _ => (moments_pairTest_measurable η hd hl hf e).pow_const _)]
  simp_rw [moments_pairTest_pointwise]
  have hcs : HasCompactSupport (fun x => f x ^ 2) := by
    simp_rw [pow_two]
    change HasCompactSupport (f * f)
    exact hfc.mul_right
  have hi : Integrable (fun x => moments_pairWeight η d l x * f x ^ 2) :=
    ((moments_pairWeight_continuous η hd hl hdl).mul (hf.pow 2)).integrable_of_hasCompactSupport
      hcs.mul_left
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x =>
    mul_nonneg (moments_pairWeight_nonneg η d l x) (sq_nonneg _)))).symm

private theorem moments_pairTest_kernel {n : ℕ} (η : Mollifier) {d : ℝ} (hd : 0 < d)
    {l : ℝ≥0∞} (hl : 0 < l) (lam : ℝ) {f : (Fin n → Plane) → ℝ} (hf : Continuous f) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal |moments_pairWeight η d l x * f x| *
        freeResolventKernel lam x y * ENNReal.ofReal |moments_pairWeight η d l y * f y|) =
      ∑ e, ∑ e', ∫⁻ x, ∫⁻ y, moments_pairTest η d l f e x * ENNReal.ofReal (pairFactor η d l e x) *
        freeResolventKernel lam x y * ENNReal.ofReal (pairFactor η d l e' y) *
          moments_pairTest η d l f e' y := by
  let G (e : {p : Fin n × Fin n // p.1 < p.2}) (x : Fin n → Plane) :=
    moments_pairTest η d l f e x * ENNReal.ofReal (pairFactor η d l e x)
  have he (x : Fin n → Plane) : ENNReal.ofReal |moments_pairWeight η d l x * f x| =
      ∑ e, G e x := by
    rw [abs_mul, abs_of_nonneg (moments_pairWeight_nonneg η d l x),
      ENNReal.ofReal_mul (moments_pairWeight_nonneg η d l x)]
    unfold moments_pairWeight
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [ENNReal.ofReal_pow (show 0 ≤ pairFactor η d l e x from Real.sqrt_nonneg _)]
    simp only [G, moments_pairTest, pow_two]
    ac_rfl
  have hm (e : {p : Fin n × Fin n // p.1 < p.2}) : Measurable (G e) :=
    (moments_pairTest_measurable η hd hl hf e).mul (resolvent_measurable_pairFactor η hd hl e)
  simp_rw [he]
  rw [moments_pairing_sum (resolvent_measurable_freeResolvent lam) hm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  simp only [G]
  ac_rfl

private theorem moments_form_of_quadratic {n : ℕ} {lam v : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) {W f : (Fin n → Plane) → ℝ}
    (hWc : Continuous W) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hbound : moments_freeResolventForm lam (fun x => W x * f x) (fun x => W x * f x) ≤
      (∫ x, W x * f x ^ 2) / v) :
    v * (∫ x, W x * f x ^ 2) ≤ ∫ x, moments_freeShift lam f x * f x := by
  let q (x : Fin n → Plane) := W x * f x
  let h := moments_freeShift lam f
  let A : ℝ := ∫ x, W x * f x ^ 2
  let E : ℝ := ∫ x, h x * f x
  have hqc : Continuous q := hWc.mul hf.continuous
  have hqs : HasCompactSupport q := hfc.mul_left
  have hh := (moments_freeShift_smooth hf lam).continuous
  have hhs := moments_freeShift_support hfc lam
  have hqi : Integrable q := hqc.integrable_of_hasCompactSupport hqs
  have hhi : Integrable h := hh.integrable_of_hasCompactSupport hhs
  obtain ⟨B, hB⟩ := hqs.exists_bound_of_continuous hqc
  obtain ⟨D, hD⟩ := hhs.exists_bound_of_continuous hh
  have hE : moments_freeResolventForm lam h h = E := moments_freeResolventForm_apply_shift hlam hf hfc hhi
  have hA : moments_freeResolventForm lam q h = A := by
    rw [moments_freeResolventForm_apply_shift hlam hf hfc hqi]
    simp only [A, q, mul_assoc, ← pow_two]
  have hdiff (x : Fin n → Plane) : ‖h x - v * q x‖ ≤ D + ‖v‖ * B :=
    (norm_sub_le _ _).trans (add_le_add (hD _) (by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)))
  have htest := moments_freeResolventForm_positive (lam := lam)
    (hhi.sub (hqi.const_mul v)) (hh.measurable.sub (measurable_const.mul hqc.measurable)) hdiff
  change 0 ≤ moments_freeResolventForm lam (fun x => h x - v * q x)
    (fun x => h x - v * q x) at htest
  rw [moments_freeResolventForm_difference hlam hhi hqi hh.measurable hqc.measurable hD hB,
    hE, hA] at htest
  change moments_freeResolventForm lam q q ≤ A / v at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (sq_nonneg v)
  have he : v ^ 2 * (A / v) = v * A := by field_simp
  change v * A ≤ E
  linarith only [htest, hmul, he]

/-- **Lemma 4.3(ii) of paper 2, for all times**: norm at most `e^{λt}`. -/
public theorem semigroupAllTimes : SemigroupAllTimes.Stmt := by
  intro η C₀ hC₀
  obtain ⟨lam, c, hlam, hc, hmargin⟩ := resolventMargin η C₀ hC₀
  refine ⟨lam, zero_lt_one.trans_le hlam, ?_⟩
  intro d v hw l hl hdl t ht n hn α f hf
  have hl' : 4 ≤ l := (by norm_num : (4 : ℝ≥0∞) ≤ 8).trans hl
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl'
  have hlam₀ : 0 < lam := zero_lt_one.trans_le hlam
  have hform (g : (Fin n → Plane) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hgc : HasCompactSupport g) :
      (∫ x, pairSumPotential η d v l x * g x ^ 2) ≤ lam * (∫ x, g x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2, (fderiv ℝ g x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2 := by
    let W := moments_pairWeight (n := n) η d l
    let q (x : Fin n → Plane) := W x * g x
    let A : ℝ := ∫ x, W x * g x ^ 2
    have hWc : Continuous W := moments_pairWeight_continuous η hw.d_pos hl₀ hdl
    have hqc : Continuous q := hWc.mul hg.continuous
    have hqs : HasCompactSupport q := hgc.mul_left
    have hqi : Integrable q := hqc.integrable_of_hasCompactSupport hqs
    obtain ⟨B, hB⟩ := hqs.exists_bound_of_continuous hqc
    have hm := (hmargin d v hw l hl' hdl).1 n hn (moments_pairTest η d l g)
      (moments_pairTest_measurable η hw.d_pos hl₀ hg.continuous)
    have hA : 0 ≤ A := integral_nonneg (fun x => mul_nonneg
      (moments_pairWeight_nonneg η d l x) (sq_nonneg _))
    have hBnd : moments_freeResolventForm lam q q ≤ A / v := by
      apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg hA hw.v_pos.le)).mp
      refine (moments_freeResolventForm_le_kernel hlam₀ hqi hqc.measurable hB).trans ?_
      change (∫⁻ x, ∫⁻ y, ENNReal.ofReal |moments_pairWeight η d l x * g x| *
        freeResolventKernel lam x y * ENNReal.ofReal |moments_pairWeight η d l y * g y|) ≤ _
      rw [moments_pairTest_kernel η hw.d_pos hl₀ lam hg.continuous]
      refine hm.trans ?_
      rw [moments_pairTest_mass η hw.d_pos hl₀ hdl hg.continuous hgc]
      change _ ≤ ENNReal.ofReal (A / v)
      rw [show A / v = (1 / v) * A by ring, ENNReal.ofReal_mul (one_div_nonneg.mpr hw.v_pos.le)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_self _ hc.le)) le_rfl
    have henergy := moments_form_of_quadratic hlam₀ hw.v_pos hWc hg hgc hBnd
    have hEval := moments_free_energy (μ := volume) moments_particleDirection hg hgc lam
    simp only [Fintype.sum_prod_type, moments_particleDirection] at hEval
    rw [← hEval]
    have hpot (x : Fin n → Plane) : pairSumPotential η d v l x * g x ^ 2 = v * (W x * g x ^ 2) := by
      rw [moments_pairSumPotential_eq_sum η v hw.d_pos hl₀ hdl, mul_assoc]
      rfl
    simp_rw [hpot, integral_const_mul]
    exact henergy
  have H := Foundations.feynmanKacFormBound n (pairSumPotential η d v l)
    (moments_continuous_pairSumPotential η hw.d_pos hl₀ n).measurable
    (moments_pairSumPotential_bounded η hw.d_pos hw.v_pos.le hl₀ hdl n) lam hform α t ht f hf
  refine H.trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

end KPZ.Strong
