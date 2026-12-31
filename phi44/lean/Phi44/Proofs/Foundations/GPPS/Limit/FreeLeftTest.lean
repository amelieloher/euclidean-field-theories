module

public import Phi44.Proofs.Foundations.GPPS.Limit.SpinTaylor
public import Phi44.Proofs.Foundations.GPPS.Limit.BondDifferences

/-! # Free-state decorrelation of a full spin test from a weakened bond weight -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

@[expose] public def bondSites (E : Finset (Site × Fin 4)) : Finset Site :=
  E.image Prod.fst ∪ E.image (fun e => e.1 + unitVec e.2)

private theorem weakeningLog_poly (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) :
    weakeningLog E w ∈ spinPolynomials := by
  have H (e : Site × Fin 4) :
      (-w e) • ((fun φ : Field => φ e.1) * (fun φ => φ (e.1 + unitVec e.2))) ∈ spinPolynomials :=
    Submodule.smul_mem _ _ (spinPolynomial_mul (spinPolynomial_eval _) (spinPolynomial_eval _))
  convert Submodule.sum_mem spinPolynomials (fun e (_ : e ∈ E) => H e) using 1
  funext φ
  simp only [weakeningLog, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    neg_mul, Finset.sum_neg_distrib, mul_assoc]

public theorem bondValue_le_spinSquares {E : Finset (Site × Fin 4)} {e : Site × Fin 4}
    (he : e ∈ E) (φ : Field) : |bondValue e φ| ≤ spinSquares (bondSites E) φ := by
  classical
  exact abs_spin_pair_le_squares (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e => e.1 + unitVec e.2) he)) φ

public theorem weakeningLog_abs_le (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) (φ : Field) :
    |weakeningLog E w φ| ≤ (∑ e ∈ E, |w e|) * spinSquares (bondSites E) φ := by
  unfold weakeningLog
  rw [abs_neg, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (bondValue_le_spinSquares he φ) (abs_nonneg _)

public theorem weakeningExp_envelope (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) :
    SpinEnvelope (bondSites E) 1 (∑ e ∈ E, |w e|) (fun φ => Real.exp (weakeningLog E w φ)) := by
  refine ⟨zero_le_one, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_, fun φ => ?_⟩
  · unfold weakeningLog
    fun_prop
  · rw [abs_of_nonneg (Real.exp_nonneg _), one_mul]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (weakeningLog_abs_le E w φ))

private theorem free_poly_weakening_mixing (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {f : Field → ℝ} (h : f ∈ spinPolynomials)
    (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) (hw : ∀ e ∈ E, w e ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun a : Site => spinCov (freeState g lam) f
      ((fun φ => Real.exp (weakeningLog E w φ)) ∘ shiftField a)) cofinite (𝓝 0) := by
  let ν := freeState g lam
  let G (a : Site) (φ : Field) := Real.exp (weakeningLog E w (shiftField a φ))
  change Tendsto (fun a => spinCov ν f (G a)) cofinite (𝓝 0)
  have int {f : Field → ℝ} (h : f ∈ spinPolynomials) :
      Integrable f ν ∧ ∀ a, Integrable (fun φ => f φ * G a φ) ν := by
    obtain ⟨_, _, _, hE⟩ := spinPolynomial_envelope h
    exact ⟨hE.integrable hm hf hg lam,
      fun a => (hE.mul ((weakeningExp_envelope E w).shift a)).integrable hm hf hg lam⟩
  induction h using Submodule.span_induction with
  | mem f hf' =>
    obtain ⟨xs, rfl⟩ := hf'
    have hprod (φ : Field) : spinMonomial xs φ = ∏ i : Fin xs.length, φ (xs.get i) := by
      rw [← List.prod_ofFn, spinMonomial]
      exact congrArg List.prod (List.ofFn_getElem_eq_map xs φ).symm
    simpa only [spinCov, G, hprod] using
      free_monomial_weakening_mixing hm hGG hf hg lam xs.get E w hw
  | zero => simp [spinCov]
  | add f k hF hK ih ih' =>
    have H (a : Site) := spinCov_add ν (h := G a) (int hF).1 (int hK).1
      ((int hF).2 a) ((int hK).2 a)
    simpa only [H, add_zero] using ih.add ih'
  | smul k f _ ih =>
    simpa only [spinCov_smul, mul_zero] using ih.const_mul k

private theorem taylorTest_error {M : Field → ℝ} {V : Finset Site} {B C : ℝ}
    (hM : SpinEnvelope V B C M) (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) (n : ℕ) :
    SpinEnvelope (V ∪ bondSites E) (B * (2⁻¹ : ℝ) ^ n) (C + 2 * ∑ e ∈ E, |w e|)
      ((fun φ => M φ * Real.exp (weakeningLog E w φ)) -
        fun φ => M φ * expTaylor n (weakeningLog E w φ)) := by
  classical
  have hh : SpinEnvelope (bondSites E) ((2⁻¹ : ℝ) ^ n) (2 * ∑ e ∈ E, |w e|)
      (fun φ => Real.exp (weakeningLog E w φ) - expTaylor n (weakeningLog E w φ)) := by
    refine ⟨by positivity, mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      ?_, fun φ => ?_⟩
    · unfold weakeningLog expTaylor
      fun_prop
    · refine (expTaylor_error _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (weakeningLog_abs_le _ _ _) (by norm_num)
  convert hM.mul hh using 1
  funext φ
  exact mul_sub _ _ _ |>.symm

/-- A spin polynomial times the full bond exponential decorrelates
from a translated weakened bond weight. -/
public theorem free_full_weakening_mixing (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {M : Field → ℝ} (hM : M ∈ spinPolynomials)
    (E F : Finset (Site × Fin 4)) (w v : Site × Fin 4 → ℝ)
    (hv : ∀ e ∈ F, v e ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun a : Site => spinCov (freeState g lam)
      (fun φ => M φ * Real.exp (weakeningLog E w φ))
      ((fun φ => Real.exp (weakeningLog F v φ)) ∘ shiftField a)) cofinite (𝓝 0) := by
  obtain ⟨V, B, C, h⟩ := spinPolynomial_envelope hM
  let T (n : ℕ) (φ : Field) := M φ * expTaylor n (weakeningLog E w φ)
  have hT (n : ℕ) : T n ∈ spinPolynomials :=
    spinPolynomial_mul hM (spinPolynomial_taylor (weakeningLog_poly E w) n)
  have hrate : Tendsto (fun n : ℕ => B * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |(2⁻¹ : ℝ)| < 1 by norm_num)).const_mul B
  exact free_spinCov_approx_left hm hf hg lam (h.mul (weakeningExp_envelope E w))
    (weakeningExp_envelope F v) T _ hrate (fun n => spinPolynomial_envelope (hT n))
    (taylorTest_error h E w) (fun n => free_poly_weakening_mixing hm hGG hf hg lam (hT n) F v hv)

/-- Translation invariance for the unbounded spin test follows from
translation invariance of its polynomial approximants. -/
public theorem free_full_test_shift (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {M : Field → ℝ} (hM : M ∈ spinPolynomials)
    (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) (a : Site) :
    (∫ φ, M (shiftField a φ) * Real.exp (weakeningLog E w (shiftField a φ)) ∂freeState g lam) =
      ∫ φ, M φ * Real.exp (weakeningLog E w φ) ∂freeState g lam := by
  classical
  obtain ⟨V, B, C, h⟩ := spinPolynomial_envelope hM
  let T (n : ℕ) (φ : Field) := M φ * expTaylor n (weakeningLog E w φ)
  let f (φ : Field) := M φ * Real.exp (weakeningLog E w φ)
  let W := V ∪ bondSites E
  let ν := freeState g lam
  have hT (n : ℕ) : T n ∈ spinPolynomials :=
    spinPolynomial_mul hM (spinPolynomial_taylor (weakeningLog_poly E w) n)
  have hE := h.mul (weakeningExp_envelope E w)
  obtain ⟨Z, _, hZ⟩ := SpinEnvelope.integral_bound hm hf hg lam
    (C + 2 * ∑ e ∈ E, |w e|) W.card
  have hb (n : ℕ) : |(∫ φ, f φ ∂ν) - ∫ φ, T n φ ∂ν| ≤ (B * (2⁻¹ : ℝ) ^ n) * Z := by
    obtain ⟨_, _, _, hN⟩ := spinPolynomial_envelope (hT n)
    rw [← integral_sub (hE.integrable hm hf hg lam) (hN.integrable hm hf hg lam)]
    exact (hZ W le_rfl (taylorTest_error h E w n)).2
  have ha (n : ℕ) : |(∫ φ, f (shiftField a φ) ∂ν) - ∫ φ, T n (shiftField a φ) ∂ν| ≤
      (B * (2⁻¹ : ℝ) ^ n) * Z := by
    obtain ⟨_, _, _, hN⟩ := spinPolynomial_envelope (hT n)
    have H := integral_sub ((hE.shift a).integrable hm hf hg lam) ((hN.shift a).integrable hm hf hg lam)
    simp only [Function.comp_apply] at H
    rw [← H]
    exact (hZ (translateSites W a) (by simp [translateSites]) ((taylorTest_error h E w n).shift a)).2
  have ht n := free_polynomial_shift hm hGG hf hg lam (hT n) a
  change (∫ φ, f (shiftField a φ) ∂ν) = ∫ φ, f φ ∂ν
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  have lim : Tendsto (fun n : ℕ => 2 * ((B * (2⁻¹ : ℝ) ^ n) * Z)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (((tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |(2⁻¹ : ℝ)| < 1 by norm_num)).const_mul B).mul_const Z).const_mul 2
  apply ge_of_tendsto lim
  apply Eventually.of_forall
  intro n
  have htri := abs_sub_le (∫ φ, f (shiftField a φ) ∂ν) (∫ φ, T n φ ∂ν) (∫ φ, f φ ∂ν)
  have ha' := ha n
  rw [ht n] at ha'
  rw [abs_sub_comm (∫ φ, T n φ ∂ν)] at htri
  linarith only [htri, ha', hb n]

end Phi44.Proofs.GPPSLimit
