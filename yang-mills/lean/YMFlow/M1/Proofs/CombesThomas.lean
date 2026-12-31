module

public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

public section

noncomputable section

namespace YMFlow.M1.CombesThomas

open _root_.YMFlow.CombesThomas
open ContinuousLinearMap Filter

variable {I : Set (Link ℤ)}

private theorem entry_apply (A : L2On I →L[ℝ] L2On I) (i j : I) :
    entry A i j = A (lp.single 2 j 1) i := by
  classical
  rw [entry, lp.inner_single_left, real_inner_comm]
  simp

private theorem norm_le_image (Y : L2On I →L[ℝ] L2On I)
    (h : ∀ x, ‖x‖ ^ 2 ≤ inner ℝ x (Y x)) (x : L2On I) : ‖x‖ ≤ ‖Y x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (pow_two _).symm
    _ ≤ inner ℝ x (Y x) := h x
    _ ≤ ‖x‖ * ‖Y x‖ := real_inner_le_norm _ _

private theorem coercive (Y : L2On I →L[ℝ] L2On I)
    (h : ∀ x, ‖x‖ ^ 2 ≤ inner ℝ x (Y x)) : IsCoercive ((innerSL ℝ).comp Y) := by
  refine ⟨1, one_pos, fun x => ?_⟩
  change 1 * ‖x‖ * ‖x‖ ≤ inner ℝ (Y x) x
  simpa only [one_mul, ← pow_two, real_inner_comm (Y x) x] using h x

private def equivalence (Y : L2On I →L[ℝ] L2On I)
    (h : ∀ x, ‖x‖ ^ 2 ≤ inner ℝ x (Y x)) : L2On I ≃L[ℝ] L2On I :=
  (coercive Y h).continuousLinearEquivOfBilin

private theorem equivalence_apply (Y : L2On I →L[ℝ] L2On I)
    (h : ∀ x, ‖x‖ ^ 2 ≤ inner ℝ x (Y x)) (x : L2On I) :
    equivalence Y h x = Y x := by
  apply ext_inner_right ℝ
  intro w
  exact IsCoercive.continuousLinearEquivOfBilin_apply (coercive Y h) x w

private def diagonal (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) :
    L2On I →L[ℝ] L2On I :=
  let v : L2On I → L2On I := fun x =>
    ⟨fun i => w i * x i, (lp.memℓp (|C| • x)).mono' fun i => by
      change ‖w i * x i‖ ≤ ‖|C| * x i‖
      simpa only [Real.norm_eq_abs, abs_mul, abs_abs] using
        mul_le_mul_of_nonneg_right ((hw i).trans (le_abs_self C)) (abs_nonneg (x i))⟩
  ({ toFun := v
     map_add' := fun x y => by ext i; exact mul_add _ _ _
     map_smul' := fun c x => by ext i; exact mul_left_comm _ _ _ } :
      L2On I →ₗ[ℝ] L2On I).mkContinuous |C| fun x => by
    calc
      ‖v x‖ ≤ ‖|C| • x‖ := lp.norm_mono (by norm_num) fun i => by
        change ‖w i * x i‖ ≤ ‖|C| * x i‖
        simpa only [Real.norm_eq_abs, abs_mul, abs_abs] using
          mul_le_mul_of_nonneg_right ((hw i).trans (le_abs_self C)) (abs_nonneg (x i))
      _ = |C| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_abs]

private theorem diagonal_apply (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C)
    (x : L2On I) (i : I) : diagonal w C hw x i = w i * x i := rfl

private theorem diagonal_single (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (j : I) :
    diagonal w C hw (lp.single 2 j 1) = w j • lp.single 2 j 1 := by
  classical
  ext i
  rw [diagonal_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst i; rfl
  · rw [lp.single_apply_ne _ _ _ hij, mul_zero, mul_zero]

private theorem schur_row (A : L2On I →L[ℝ] L2On I) (x : L2On I)
    (s : Finset I) (i : I) (hr : ∑ j ∈ s, |entry A i j| ≤ 1 / 2) :
    ‖A (∑ j ∈ s, lp.single 2 j (x j)) i‖ ^ 2 ≤
      (1 / 2) * ∑ j ∈ s, |entry A i j| * ‖x j‖ ^ 2 := by
  have hv : A (∑ j ∈ s, lp.single 2 j (x j)) i = ∑ j ∈ s, entry A i j * x j := by
    rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change A (lp.single 2 j (x j)) i = _
    have he : x j • lp.single 2 j (1 : ℝ) = lp.single (E := fun _ : I => ℝ) 2 j (x j) := by
      rw [← lp.single_smul]
      congr 1
      exact mul_one _
    rw [← he,
      map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, entry_apply, mul_comm]
  rw [hv, Real.norm_eq_abs, sq_abs]
  exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun j => |entry A i j|) (g := fun j => |entry A i j| * ‖x j‖ ^ 2)
    (fun j _ => abs_nonneg _) (fun j _ => by positivity) (fun j _ => by
      rw [Real.norm_eq_abs]
      apply le_of_eq
      calc
        (entry A i j * x j) ^ 2 = (|entry A i j| * |x j|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]
        _ = _ := by ring)).trans
    (mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun j _ => by positivity))

private theorem schur (A : L2On I →L[ℝ] L2On I)
    (hr : ∀ i (s : Finset I), ∑ j ∈ s, |entry A i j| ≤ 1 / 2)
    (hc : ∀ j (s : Finset I), ∑ i ∈ s, |entry A i j| ≤ 1 / 2) (x : L2On I) :
    ‖A x‖ ≤ (1 / 2) * ‖x‖ := by
  have ht := (A.continuous.tendsto x).comp (lp.hasSum_single (by norm_num) x)
  apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp ht)
  apply Filter.Eventually.of_forall
  intro s
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro t
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc
    _ ≤ ∑ i ∈ t, (1 / 2) * ∑ j ∈ s, |entry A i j| * ‖x j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => schur_row A x s i (hr i s)
    _ = (1 / 2) * ∑ j ∈ s, (∑ i ∈ t, |entry A i j|) * ‖x j‖ ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ (1 / 2) * ∑ j ∈ s, (1 / 2) * ‖x j‖ ^ 2 := by
      gcongr with j _
      exact hc j t
    _ ≤ ((1 / 2) * ‖x‖) ^ 2 := by
      rw [← Finset.mul_sum]
      have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      nlinarith only [h]

private theorem clipped_distance (i j k : Link ℤ) (R : ℕ) :
    (min (ldist i k) R : ℝ) - (min (ldist j k) R : ℝ) ≤ (ldist i j : ℝ) := by
  have ht : ldist i k ≤ ldist i j + ldist j k := pdist_triangle i.1 j.1 k.1
  have hb : min (ldist i k) R ≤ ldist i j + min (ldist j k) R := by
    rcases le_total (ldist j k) R with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans ht
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (Nat.le_add_left _ _)
  have hc : (min (ldist i k) R : ℝ) ≤ (ldist i j : ℝ) + (min (ldist j k) R : ℝ) := by
    exact_mod_cast hb
  linarith only [hc]

private theorem weighted_distance (i j k : Link ℤ) (R : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    |ν * (min (ldist i k) R : ℝ) - ν * (min (ldist j k) R : ℝ)| ≤
      ν * (ldist i j : ℝ) := by
  apply abs_le.mpr
  have hj := clipped_distance j i k R
  rw [ldist_comm j i] at hj
  have hi := clipped_distance i j k R
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hj hν]
  · linarith only [mul_le_mul_of_nonneg_left hi hν]

private theorem exp_sub_one_bound {t s : ℝ} (ht : |t| ≤ s) :
    |Real.exp t - 1| ≤ Real.exp s - 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  apply abs_le.mpr
  refine ⟨?_, by linarith only [Real.exp_le_exp.mpr hu]⟩
  have hp := Real.exp_pos s
  have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : 2 ≤ Real.exp s + Real.exp (-s) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [he, sq_nonneg (Real.exp s - 1)]
  linarith only [hs, Real.exp_le_exp.mpr hl]

private theorem finite_majorant {B : I → ℝ} (hB : ∀ j, 0 ≤ B j)
    (h : ∑' j, ENNReal.ofReal (B j) ≤ 2⁻¹) (s : Finset I) :
    ∑ j ∈ s, B j ≤ 1 / 2 := by
  have hb := (ENNReal.sum_le_tsum (f := fun j => ENNReal.ofReal (B j)) s).trans h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hB j)] at hb
  have he : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hb

private theorem conjugated_entry (Y : L2On I →L[ℝ] L2On I) (a : I → ℝ)
    (C : ℝ) (hp : ∀ i, |Real.exp (a i)| ≤ C)
    (hm : ∀ i, |Real.exp (-a i)| ≤ 1) (i j : I) :
    entry ((diagonal (fun k => Real.exp (a k)) C hp).comp
      (Y.comp (diagonal (fun k => Real.exp (-a k)) 1 hm)) - Y) i j =
      (Real.exp (a i - a j) - 1) * entry Y i j := by
  simp only [entry_apply, sub_apply, lp.coeFn_sub, Pi.sub_apply, comp_apply,
    diagonal_apply, diagonal_single (fun k => Real.exp (-a k)), map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.exp_sub]
  rw [Real.exp_neg]
  ring

private theorem conjugated_lower (Y : L2On I →L[ℝ] L2On I)
    (hY : ∀ x, ‖x‖ ≤ ‖Y x‖) (T : L2On I →L[ℝ] L2On I)
    (hT : ∀ x, ‖(T - Y) x‖ ≤ (1 / 2) * ‖x‖) (x : L2On I) :
    ‖x‖ ≤ 2 * ‖T x‖ := by
  have h := norm_le_insert' (Y x) (T x)
  have hb := hT x
  change ‖T x - Y x‖ ≤ _ at hb
  rw [norm_sub_rev] at hb
  linarith only [h, hb, hY x]

private theorem decay_from_conjugation (Y Z : L2On I →L[ℝ] L2On I)
    (a : I → ℝ) (C : ℝ) (hp : ∀ k, |Real.exp (a k)| ≤ C)
    (hm : ∀ k, |Real.exp (-a k)| ≤ 1) (i j : I) (hj : a j = 0)
    (hYZ : ∀ x, Y (Z x) = x) (hY : ∀ x, ‖x‖ ≤ ‖Y x‖)
    (hD : ∀ x, ‖((diagonal (fun k => Real.exp (a k)) C hp).comp
      (Y.comp (diagonal (fun k => Real.exp (-a k)) 1 hm)) - Y) x‖ ≤
      (1 / 2) * ‖x‖) :
    |entry Z i j| ≤ 2 * Real.exp (-a i) := by
  let E := diagonal (fun k => Real.exp (a k)) C hp
  let F := diagonal (fun k => Real.exp (-a k)) 1 hm
  let T := E.comp (Y.comp F)
  have he (x : L2On I) : F (E x) = x := by
    ext k
    rw [diagonal_apply, diagonal_apply, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  let u : L2On I := lp.single 2 j 1
  have hf : F u = u := by
    dsimp only [u, F]
    rw [diagonal_single, hj, neg_zero, Real.exp_zero, one_smul]
  have htu : T (E (Z u)) = u := by
    change E (Y (F (E (Z u)))) = u
    rw [he, hYZ]
    dsimp only [E, u]
    rw [diagonal_single, hj, Real.exp_zero, one_smul]
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [lp.norm_single (by norm_num), norm_one]
  have hb := conjugated_lower Y hY T hD (E (Z u))
  rw [htu, hu, mul_one] at hb
  have hk := (lp.norm_apply_le_norm (by norm_num) (E (Z u)) i).trans hb
  rw [diagonal_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at hk
  rw [entry_apply, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])

theorem proof : _root_.YMFlow.CombesThomas.Stmt := by
  classical
  intro I Y ν hs hy hν hrow
  let U := equivalence Y hy
  let Z := U.symm.toContinuousLinearMap
  have hYZ (x : L2On I) : Y (Z x) = x := by
    rw [← equivalence_apply Y hy]
    exact U.apply_symm_apply x
  refine ⟨Z, ?_, ?_, ?_⟩
  · ext x : 1
    exact hYZ x
  · ext x : 1
    change U.symm (Y x) = x
    rw [← equivalence_apply Y hy]
    exact U.symm_apply_apply x
  intro i j
  let R := ldist (i : Link ℤ) j
  let a : I → ℝ := fun k => ν * (min (ldist (k : Link ℤ) j) R : ℝ)
  have ha (k : I) : 0 ≤ a k := by dsimp [a]; positivity
  have hp (k : I) : |Real.exp (a k)| ≤ Real.exp (ν * R) := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right (ldist (k : Link ℤ) j) R) hν.le
  have hm (k : I) : |Real.exp (-a k)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr (ha k)
  let E := diagonal (fun k => Real.exp (a k)) (Real.exp (ν * R)) hp
  let F := diagonal (fun k => Real.exp (-a k)) 1 hm
  let T := E.comp (Y.comp F)
  let B : I → I → ℝ := fun k l =>
    |entry Y k l| * (Real.exp (ν * (ldist (k : Link ℤ) l : ℝ)) - 1)
  have hB (k l : I) : 0 ≤ B k l := by
    apply mul_nonneg (abs_nonneg _)
    rw [sub_nonneg, ← Real.exp_zero, Real.exp_le_exp]
    positivity
  have hBs (k l : I) : B k l = B l k := by
    have he : entry Y k l = entry Y l k := by
      unfold entry
      rw [← hs, real_inner_comm]
    unfold B
    rw [he, ldist_comm (k : Link ℤ) l]
  have hD (k l : I) : |entry (T - Y) k l| ≤ B k l := by
    rw [conjugated_entry Y a _ hp hm, abs_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact exp_sub_one_bound (weighted_distance k l j R hν.le)
  have hh (k : I) (s : Finset I) : ∑ l ∈ s, B k l ≤ 1 / 2 :=
    finite_majorant (hB k) (hrow k) s
  have hnorm := schur (T - Y)
    (fun k s => (Finset.sum_le_sum fun l _ => hD k l).trans (hh k s))
    (fun l s => (Finset.sum_le_sum fun k _ => (hD k l).trans_eq (hBs k l)).trans (hh l s))
  have hj : a j = 0 := by
    have hz : ldist (j : Link ℤ) j = 0 := by simp [ldist, pdist, CoordAbs.cabs]
    simp [a, hz]
  have hi : a i = ν * (ldist (i : Link ℤ) j : ℝ) := by simp [a, R]
  simpa only [hi] using
    decay_from_conjugation Y Z a _ hp hm i j hj hYZ (norm_le_image Y hy) hnorm

end YMFlow.M1.CombesThomas
