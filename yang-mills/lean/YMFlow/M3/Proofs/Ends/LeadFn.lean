module

public import YMFlow.M3.Proofs.Ends.Const
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Misc.PI1
public import YMFlow.Lib.Misc.RL2
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.XQ1

/-!
# l.ends, helper: the continuum line as a family of functions of the size `R⁻²` (B:632)

The coefficients `gcf` of `t⁰, t¹, t²` of `G̊_R(x)` satisfy `gcf_R(x) = R^{-2+2j} gcf_1(x/R)` and are smooth for `x ≠ 0`, so they have the size `R⁻²`
(`gcf_size`); at the displacements of the lattice they grow at most polynomially (`gcf_glob`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open scoped ContDiff

open YMFlow YMFlow.M3
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ}

/-- The coefficient of `t^j` of `G̊_R`, entry `(i,i')`, colours `α`, `β`. -/
@[expose] def gcf (X : Lie N) (i i' : Dir) (α β : LieIdx N) (R : ℝ) (j : Fin 3) (x : Dir → ℝ) : ℝ :=
  (![(1 / (4 * Real.pi ^ 2)) * (if i = i' then (esq x)⁻¹ * (1 : LieEnd N) α β else 0),
    (1 / (4 * Real.pi ^ 2)) * (-(varsig R x * OmegaM i i') * adMat X α β),
    (1 / (4 * Real.pi ^ 2)) * ((-(if i = i' then esq x / 64 + qfrak x * varsig R x / 48 else 0) +
      ((esq x * varsig R x / 4 - esq x / 6) * (OmegaM * OmegaM) i i' + perpV x i * perpV x i' / 12)) * (adMat X * adMat X) α β)] : Fin 3 → ℝ) j

theorem gcirc_entry (X : Lie N) (t R : ℝ) (i i' : Dir) (x : Dir → ℝ) (α β : LieIdx N) :
    Gcirc X t R i i' x α β = ∑ j : Fin 3, t ^ (j : ℕ) * gcf X i i' α β R j x := by
  have hz : ∀ α β, (zfrak X t * zfrak X t) α β = t ^ 2 * (adMat X * adMat X) α β := fun α β => by
    unfold zfrak
    rw [smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul, pow_two]
  have h1 : zfrak X t α β = t * adMat X α β := rfl
  rw [Fin.sum_univ_three]
  unfold Gcirc Scirc gcf
  by_cases q : i = i'
  · simp only [if_pos q, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hz, h1]
    show _ = t ^ 0 * _ + t ^ 1 * _ + t ^ 2 * _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [if_neg q, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hz, h1]
    show _ = t ^ 0 * _ + t ^ 1 * _ + t ^ 2 * _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

theorem varsig_scale {R : ℝ} (hR : 0 < R) (x : Dir → ℝ) : varsig R x = varsig 1 (R⁻¹ • x) := by
  have h := YMFlow.Lib.Misc.varsig_smul (inv_pos.2 hR) R x
  rwa [inv_mul_cancel₀ hR.ne', eq_comm] at h

/-- **Scaling.** -/
theorem gcf_scale (X : Lie N) (i i' : Dir) (α β : LieIdx N) {R : ℝ} (hR : 0 < R) (j : Fin 3) (x : Dir → ℝ) :
    gcf X i i' α β R j x = R⁻¹ ^ 2 * R ^ (2 * (j : ℕ)) * gcf X i i' α β 1 j (R⁻¹ • x) := by
  have hR' := hR.ne'
  unfold gcf
  fin_cases j
  · show (1 / (4 * Real.pi ^ 2)) * _ = R⁻¹ ^ 2 * R ^ 0 * ((1 / (4 * Real.pi ^ 2)) * _)
    rw [YMFlow.Lib.Misc.esq_smul, mul_inv]
    split_ifs
    · field_simp
    · ring
  · show (1 / (4 * Real.pi ^ 2)) * _ = R⁻¹ ^ 2 * R ^ 2 * ((1 / (4 * Real.pi ^ 2)) * _)
    rw [← varsig_scale hR]
    field_simp
  · show (1 / (4 * Real.pi ^ 2)) * _ = R⁻¹ ^ 2 * R ^ 4 * ((1 / (4 * Real.pi ^ 2)) * _)
    rw [← varsig_scale hR, YMFlow.Lib.Misc.esq_smul, Lib.Misc.qfrak_smul, Lib.Misc.perpV_smul, Lib.Misc.perpV_smul]
    split_ifs
    · field_simp
    · field_simp; ring

theorem contDiffAt_varsig {x : Dir → ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (varsig 1) x := by
  have h := YMFlow.Lib.Torus.contDiff_esq.contDiffAt (x := x)
  have h2 : ContDiffAt ℝ ∞ (fun y => Real.log (Real.sqrt (esq y) / 1)) x := by
    refine ContDiffAt.log ((h.sqrt (YMFlow.Lib.Misc.esq_pos hx).ne').div_const 1) ?_
    rw [div_one]
    exact (Real.sqrt_pos.2 (YMFlow.Lib.Misc.esq_pos hx)).ne'
  exact h2

theorem contDiffAt_gcf (X : Lie N) (i i' : Dir) (α β : LieIdx N) (j : Fin 3) {x : Dir → ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (gcf X i i' α β 1 j) x := by
  have he := YMFlow.Lib.Torus.contDiff_esq.contDiffAt (x := x)
  have hv := contDiffAt_varsig hx
  have hq : ContDiffAt ℝ ∞ qfrak x := by unfold qfrak; fun_prop
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun y => perpV y i) x := fun i => by unfold perpV Matrix.mulVec dotProduct; fun_prop
  fin_cases j
  · by_cases q : i = i'
    · have : ContDiffAt ℝ ∞ (fun x => (1 / (4 * Real.pi ^ 2)) * ((esq x)⁻¹ * (1 : LieEnd N) α β)) x :=
        contDiffAt_const.mul ((he.inv (YMFlow.Lib.Misc.esq_pos hx).ne').mul contDiffAt_const)
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by unfold gcf; simp only [if_pos q]; rfl)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by unfold gcf; simp only [if_neg q]; exact mul_zero _)
  · exact contDiffAt_const.mul (((hv.mul contDiffAt_const).neg).mul contDiffAt_const)
  · by_cases q : i = i'
    · have : ContDiffAt ℝ ∞ (fun x => (1 / (4 * Real.pi ^ 2)) * ((-(esq x / 64 + qfrak x * varsig 1 x / 48) +
          ((esq x * varsig 1 x / 4 - esq x / 6) * (OmegaM * OmegaM) i i' + perpV x i * perpV x i' / 12)) * (adMat X * adMat X) α β)) x :=
        contDiffAt_const.mul ((((he.div_const _).add ((hq.mul hv).div_const _)).neg.add
          (((((he.mul hv).div_const _).sub (he.div_const _)).mul contDiffAt_const).add (((hp i).mul (hp i')).div_const _))).mul contDiffAt_const)
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by unfold gcf; simp only [if_pos q]; rfl)
    · have : ContDiffAt ℝ ∞ (fun x => (1 / (4 * Real.pi ^ 2)) * ((-0 +
          ((esq x * varsig 1 x / 4 - esq x / 6) * (OmegaM * OmegaM) i i' + perpV x i * perpV x i' / 12)) * (adMat X * adMat X) α β)) x :=
        contDiffAt_const.mul ((contDiffAt_const.neg.add
          (((((he.mul hv).div_const _).sub (he.div_const _)).mul contDiffAt_const).add (((hp i).mul (hp i')).div_const _))).mul contDiffAt_const)
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by unfold gcf; simp only [if_neg q]; rfl)

/-- The derivatives of `P(x/R)` on the annulus. -/
theorem size_scale {P : (Dir → ℝ) → ℝ} (hP : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ P x) (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x, R / 4 ≤ enorm4 x →
    enorm4 x ≤ 4 * R → ‖iteratedFDeriv ℝ q (fun x => P (R⁻¹ • x)) x‖ ≤ C * R⁻¹ ^ q := by
  have hcpt : IsCompact {y : Dir → ℝ | 1 / 4 ≤ enorm4 y ∧ enorm4 y ≤ 4} := by
    refine (isCompact_closedBall (0 : Dir → ℝ) 4).of_isClosed_subset
      ((isClosed_le continuous_const YMFlow.Lib.Misc.continuous_enorm4).inter (isClosed_le YMFlow.Lib.Misc.continuous_enorm4 continuous_const)) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact (YMFlow.Lib.Poly.norm_le_enorm4 y).trans hy.2
  have hcont : ContinuousOn (iteratedFDeriv ℝ q P) {y : Dir → ℝ | 1 / 4 ≤ enorm4 y ∧ enorm4 y ≤ 4} := fun y hy => by
    have hy0 : y ≠ 0 := fun h => by
      have := hy.1
      rw [h, YMFlow.Lib.Misc.enorm4_zero] at this
      norm_num at this
    exact ((hP y hy0).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun R hR x h1 h2 => ?_⟩
  have hR' : (R⁻¹ : ℝ) ≠ 0 := (inv_pos.2 hR).ne'
  let g : (Dir → ℝ) ≃L[ℝ] (Dir → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ hR')
  have hg : ∀ y, g y = R⁻¹ • y := fun y => rfl
  have e : iteratedFDeriv ℝ q (fun x => P (R⁻¹ • x)) x = (iteratedFDeriv ℝ q P (R⁻¹ • x)).compContinuousLinearMap fun _ => (g : (Dir → ℝ) →L[ℝ] (Dir → ℝ)) := by
    have h := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right g P uniqueDiffOn_univ (x := x) (Set.mem_univ _) q
    rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
    exact h
  have en : enorm4 (R⁻¹ • x) = R⁻¹ * enorm4 x := YMFlow.Lib.Misc.enorm4_smul (inv_pos.2 hR).le x
  have hm : 1 / 4 ≤ enorm4 (R⁻¹ • x) ∧ enorm4 (R⁻¹ • x) ≤ 4 := by
    rw [en, inv_mul_eq_div]
    exact ⟨by rw [le_div_iff₀ hR]; linarith, by rw [div_le_iff₀ hR]; linarith⟩
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgn : ‖(g : (Dir → ℝ) →L[ℝ] (Dir → ℝ))‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hR).le fun y => by
    show ‖R⁻¹ • y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul ((hC _ hm).trans (le_max_left _ _)) (pow_le_pow_left₀ (norm_nonneg _) hgn q) (by positivity) (le_max_right _ _)

/-- **The size of the continuum line.** -/
theorem gcf_size (X : Lie N) (i i' : Dir) (α β : LieIdx N) : HasSizeFun (gcf X i i' α β) fun R => R⁻¹ ^ 2 := by
  refine ⟨fun R hR => by positivity, 0, ?_⟩
  choose C hC h using fun (j : Fin 3) (q : ℕ) => size_scale (P := gcf X i i' α β 1 j) (fun x hx => contDiffAt_gcf X i i' α β j hx) q
  refine ⟨fun q => ∑ j, C j q, fun R hR j x h1 h2 => ?_⟩
  have hR0 : 0 < R := by linarith
  have e : gcf X i i' α β R j = fun x => (R⁻¹ ^ 2 * R ^ (2 * (j : ℕ))) • (fun x => gcf X i i' α β 1 j (R⁻¹ • x)) x := funext fun x => gcf_scale X i i' α β hR0 j x
  have hx0 : R⁻¹ • x ≠ 0 := fun h => by
    have hx : x = 0 := (smul_eq_zero.1 h).resolve_left (inv_pos.2 hR0).ne'
    rw [hx, YMFlow.Lib.Misc.enorm4_zero] at h1
    linarith
  have hc : ContDiffAt ℝ ∞ (fun x => gcf X i i' α β 1 j (R⁻¹ • x)) x := (contDiffAt_gcf X i i' α β j hx0).comp x (by fun_prop)
  rw [e]
  refine ⟨(contDiffAt_const (c := R⁻¹ ^ 2 * R ^ (2 * (j : ℕ)))).mul hc, fun q => ?_⟩
  rw [show (fun x => (R⁻¹ ^ 2 * R ^ (2 * (j : ℕ))) • (fun x => gcf X i i' α β 1 j (R⁻¹ • x)) x) =
      (R⁻¹ ^ 2 * R ^ (2 * (j : ℕ))) • fun x => gcf X i i' α β 1 j (R⁻¹ • x) from rfl,
    iteratedFDeriv_const_smul_apply (hc.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_zero, mul_one,
    Real.rpow_neg hR0.le, Real.rpow_natCast, ← inv_pow]
  refine (mul_le_mul_of_nonneg_left (h j q R hR0 x h1 h2) (by positivity)).trans ?_
  have := Finset.single_le_sum (f := fun j => C j q) (fun j _ => hC j q) (Finset.mem_univ j)
  calc _ = C j q * (R⁻¹ ^ 2 * R⁻¹ ^ q * R ^ (2 * (j : ℕ))) := by ring
    _ ≤ (∑ j, C j q) * (R⁻¹ ^ 2 * R⁻¹ ^ q * R ^ (2 * (j : ℕ))) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-! ## The growth at the displacements of the lattice -/

theorem omega_le (i i' : Dir) : |OmegaM i i'| ≤ 1 := by
  unfold OmegaM; split_ifs <;> simp

theorem perpV_le (x : Dir → ℝ) (i : Dir) : |perpV x i| ≤ 4 * enorm4 x := by
  unfold perpV Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => enorm4 x) fun k _ => ?_).trans (le_of_eq ?_))
  · rw [abs_mul]
    exact (mul_le_mul (omega_le i k) (YMFlow.Lib.Misc.abs_le_enorm4 x k) (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem omega2_le (i i' : Dir) : |(OmegaM * OmegaM) i i'| ≤ 4 := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ => ?_).trans (le_of_eq ?_))
  · rw [abs_mul]
    exact (mul_le_mul (omega_le i k) (omega_le k i') (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- The logarithm at the displacements of the lattice. -/
theorem varsig_le {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : 2 ≤ R) {x : Dir → ℝ} (hx : x = 0 ∨ δ ≤ enorm4 x) :
    |varsig R x| ≤ (R + enorm4 x) * (1 + 1 / δ) := by
  have r0 : 0 ≤ enorm4 x := enorm4_nonneg x
  unfold varsig
  rcases hx with hx | hx
  · rw [show enorm4 x = 0 by rw [hx]; exact YMFlow.Lib.Misc.enorm4_zero, zero_div, Real.log_zero, abs_zero]; positivity
  set r := enorm4 x
  have rp : 0 < r := hδ.trans_le hx
  have Rp : 0 < R := by linarith
  have h0 : 0 ≤ (R + r) * (1 / δ) := by positivity
  rw [abs_le, mul_add, mul_one]
  constructor
  · have h1 : Real.log (R / r) ≤ R / r := Real.log_le_self (by positivity)
    have h2 : R / r ≤ (R + r) * (1 / δ) := by
      rw [mul_one_div]; exact div_le_div₀ (by linarith) (by linarith) hδ hx
    have h3 : Real.log (r / R) = -Real.log (R / r) := by rw [← Real.log_inv, inv_div]
    rw [h3]; linarith
  · have h1 : Real.log (r / R) ≤ r / R := Real.log_le_self (by positivity)
    have h2 : r / R ≤ r := div_le_self r0 (by linarith)
    linarith

/-- The factor of `𝔷²`. -/
theorem quad_le {M D e q s o p p' : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D) (he0 : 0 ≤ e) (he : e ≤ M ^ 2) (hq : |q| ≤ e) (hs : |s| ≤ M * D) (ho : |o| ≤ 4)
    (hp : |p| ≤ 4 * M) (hp' : |p'| ≤ 4 * M) (c : Prop) [Decidable c] :
    |-(if c then e / 64 + q * s / 48 else 0) + ((e * s / 4 - e / 6) * o + p * p' / 12)| ≤ (5 + 5 * D) * M ^ 3 := by
  have M0 : 0 ≤ M := by linarith
  have M23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have T0 : 0 ≤ D * M ^ 3 := by positivity
  have T1 : 0 ≤ M ^ 3 := by positivity
  have hes : |e * s| ≤ D * M ^ 3 := by
    rw [abs_mul, abs_of_nonneg he0]
    exact (mul_le_mul he hs (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hqs : |q * s| ≤ D * M ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul (hq.trans he) hs (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hpp : |p * p'| ≤ 16 * M ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hp hp' (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have b1 : |-(if c then e / 64 + q * s / 48 else 0)| ≤ M ^ 3 + D * M ^ 3 := by
    rw [abs_neg]
    obtain ⟨h1, h2⟩ := abs_le.1 hqs
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; linarith
  have b2 : |(e * s / 4 - e / 6) * o| ≤ D * M ^ 3 + M ^ 3 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hes
    have h3 : |e * s / 4 - e / 6| ≤ D * M ^ 3 / 4 + M ^ 3 / 6 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul]
    refine (mul_le_mul h3 ho (abs_nonneg _) (by linarith)).trans ?_
    linarith
  have b3 : |p * p' / 12| ≤ 2 * M ^ 3 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hpp
    rw [abs_le]; constructor <;> linarith
  refine (abs_add_le _ _).trans ((add_le_add b1 ((abs_add_le _ _).trans (add_le_add b2 b3))).trans ?_)
  linarith

theorem pi_fac {y c : ℝ} (h : |y| ≤ c) : |1 / (4 * Real.pi ^ 2) * y| ≤ c := by
  have hp1 : |1 / (4 * Real.pi ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  rw [abs_mul]
  exact (mul_le_mul hp1 h (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem mat_bd (M : LieEnd N) : ∃ a : ℝ, 0 ≤ a ∧ ∀ α β, |M α β| ≤ a :=
  ⟨∑ α, ∑ β, |M α β|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun α β =>
    (Finset.single_le_sum (f := fun β => |M α β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)).trans
      (Finset.single_le_sum (f := fun α => ∑ β, |M α β|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α))⟩

/-- **The growth of the continuum line** at the displacements `0` and `|x| ≥ δ`. -/
theorem gcf_glob (X : Lie N) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i i' : Dir) (α β : LieIdx N) (R : ℝ) (j : Fin 3) (x : Dir → ℝ), 2 ≤ R →
    (x = 0 ∨ δ ≤ enorm4 x) → |gcf X i i' α β R j x| ≤ C * (R + enorm4 x) ^ 3 := by
  obtain ⟨a, ha0, hae⟩ := mat_bd (adMat X)
  obtain ⟨a2, ha20, ha2e⟩ := mat_bd (adMat X * adMat X)
  have hD0 : 0 ≤ 1 + 1 / δ := by positivity
  have c0 : 0 ≤ 1 / δ ^ 2 := by positivity
  have c1 : 0 ≤ (1 + 1 / δ) * a := mul_nonneg hD0 ha0
  have c2 : 0 ≤ (5 + 5 * (1 + 1 / δ)) * a2 := mul_nonneg (by linarith) ha20
  refine ⟨1 / δ ^ 2 + (1 + 1 / δ) * a + (5 + 5 * (1 + 1 / δ)) * a2, by linarith, fun i i' α β R j x hR hx => ?_⟩
  have hs := varsig_le hδ hR hx
  have hesq : esq x = enorm4 x ^ 2 := YMFlow.Lib.Misc.esq_eq_sq x
  have r0 : 0 ≤ enorm4 x := enorm4_nonneg x
  have esq0 : 0 ≤ esq x := YMFlow.Lib.Misc.esq_nonneg x
  have M1 : 1 ≤ R + enorm4 x := by linarith
  have rM : enorm4 x ≤ R + enorm4 x := by linarith
  have hesq2 : esq x ≤ (R + enorm4 x) ^ 2 := by rw [hesq]; exact pow_le_pow_left₀ r0 rM 2
  have hP := (perpV_le x i).trans (mul_le_mul_of_nonneg_left rM (by norm_num : (0 : ℝ) ≤ 4))
  have hP' := (perpV_le x i').trans (mul_le_mul_of_nonneg_left rM (by norm_num : (0 : ℝ) ≤ 4))
  have hM3 : 0 ≤ (R + enorm4 x) ^ 3 := by positivity
  have M03 : 1 ≤ (R + enorm4 x) ^ 3 := one_le_pow₀ M1
  have M13 : R + enorm4 x ≤ (R + enorm4 x) ^ 3 := le_self_pow₀ M1 (by norm_num)
  unfold gcf
  fin_cases j
  · refine (pi_fac (c := 1 / δ ^ 2 * (R + enorm4 x) ^ 3) ?_).trans (mul_le_mul_of_nonneg_right (by linarith) hM3)
    have h1 : |(1 : LieEnd N) α β| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have h2 : |(esq x)⁻¹| ≤ 1 / δ ^ 2 := by
      rw [abs_of_nonneg (inv_nonneg.2 esq0), hesq]
      rcases hx with hx | hx
      · rw [hx, YMFlow.Lib.Misc.enorm4_zero, zero_pow two_ne_zero, inv_zero]; exact c0
      · rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hx 2)
    split_ifs
    · rw [abs_mul]
      refine (mul_le_mul h2 h1 (abs_nonneg _) c0).trans ?_
      rw [mul_one]; exact le_mul_of_one_le_right c0 M03
    · rw [abs_zero]; positivity
  · refine (pi_fac (c := (1 + 1 / δ) * a * (R + enorm4 x) ^ 3) ?_).trans (mul_le_mul_of_nonneg_right (by linarith) hM3)
    rw [abs_mul, abs_neg, abs_mul]
    refine (mul_le_mul (mul_le_mul hs (omega_le i i') (abs_nonneg _) (by positivity)) (hae α β) (abs_nonneg _) (by positivity)).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left M13 c1)
  · refine (pi_fac (c := (5 + 5 * (1 + 1 / δ)) * a2 * (R + enorm4 x) ^ 3) ?_).trans (mul_le_mul_of_nonneg_right (by linarith) hM3)
    rw [abs_mul]
    refine (mul_le_mul (quad_le M1 hD0 esq0 hesq2 (YMFlow.Lib.Misc.gs_qfrak_le x) hs (omega2_le i i') hP hP' (i = i')) (ha2e α β) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)

end YMFlow.M3.Proofs.Ends
