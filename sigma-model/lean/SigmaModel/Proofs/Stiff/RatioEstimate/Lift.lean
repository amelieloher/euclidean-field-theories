module

public import SigmaModel.Proofs.Stiff.RatioEstimate.Kernel
import SigmaModel.Proofs.Loc.PinLower.FoldedForm
import SigmaModel.Proofs.Drift.OneStep.StripLimit

/-!
# Folding, shortest lifts and affine coefficients, for `ReferenceRatioEstimate`

P2:L2998--L3014. Linearity of the periodisation, a lower bound for the diagonal of a folded
elliptic form, and the strip norm and affine coefficient of a shortest lift.
-/

public section

open scoped ENNReal

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep DriftHighPrediction SigmaModel.Pred Bg Bg.TorusGreenLemmas

/-- Exponential weights give absolute summability. -/
theorem summable_abs_of_weighted {h : ℝ} (hh : 0 ≤ h) {κ : Lattice → ℝ}
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => |κ x|) :=
  hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

/-- Exponential weights give second moments. -/
theorem summable_moment_of_weighted {h : ℝ} (hh : 0 < h) {κ : Lattice → ℝ}
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => (x 0 : ℝ) ^ 2 * κ x) := by
  refine Summable.of_norm_bounded (hs.mul_left (2 / h ^ 2)) fun x => ?_
  have h0 : |(x 0 : ℝ)| ≤ latticeSize x :=
    Finset.single_le_sum (f := fun i => |(x i : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ 0)
  have hn : 0 ≤ latticeSize x := (abs_nonneg _).trans h0
  have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg hh.le hn)
  have h1 : (x 0 : ℝ) ^ 2 ≤ 2 / h ^ 2 * Real.exp (h * latticeSize x) := by
    have h2 : (x 0 : ℝ) ^ 2 ≤ latticeSize x ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hh 2)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg h), mul_nonneg hh.le hn]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc (x 0 : ℝ) ^ 2 * |κ x|
      ≤ (2 / h ^ 2 * Real.exp (h * latticeSize x)) * |κ x| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = 2 / h ^ 2 * (|κ x| * Real.exp (h * latticeSize x)) := by ring

theorem driftAffine_add {f g : Lattice → ℝ} (hf : Summable (fun x => (x 0 : ℝ) ^ 2 * f x))
    (hg : Summable (fun x => (x 0 : ℝ) ^ 2 * g x)) :
    driftAffine (fun x => f x + g x) = driftAffine f + driftAffine g := by
  unfold driftAffine
  rw [show (fun x : Lattice => (x 0 : ℝ) ^ 2 * (f x + g x)) =
      fun x => (x 0 : ℝ) ^ 2 * f x + (x 0 : ℝ) ^ 2 * g x from funext fun x => mul_add _ _ _,
    hf.tsum_add hg]
  ring

theorem driftAffine_const_mul (c : ℝ) (f : Lattice → ℝ) :
    driftAffine (fun x => c * f x) = c * driftAffine f := by
  unfold driftAffine
  simp only [mul_left_comm _ c, tsum_mul_left]
  ring

private theorem fiber_summable {R : ℕ} {f : Lattice → ℝ} (hf : Summable (fun x => |f x|))
    (x y : Site R R) :
    Summable (fun z : {z : Lattice // (Periods.square R R).proj z = y} =>
      f ((z : Lattice) - (Periods.square R R).lift x)) := by
  have hinj : Function.Injective
      (fun z : {z : Lattice // (Periods.square R R).proj z = y} =>
        (z : Lattice) - (Periods.square R R).lift x) :=
    fun _ _ hab => Subtype.ext (sub_left_injective hab)
  exact hf.of_abs.comp_injective hinj

theorem planeFold_add {R : ℕ} {f g : Lattice → ℝ} (hf : Summable (fun x => |f x|))
    (hg : Summable (fun x => |g x|)) (x y : Site R R) :
    planeFold R (convKer fun z => f z + g z) x y =
      planeFold R (convKer f) x y + planeFold R (convKer g) x y :=
  (fiber_summable hf x y).tsum_add (fiber_summable hg x y)

theorem planeFold_sub {R : ℕ} {f g : Lattice → ℝ} (hf : Summable (fun x => |f x|))
    (hg : Summable (fun x => |g x|)) (x y : Site R R) :
    planeFold R (convKer fun z => f z - g z) x y =
      planeFold R (convKer f) x y - planeFold R (convKer g) x y :=
  (fiber_summable hf x y).tsum_sub (fiber_summable hg x y)

theorem planeFold_const_mul {R : ℕ} (c : ℝ) (f : Lattice → ℝ) (x y : Site R R) :
    planeFold R (convKer fun z => c * f z) x y = c * planeFold R (convKer f) x y :=
  tsum_mul_left

/-- The diagonal of a folded elliptic form is bounded below, uniformly in the period. -/
theorem planeFold_diagonal_lower {s : ℕ} [NeZero s] (hs2 : 2 ≤ s) {F : FormClass}
    {κ : Lattice → ℝ} (hκ : IsForm F κ) (hs : Summable (fun z => |κ z|))
    (he : ∀ z, κ (-z) = κ z) :
    4 * F.lower ≤ planeFold s (convKer κ) 0 0 := by
  classical
  have : Fact (1 < s) := ⟨hs2⟩
  let T := planeFold s (convKer κ)
  have hsym (k x : Site s s) : rectWave k x = rectWave x k := wave_symm k x
  have hsum (y : Site s s) :
      ∑ k : Site s s, rectWave k y = if y = 0 then ((s : ℝ) * s : ℂ) else 0 := by
    rw [Finset.sum_congr rfl fun k _ => hsym k y]
    exact wave_sum y
  have h1 : ∑ k : Site s s, ∑ y, (T 0 y : ℂ) * rectWave k y =
      ∑ k : Site s s, (formSymbol κ (torusMomentum k) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := LocPin.fold_eigen hs he k (0 : Site s s)
    rw [show rectWave k (0 : Site s s) = 1 by rw [hsym, zero_wave], mul_one] at h
    exact h
  have h2 : ∑ k : Site s s, ∑ y, (T 0 y : ℂ) * rectWave k y =
      (T 0 0 : ℂ) * ((s : ℝ) * s : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    exact ite_eq_left (Finset.mem_univ _)
  have h3 : (T 0 0) * ((s : ℝ) * s) = ∑ k : Site s s, formSymbol κ (torusMomentum k) := by
    exact_mod_cast h2.symm.trans h1
  have hstep (i : Fin 2) : step s s i ≠ 0 := by
    fin_cases i
    · exact fun h => one_ne_zero (congrArg Prod.fst h)
    · exact fun h => one_ne_zero (congrArg Prod.snd h)
  have homega : ∑ k : Site s s, latticeSymbol (torusMomentum k) = 4 * ((s : ℝ) * s) := by
    have hi (i : Fin 2) : ∑ k : Site s s, (rectWave k (step s s i)).re = 0 := by
      rw [← Complex.re_sum, hsum, ite_eq_right (hstep i), Complex.zero_re]
    simp_rw [LocPin.symbol_eq_omega, omega_eq_steps]
    rw [Finset.sum_comm]
    have h2 (i : Fin 2) : ∑ k : Site s s, (2 - 2 * (rectWave k (step s s i)).re) =
        2 * ((s : ℝ) * s) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hi, mul_zero, sub_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, site_card, mul_comm]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Fin.sum_univ_two]
    ring
  have hπ (k : Site s s) (μ : Fin 2) : |torusMomentum k μ| ≤ Real.pi := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
    have h (a : ZMod s) : |2 * Real.pi * (a.valMinAbs : ℝ) / s| ≤ Real.pi := by
      have ha : 2 * |(a.valMinAbs : ℝ)| ≤ s := by
        have h0 := ZMod.natAbs_valMinAbs_le a
        have h1 : 2 * a.valMinAbs.natAbs ≤ s := by omega
        have h2 : (2 : ℝ) * (a.valMinAbs.natAbs : ℝ) ≤ s := by exact_mod_cast h1
        rwa [Nat.cast_natAbs, Int.cast_abs] at h2
      rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hs0, div_le_iff₀ hs0]
      nlinarith [Real.pi_pos]
    fin_cases μ
    · exact h k.1
    · exact h k.2
  have h4 : F.lower * (4 * ((s : ℝ) * s)) ≤ (T 0 0) * ((s : ℝ) * s) := by
    rw [h3, ← homega, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (hκ.elliptic _ (hπ k)).1
  have hs0 : (0 : ℝ) < (s : ℝ) * s := by
    have : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
    positivity
  exact le_of_mul_le_mul_right (by nlinarith) hs0

/-- The strip norm and the affine coefficient of a shortest lift with decaying entries. -/
theorem shortestLift_bounds {s : ℕ} [NeZero s] {D : Matrix (Site s s) (Site s s) ℝ}
    {M σ h : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (hσ : 4 * h ≤ σ)
    (hD : ∀ z, |D 0 z| ≤ M * Real.exp (-σ * siteDist 0 z)) :
    driftStripNorm (fun y => shortestLift s D 0 y) h ≤
        ENNReal.ofReal (M * latticeExpSum (σ - 2 * h)) ∧
      Summable (fun y : Lattice => (y 0 : ℝ) ^ 2 * shortestLift s D 0 y) ∧
      |driftAffine (fun y => shortestLift s D 0 y)| ≤
        M * (4 / σ ^ 2 * latticeExpSum (σ / 2)) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hentry (y : Lattice) : |shortestLift s D 0 y| ≤ M * Real.exp (-σ * euclNorm y) := by
    unfold shortestLift
    simp only [sub_zero]
    split_ifs with hy
    · have h1 : (Periods.square s s).proj (0 : Lattice) = 0 := map_zero _
      rw [h1, abs_div, Nat.abs_cast]
      have hdiv (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : a / (n : ℝ) ≤ a := by
        cases n with
        | zero => simpa using ha
        | succ n => exact div_le_self ha (by simp)
      refine (hdiv _ (abs_nonneg _) _).trans ((hD _).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
      have h2 : euclNorm y ≤ (siteDist 0 ((Periods.square s s).proj y) : ℝ) := by
        rw [← hy]
        exact (ObsEdgeLift.euclNorm_le_size y).trans_eq
          (by simp [ObsEdgeLift.latticeSize, stepNorm, Fin.sum_univ_two, Nat.cast_natAbs])
      nlinarith [mul_le_mul_of_nonneg_left h2 hσ0.le]
    · rw [abs_zero]
      positivity
  have hmom (y : Lattice) : ‖(y 0 : ℝ) ^ 2 * shortestLift s D 0 y‖ ≤
      8 * M / σ ^ 2 * Real.exp (-(σ / 2) * euclNorm y) := by
    have hn : 0 ≤ euclNorm y := Real.sqrt_nonneg _
    have h0 : (y 0 : ℝ) ^ 2 ≤ euclNorm y ^ 2 := by
      rw [euclNorm, Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg (half_pos hσ0).le hn)
    have h1 : (y 0 : ℝ) ^ 2 ≤ 8 / σ ^ 2 * Real.exp (σ / 2 * euclNorm y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hσ0 2)]
      nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg σ), mul_nonneg hσ0.le hn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (y 0 : ℝ) ^ 2 * |shortestLift s D 0 y|
        ≤ (8 / σ ^ 2 * Real.exp (σ / 2 * euclNorm y)) * (M * Real.exp (-σ * euclNorm y)) :=
          mul_le_mul h1 (hentry y) (abs_nonneg _) (by positivity)
      _ = 8 * M / σ ^ 2 * (Real.exp (σ / 2 * euclNorm y) * Real.exp (-σ * euclNorm y)) := by
          ring
      _ = 8 * M / σ ^ 2 * Real.exp (-(σ / 2) * euclNorm y) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hg : Summable (fun y => 8 * M / σ ^ 2 * Real.exp (-(σ / 2) * euclNorm y)) :=
    (lattice_exp_summable (half_pos hσ0)).mul_left _
  refine ⟨DriftMapOneStepBounds.stripNorm_of_decay hh (by linarith) hM hentry,
    hg.of_norm_bounded hmom, ?_⟩
  have hf : Summable (fun y : Lattice => ‖(y 0 : ℝ) ^ 2 * shortestLift s D 0 y‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hmom
  have h1 := (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hmom hg)
  rw [tsum_mul_left, Real.norm_eq_abs] at h1
  unfold driftAffine
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine h1.trans_eq ?_
  change 8 * M / σ ^ 2 * latticeExpSum (σ / 2) = _
  ring

end SigmaModel.ReferenceRatioEstimate
