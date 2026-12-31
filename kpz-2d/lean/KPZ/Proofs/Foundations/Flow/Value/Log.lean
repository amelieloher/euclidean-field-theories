module

public import KPZ.Statements.Foundations.Interpolation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic substitution for path masses

The normalization in the proof of Lemma 5.2 replaces the path mass by its
logarithm. The positive mass and its inverse control all derivatives used in
the interpolation identity.
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace KPZ.Foundations.Value

@[expose] def logMass {k : ℕ} (m : Fin k → ℝ) : Fin k → ℝ := fun a => Real.log (m a)

private theorem open_positive (k : ℕ) : IsOpen {m : Fin k → ℝ | ∀ a, 0 < m a} := by
  simpa only [Set.pi, Set.mem_univ, true_implies, Set.mem_Ioi] using
    (isOpen_set_pi (ι := Fin k) Set.finite_univ (fun _ _ => isOpen_Ioi (a := (0 : ℝ))))

theorem logMass_contDiffOn (k : ℕ) :
    ContDiffOn ℝ 3 (@logMass k) {m | ∀ a, 0 < m a} := by
  apply contDiffOn_pi.mpr
  intro a m hm
  exact ((Real.contDiffAt_log.mpr (ne_of_gt (hm a))).comp m
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a).contDiff.contDiffAt).contDiffWithinAt

private theorem log_deriv_two {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 Real.log x = -(x⁻¹ ^ 2) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [Real.deriv_log', one_mul, div_eq_mul_inv, inv_pow, neg_mul, mul_one] using
    (hasDerivAt_inv hx.ne').deriv

private theorem log_deriv_three {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 Real.log x = 2 * x⁻¹ ^ 3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have he : (iteratedDeriv 2 Real.log) =ᶠ[𝓝 x] fun y : ℝ => -(y⁻¹ ^ 2) :=
    mem_of_superset (Ioi_mem_nhds hx) fun _ hy => log_deriv_two hy
  rw [he.deriv_eq]
  have hd : HasDerivAt (fun y : ℝ => -(y⁻¹ ^ 2)) _ x :=
    ((hasDerivAt_inv hx.ne').pow 2).neg
  rw [hd.deriv]
  rw [inv_pow]
  ring

private theorem log_deriv_bound {x A : ℝ} (hx : 0 < x) (hA : 1 ≤ A)
    (hxA : x⁻¹ ≤ A) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    |iteratedDeriv j Real.log x| ≤ (2 * A) ^ j := by
  have hi : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  have h2A : A ≤ 2 * A := by linarith
  have hpow (j : ℕ) : x⁻¹ ^ j ≤ A ^ j := pow_le_pow_left₀ hi hxA _
  interval_cases j
  · rw [iteratedDeriv_one, Real.deriv_log, abs_of_nonneg hi, pow_one]
    exact hxA.trans h2A
  · rw [log_deriv_two hx, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact (hpow 2).trans (pow_le_pow_left₀ (by linarith) h2A _)
  · rw [log_deriv_three hx, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * A ^ 3 := by gcongr
      _ ≤ (2 * A) ^ 3 := by rw [mul_pow]; norm_num; gcongr; norm_num

private theorem logMass_deriv_bound {k j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3)
    {m : Fin k → ℝ} (hm : ∀ a, 0 < m a) {A : ℝ} (hA : 1 ≤ A)
    (hi : ∀ a, (m a)⁻¹ ≤ A) :
    ‖iteratedFDeriv ℝ j logMass m‖ ≤ (2 * A) ^ j := by
  have hc := (logMass_contDiffOn k).contDiffAt ((open_positive k).mem_nhds hm)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  let L : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have he := L.iteratedFDeriv_comp_left hc (i := j) (by exact_mod_cast hj')
  have hp := L.iteratedFDerivWithin_comp_right (f := Real.log) (s := Ioi 0) (n := (3 : ℕ∞ω)) (i := j)
    (fun z hz => (Real.contDiffAt_log.mpr (ne_of_gt hz)).contDiffWithinAt)
    isOpen_Ioi.uniqueDiffOn (isOpen_Ioi.preimage L.continuous).uniqueDiffOn
    (show L m ∈ Ioi 0 from hm a)
    (by exact_mod_cast hj')
  have hm' : L m ∈ Ioi 0 := hm a
  rw [iteratedFDerivWithin_of_isOpen _ (isOpen_Ioi.preimage L.continuous) hm' ,
    iteratedFDerivWithin_of_isOpen _ isOpen_Ioi hm'] at hp
  have ha : iteratedFDeriv ℝ j logMass m u a =
      iteratedFDeriv ℝ j Real.log (m a) (fun i => u i a) := by
    exact (congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin k → ℝ) ℝ => D u)
      (he.symm.trans hp))
  rw [ha]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j Real.log (m a)‖ * ∏ i, ‖u i a‖ :=
      (iteratedFDeriv ℝ j Real.log (m a)).le_opNorm _
    _ ≤ _ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      gcongr with i
      · exact log_deriv_bound (hm a) hA (hi a) hj hj'
      · exact norm_le_pi_norm (u i) a

theorem logMass_comp (k : ℕ) {G : (Fin k → ℝ) → ℝ} (hG : ContDiff ℝ 3 G)
    (hGrowth : ∃ C N : ℝ, ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j G y‖ ≤
      C * Real.exp (N * ‖y‖)) :
    ContDiffOn ℝ 3 (G ∘ logMass) {m | ∀ a, 0 < m a} ∧
    ∃ (C : ℝ) (N : ℕ), ∀ j ≤ 3, ∀ m : Fin k → ℝ, (∀ a, 0 < m a) →
      ‖iteratedFDeriv ℝ j (G ∘ logMass) m‖ ≤ C * (1 + ∑ a, (m a + (m a)⁻¹)) ^ N := by
  have hc := hG.contDiffOn.comp (logMass_contDiffOn k) (t := univ) (mapsTo_univ _ _)
  refine ⟨hc, ?_⟩
  obtain ⟨C, N, hbound⟩ := hGrowth
  let p : ℕ := ⌈max N 0⌉₊
  have hp : N ≤ (p : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  refine ⟨48 * |C|, p + 3, ?_⟩
  intro j hj m hm
  let A := 1 + ∑ a, (m a + (m a)⁻¹)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => add_nonneg (hm a).le (inv_nonneg.mpr (hm a).le))
  have hma (a : Fin k) : m a + (m a)⁻¹ ≤ A :=
    (Finset.single_le_sum (f := fun b => m b + (m b)⁻¹)
      (fun b _ => add_nonneg (hm b).le (inv_nonneg.mpr (hm b).le)) (Finset.mem_univ a)).trans (by dsimp [A]; linarith)
  have hInv (a : Fin k) : (m a)⁻¹ ≤ A := (le_add_of_nonneg_left (hm a).le).trans (hma a)
  have hExp : Real.exp ‖logMass m‖ ≤ A := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by linarith : 0 < A), Real.log_exp]
    apply (pi_norm_le_iff_of_nonneg (Real.log_nonneg hA)).mpr
    intro a
    rw [Real.norm_eq_abs, abs_le]
    change -Real.log A ≤ Real.log (m a) ∧ Real.log (m a) ≤ Real.log A
    constructor
    · rw [← neg_le_neg_iff, neg_neg, ← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr (hm a)) (hInv a)
    · exact Real.log_le_log (hm a)
        ((le_add_of_nonneg_right (inv_nonneg.mpr (hm a).le)).trans (hma a))
  have hGbound (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i G (logMass m)‖ ≤ |C| * A ^ p :=
    calc
      _ ≤ C * Real.exp (N * ‖logMass m‖) := hbound i (hi.trans hj) _
      _ ≤ |C| * Real.exp ((p : ℝ) * ‖logMass m‖) := by
        gcongr
        exact le_abs_self C
      _ ≤ _ := by
        rw [mul_comm (p : ℝ), Real.exp_mul, Real.rpow_natCast]
        gcongr
  rw [← iteratedFDerivWithin_of_isOpen j (open_positive k) hm]
  have hb := norm_iteratedFDerivWithin_comp_le (g := G) (f := logMass)
    hG.contDiffOn (logMass_contDiffOn k) (by exact_mod_cast hj)
    uniqueDiffOn_univ (open_positive k).uniqueDiffOn (mapsTo_univ _ _) hm
    (fun i hi => by simpa only [iteratedFDerivWithin_univ] using hGbound i hi)
    (fun i hi hi' => by
      rw [iteratedFDerivWithin_of_isOpen _ (open_positive k) hm]
      exact logMass_deriv_bound hi (hi'.trans hj) hm hA hInv)
  refine hb.trans ?_
  calc
    _ ≤ 6 * (|C| * A ^ p) * (2 * A) ^ 3 := by
      gcongr
      · exact_mod_cast (Nat.factorial_le hj)
      · linarith
    _ = _ := by rw [mul_pow, pow_add]; ring

private def logMassDerivative {k : ℕ} (m : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun a => (m a)⁻¹ • ContinuousLinearMap.proj a

private theorem hasFDerivAt_logMass {k : ℕ} {m : Fin k → ℝ} (hm : ∀ a, 0 < m a) :
    HasFDerivAt logMass (logMassDerivative m) m := by
  apply hasFDerivAt_pi.mpr
  intro a
  exact (Real.hasDerivAt_log (hm a).ne').comp_hasFDerivAt m (hasFDerivAt_apply a m)

private theorem logMassDerivative_single {k : ℕ} (m : Fin k → ℝ) (a : Fin k) :
    logMassDerivative m (Pi.single a 1) = (m a)⁻¹ • Pi.single a 1 := by
  classical
  ext i
  by_cases hi : i = a
  · subst i
    simp [logMassDerivative]
  · simp [logMassDerivative, Pi.single_eq_of_ne hi]

theorem fderiv_logMass_comp {k : ℕ} {G : (Fin k → ℝ) → ℝ} (hG : ContDiff ℝ 3 G)
    {m : Fin k → ℝ} (hm : ∀ a, 0 < m a) (a : Fin k) :
    fderiv ℝ (G ∘ logMass) m (Pi.single a 1) =
      (m a)⁻¹ * fderiv ℝ G (logMass m) (Pi.single a 1) := by
  have hd := (hG.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    (x := logMass m)
  rw [(hd.comp m (hasFDerivAt_logMass hm)).fderiv, ContinuousLinearMap.comp_apply,
    logMassDerivative_single, map_smul, smul_eq_mul]

theorem iteratedFDeriv_two_logMass_comp {k : ℕ} {G : (Fin k → ℝ) → ℝ}
    (hG : ContDiff ℝ 3 G) {m : Fin k → ℝ} (hm : ∀ a, 0 < m a) (a b : Fin k) :
    iteratedFDeriv ℝ 2 (G ∘ logMass) m ![Pi.single a 1, Pi.single b 1] =
      (m a)⁻¹ * (m b)⁻¹ * iteratedFDeriv ℝ 2 G (logMass m) ![Pi.single a 1, Pi.single b 1] -
      (if a = b then (m a)⁻¹ ^ 2 * fderiv ℝ G (logMass m) (Pi.single b 1) else 0) := by
  classical
  let ea : Fin k → ℝ := Pi.single a 1
  let eb : Fin k → ℝ := Pi.single b 1
  have hdf : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he : (fun z => fderiv ℝ (G ∘ logMass) z eb) =ᶠ[𝓝 m]
      fun z => (z b)⁻¹ * fderiv ℝ G (logMass z) eb :=
    mem_of_superset ((open_positive k).mem_nhds hm) fun z hz => fderiv_logMass_comp hG hz b
  have hProj : HasFDerivAt (𝕜 := ℝ) (fun z : Fin k → ℝ => z b) (ContinuousLinearMap.proj b) m :=
    hasFDerivAt_apply b m
  have hInv := (hasDerivAt_inv (hm b).ne').comp_hasFDerivAt m hProj
  have hConst : HasFDerivAt (𝕜 := ℝ) (fun _ : (Fin k → ℝ) => eb) 0 m := hasFDerivAt_const _ _
  have hEval := (hdf.differentiableAt.hasFDerivAt.comp m (hasFDerivAt_logMass hm)).clm_apply hConst
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (G ∘ logMass)) m ea eb = _
  have hdc : DifferentiableAt ℝ (fderiv ℝ (G ∘ logMass)) m :=
    ((hG.contDiffAt.comp m ((logMass_contDiffOn k).contDiffAt
      ((open_positive k).mem_nhds hm))).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hd_eq : fderiv ℝ (fun z => fderiv ℝ (G ∘ logMass) z eb) m ea =
      fderiv ℝ (fderiv ℝ (G ∘ logMass)) m ea eb := by
    rw [fderiv_clm_apply hdc (differentiableAt_const (c := eb))]
    simp
  rw [← hd_eq, he.fderiv_eq]
  have hProd := (hInv.mul hEval).fderiv
  change fderiv ℝ (fun z => (z b)⁻¹ * fderiv ℝ G (logMass z) eb) m = _ at hProd
  rw [hProd]
  have hLa : logMassDerivative m ea = (m a)⁻¹ • ea :=
    logMassDerivative_single m a
  by_cases hab : a = b
  · subst b
    simp [hLa, ea, eb, inv_pow]
    ring
  · simp [hLa, ea, eb, hab]
    ring

end KPZ.Foundations.Value
