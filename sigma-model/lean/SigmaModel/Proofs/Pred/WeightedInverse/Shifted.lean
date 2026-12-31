module

public import SigmaModel.Proofs.Pred.WeightedInverse.Finite
public import SigmaModel.Proofs.Pred.WeightedInverse.Uniqueness
public import SigmaModel.Proofs.Drift.Schur.Resolvent
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Shifted plane inverse via symmetric Combes–Thomas, P2:L2405–2409. -/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred ObsFold
open scoped Matrix

private theorem shift_apply (A : Lattice → Lattice → ℝ) (t : ℝ) (x y : Lattice) :
    (A + t • kerOne : Lattice → Lattice → ℝ) x y = A x y + t * kerOne x y := rfl

private theorem shift_abs {L : ℕ} {c B rate : ℝ} {A : Lattice → Lattice → ℝ}
    (hA : PlanePrecision L c B rate A) {t : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) :
    AbsBound (A + t • kerOne) := by
  have ha : AbsBound A := by
    refine ⟨B, B, hB, hB, ?_, ?_⟩
    · simpa [Bg.KernelBound, Real.norm_eq_abs] using hA.2.1
    · simpa [Bg.KernelBound, Real.norm_eq_abs, hA.1] using hA.2.1
  obtain ⟨r, s, hr, hs, hk⟩ := (absBound_one (X := Lattice))
  have hd : AbsBound (fun x y : Lattice => t * kerOne x y) := by
    refine ⟨t*r, t*s, mul_nonneg ht hr, mul_nonneg ht hs, ?_, ?_⟩
    · intro x
      have h := hk.1 x
      simp only [zero_mul, Real.exp_zero, one_mul] at h ⊢
      simpa [norm_mul, abs_of_nonneg ht, tsum_mul_left] using
        And.intro (h.1.mul_left t) (mul_le_mul_of_nonneg_left h.2 ht)
    · intro y
      have h := hk.2 y
      simp only [zero_mul, Real.exp_zero, one_mul] at h ⊢
      simpa [norm_mul, abs_of_nonneg ht, tsum_mul_left] using
        And.intro (h.1.mul_left t) (mul_le_mul_of_nonneg_left h.2 ht)
  exact ha.add hd

private theorem shift_mass {L : ℕ} {c B rate : ℝ} {A : Lattice → Lattice → ℝ}
    (hc : 0 ≤ c) (hA : PlanePrecision L c B rate A) (t : ℝ)
    (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
    (c / (L : ℝ)^2 + t) * (∑' x, f x^2) ≤ planeQuadratic (A + t • kerOne) f := by
  classical
  have hs (x : Lattice) : Summable (fun y => A x y * f y) :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun y hy => by
      have h : f y = 0 := by simpa [Function.mem_support] using hy
      simp [h]
  have ht (x : Lattice) : Summable (fun y => t * kerOne x y * f y) :=
    summable_of_ne_finset_zero (s := {x}) fun y hy => by
      have hn : y ≠ x := by simpa using hy
      simp [kerOne, Ne.symm hn]
  have he (x : Lattice) :
      (∑' y, (A + t • kerOne : Lattice → Lattice → ℝ) x y * f y) =
        (∑' y, A x y * f y) + t * f x := by
    simp only [shift_apply, add_mul, (hs x).tsum_add (ht x)]
    have hd : (∑' y, t * kerOne x y * f y) = t * f x := by
      rw [tsum_eq_single x (fun y hy => by simp [kerOne, Ne.symm hy])]
      simp [kerOne]
    rw [hd]
  have h₁ : Summable (fun x => f x * (∑' y, A x y * f y)) :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun x hx => by
      have h : f x = 0 := by simpa [Function.mem_support] using hx
      simp [h]
  have h₂ : Summable (fun x => t * f x^2) :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun x hx => by
      have h : f x = 0 := by simpa [Function.mem_support] using hx
      simp [h]
  unfold planeQuadratic
  simp only [he, mul_add, show ∀ x, f x * (t * f x) = t * f x^2 by intro x; ring,
    h₁.tsum_add h₂, tsum_mul_left]
  have h := hA.2.2.2 f hf
  have hn : 0 ≤ planeDirichlet f := tsum_nonneg fun _ => sq_nonneg _
  calc
    _ = c * ((∑' x, f x ^ 2) / (L : ℝ)^2) + t * (∑' x, f x^2) := by ring
    _ ≤ _ := add_le_add
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) hc).trans h) le_rfl

private noncomputable def latticePoint (x : Lattice) : ℂ :=
  ⟨(x 0 : ℝ), (x 1 : ℝ)⟩

private theorem point_dist (x y : Lattice) :
    dist (latticePoint x) (latticePoint y) = euclNorm (x - y) := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  simp [latticePoint, euclNorm, pow_two]

private theorem shift_moment {L : ℕ} {c B rate : ℝ} {A : Lattice → Lattice → ℝ}
    (hA : PlanePrecision L c B rate A) (hr : 0 ≤ rate / (L : ℝ)) (t : ℝ)
    (x : Lattice) (s : Finset Lattice) :
    ∑ y ∈ s, euclNorm (x-y)^2 * Real.exp (rate / L * euclNorm (x-y)) *
      |(A + t • kerOne : Lattice → Lattice → ℝ) x y| ≤ B := by
  classical
  let q (y : Lattice) := |A x y| * (stepNorm (x-y) : ℝ)^2 *
    Real.exp (rate / L * stepNorm (x-y))
  have hq := hA.2.2.1 x
  calc
    _ ≤ ∑ y ∈ s, q y := Finset.sum_le_sum (fun y _ => ?_)
    _ ≤ B := (hq.1.sum_le_tsum s (fun y _ => by positivity)).trans hq.2
  by_cases hy : x = y
  · subst y
    simp [euclNorm, stepNorm, q]
  · simp only [shift_apply, kerOne, hy, ↓reduceIte, mul_zero, add_zero]
    have hd := ObsLoads.euclNorm_le_stepNorm (x-y)
    have h := mul_le_mul (show euclNorm (x-y)^2 ≤ (stepNorm (x-y) : ℝ)^2 by
      gcongr; exact Real.sqrt_nonneg _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hd hr)) (Real.exp_pos _).le (by positivity)
    dsimp [q]
    calc
      _ ≤ ((stepNorm (x-y) : ℝ)^2 * Real.exp (rate / L * stepNorm (x-y))) *
        |A x y| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by ring

private theorem real_inverse {A : Lattice → Lattice → ℝ}
    (ha : AbsBound A) {G : Lattice → Lattice → ℂ} {M : ℝ}
    (hb : ∀ x y, ‖G x y‖ ≤ M)
    (hl : ∀ x z, (∑' y, (A x y : ℂ) * G y z) = if x = z then 1 else 0)
    (hr : ∀ x z, (∑' y, G x y * (A y z : ℂ)) = if x = z then 1 else 0) :
    IsPlaneInverse A (fun x y => (G x y).re) := by
  classical
  intro x z
  constructor
  · have hs : Summable (fun y => (A x y : ℂ) * G y z) := by
      apply Summable.of_norm
      refine ((ha.row x).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hb y z) (norm_nonneg _)
    have h := Complex.reCLM.hasSum (hs.hasSum)
    rw [hl] at h
    by_cases hx : x = z <;> simpa [kerOne, hx, Complex.mul_re] using h
  · have hs : Summable (fun y => G x y * (A y z : ℂ)) := by
      apply Summable.of_norm
      refine ((ha.col z).mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _)
    have h := Complex.reCLM.hasSum (hs.hasSum)
    rw [hr] at h
    by_cases hx : x = z <;> simpa [kerOne, hx, Complex.mul_re] using h

/-- An exponential entry bound gives uniformly absolutely summable rows and columns. -/
theorem abs_of_decay {G : Lattice → Lattice → ℝ} {a M : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) (hG : ∀ x y, |G x y| ≤ M * Real.exp (-a * euclNorm (x-y))) :
    AbsBound G := by
  let b (x : Lattice) := M * Real.exp (-a * euclNorm x)
  have hb : Summable b := (DriftSchur.latticeExpSummable a ha).mul_left M
  have hbn (x : Lattice) : 0 ≤ b x := by dsimp [b]; positivity
  let K := ∑' x, b x
  have hK : 0 ≤ K := tsum_nonneg hbn
  refine ⟨K, K, hK, hK, ?_, ?_⟩
  · intro x
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft x)
    have he (y : Lattice) : e y = x - y := by simp [e, sub_eq_add_neg]
    have hs : Summable (fun y => b (x-y)) := by
      simpa only [Function.comp_def, ← he] using e.summable_iff.mpr hb
    have h := hs.of_nonneg_of_le (fun y => abs_nonneg (G x y)) (hG x)
    simp only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
    exact ⟨h, (h.tsum_le_tsum (hG x) hs).trans_eq
      (by simpa only [he] using e.tsum_eq b)⟩
  · intro y
    let e := Equiv.subRight y
    have hs : Summable (fun x => b (x-y)) := e.summable_iff.mpr hb
    have h := hs.of_nonneg_of_le (fun x => abs_nonneg (G x y)) (fun x => hG x y)
    simp only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
    exact ⟨h, (h.tsum_le_tsum (fun x => hG x y) hs).trans_eq (e.tsum_eq b)⟩

end SigmaModel.CutInverse

namespace SigmaModel

open SigmaModel.Pred CutInverse ObsFold

theorem CutPlaneShiftedInverse.proof : CutPlaneShiftedInverse.Stmt := by
  intro c B rate hc hB hr
  let d := min rate (Real.sqrt (c / (2 * (B + 1))))
  have hd : 0 < d := lt_min hr (Real.sqrt_pos.2 (by positivity))
  refine ⟨d/2, 2, half_pos hd, ?_, by norm_num, ?_⟩
  · have := min_le_left rate (Real.sqrt (c / (2 * (B + 1))))
    dsimp [d]
    linarith
  intro L hL A hA t ht
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let m := c / (L : ℝ)^2 + t
  have hm : 0 < m := by dsimp [m]; positivity
  let P := A + t • kerOne
  have hp := shift_abs hA ht hB.le
  let Q (x y : Lattice) : ℂ := (P x y : ℂ)
  let : PseudoMetricSpace Lattice := PseudoMetricSpace.induced latticePoint inferInstance
  have hdist (x y : Lattice) : dist x y = euclNorm (x-y) := point_dist x y
  have hsym (x y : Lattice) : P x y = P y x := by
    simp [P, shift_apply, hA.1 x y, kerOne, eq_comm]
  have hs (x : Lattice) : Summable (fun y => ‖Q x y‖) := by
    simpa only [Q, Complex.norm_real] using hp.row x
  have hh (x y : Lattice) : star (Q y x) = Q x y := by
    simp [Q, hsym y x]
  have hco (s : Finset Lattice) : Bg.IsKernelCoercive (Matrix.of fun x y : s => Q x y) m :=
    complex_section (shift_mass hc.le hA t) s
  have hmoment (x : Lattice) (s : Finset Lattice) :
      ∑ y ∈ s, dist x y ^ 2 * Real.exp (rate / L * dist x y) * ‖Q x y‖ ≤ B := by
    simpa only [Q, P, hdist, Complex.norm_real, Real.norm_eq_abs] using
      shift_moment hA (div_nonneg hr.le hL'.le) t x s
  obtain ⟨G, hG, hl, hright⟩ := DriftSchur.symmetricLatticeInverse Q (rate/L) m B
    (div_pos hr hL') hm hB.le hs hh hco hmoment
  let r := min (rate / L) (Real.sqrt (m / (2 * (B + 1))))
  have hrate : d / L ≤ r := by
    apply le_min
    · exact div_le_div_of_nonneg_right (min_le_left _ _) hL'.le
    · rw [div_le_iff₀ hL']
      have hd' : d ≤ Real.sqrt (c / (2 * (B + 1))) := min_le_right _ _
      have hsq : d ^ 2 ≤ c / (2 * (B + 1)) := by
        calc
          _ ≤ (Real.sqrt (c / (2 * (B + 1))))^2 := by gcongr
          _ = _ := Real.sq_sqrt (by positivity)
      have hsq' := Real.sq_sqrt (show 0 ≤ m / (2 * (B + 1)) by positivity)
      have hmass : c ≤ m * (L : ℝ)^2 := by
        dsimp [m]
        rw [add_mul, div_mul_cancel₀ _ (by positivity)]
        exact le_add_of_nonneg_right (mul_nonneg ht (sq_nonneg _))
      have hbound : d^2 ≤ m / (2 * (B + 1)) * (L : ℝ)^2 := by
        apply hsq.trans
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hmass (by positivity)
      have hsq'' : d^2 ≤ (Real.sqrt (m / (2 * (B + 1))) * (L : ℝ))^2 := by
        rw [mul_pow, hsq']
        exact hbound
      simpa only [abs_of_pos hd, abs_of_nonneg (show 0 ≤
        Real.sqrt (m / (2 * (B + 1))) * (L : ℝ) by positivity)] using sq_le_sq.mp hsq''
  have hdec (x y : Lattice) :
      ‖G x y‖ ≤ 2 / m * Real.exp (-(d/L) * euclNorm (x-y)) := by
    rw [div_eq_mul_inv]
    refine (hG x y).trans ?_
    rw [hdist]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate)
        (Real.sqrt_nonneg _))) (by positivity)
  have hb (x y : Lattice) : ‖G x y‖ ≤ 2 / m :=
    (hdec x y).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hd.le hL'.le)) (Real.sqrt_nonneg _))))
  let C (x y : Lattice) := (G x y).re
  have hi : IsPlaneInverse P C := real_inverse hp hb hl hright
  have hC (x y : Lattice) :
      |C x y| ≤ 2 / m * Real.exp (-(d/L) * euclNorm (x-y)) :=
    (Complex.abs_re_le_norm _).trans (hdec x y)
  have habs := abs_of_decay (div_pos hd hL') (show 0 ≤ 2/m by positivity) hC
  have hbC (x y : Lattice) : |C x y| ≤ 2/m := (Complex.abs_re_le_norm _).trans (hb x y)
  refine ⟨C, hi, ?_, ?_, fun G' hG' ⟨M, hM⟩ => inverse_unique hp habs hi hG' hM⟩
  · have htrans : IsPlaneInverse P (fun x y => C y x) := by
      intro x y
      have hδ : kerOne y x = kerOne x y := by
        by_cases hxy : x = y
        · subst y; rfl
        · simp [kerOne, hxy, Ne.symm hxy]
      constructor
      · rw [← hδ]
        convert (hi y x).2 using 1
        ext w
        rw [hsym x w, mul_comm]
      · rw [← hδ]
        convert (hi y x).1 using 1
        ext w
        rw [hsym w y, mul_comm]
    have he := inverse_unique hp habs hi htrans (fun x y => hbC y x)
    intro x y
    exact (congrFun (congrFun he x) y).symm
  · intro x y
    refine (hC x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have h := DriftHighPrediction.stepNorm_le_two_eucl (x-y)
    apply (le_div_iff₀ hL').2
    calc
      -(d / L) * euclNorm (x-y) * L = -d * euclNorm (x-y) := by field_simp
      _ ≤ -(d/2) * stepNorm (x-y) := by nlinarith

end SigmaModel



