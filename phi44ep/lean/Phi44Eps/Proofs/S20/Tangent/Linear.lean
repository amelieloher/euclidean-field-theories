module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.Foundations.Forced.LinearOrder
import Phi44Eps.Proofs.Foundations.Tangent.Linear
import Phi44Eps.Proofs.S9.Tangent.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear equations for matrices from the time `s` on

Paper `paper/phi44eps.tex`, e.lower.tangent (line 8908). `Solves M s a U` is the integral equation `U(t) = 1 + ∫ₛᵗ (a U + M U)` for `t ≥ s`. The number `a` can be changed by the factor `e^{b(t-s)}`
(`Solves.gauge`), there is exactly one solution (`exists_solves`, `Solves.unique`), and for a matrix `M` with nonnegative entries that are at most those of a convolution `M̄` the solution lies between `0` and
`e^{a(t-s)} exp ∫ₛᵗ M̄` (`Solves.bounds`).
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.LowerTangent

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `U(t) = 1 + ∫ₛᵗ (a U + M U)` for `t ≥ s`, with continuous entries. -/
structure Solves (M : ℝ → Matrix X X ℝ) (s a : ℝ) (U : ℝ → Matrix X X ℝ) : Prop where
  continuousOn : ∀ x y, ContinuousOn (fun t => U t x y) (Ici s)
  eq : ∀ t, s ≤ t → ∀ x y, U t x y = (1 : Matrix X X ℝ) x y + ∫ τ in s..t, (a • U τ + M τ * U τ) x y

variable {M : ℝ → Matrix X X ℝ} {s a : ℝ} {U : ℝ → Matrix X X ℝ}

theorem Solves.continuousOn_matrix (h : Solves M s a U) : ContinuousOn U (Ici s) :=
  continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => h.continuousOn x y

omit [Fintype X] [DecidableEq X] in
theorem continuousOn_entry {A : ℝ → Matrix X X ℝ} {S : Set ℝ} (hA : ContinuousOn A S) (x y : X) : ContinuousOn (fun t => A t x y) S :=
  (Continuous.matrix_elem continuous_id x y).comp_continuousOn hA

theorem Solves.continuousOn_rhs (hM : ContinuousOn M (Ici s)) (h : Solves M s a U) (x y : X) : ContinuousOn (fun τ => (a • U τ + M τ * U τ) x y) (Ici s) :=
  continuousOn_entry ((h.continuousOn_matrix.const_smul a).add (hM.mul h.continuousOn_matrix)) x y

theorem Solves.start (h : Solves M s a U) : U s = 1 := by
  ext x y
  rw [h.eq s le_rfl, intervalIntegral.integral_same, add_zero]

theorem Solves.hasDerivAt (hM : ContinuousOn M (Ici s)) (h : Solves M s a U) {t : ℝ} (ht : s < t) (x y : X) :
    HasDerivAt (fun t => U t x y) ((a • U t + M t * U t) x y) t := by
  have hc := h.continuousOn_rhs hM x y
  have h1 : HasDerivAt (fun t => ∫ τ in s..t, (a • U τ + M τ * U τ) x y) ((a • U t + M t * U t) x y) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc.continuousAt (Ici_mem_nhds ht))
    · exact (hc.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  refine (h1.const_add ((1 : Matrix X X ℝ) x y)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr using h.eq r (le_of_lt hr) x y

/-- A function that is continuous on `[s,∞)` and has a continuous derivative inside is a solution. -/
theorem solves_of_hasDerivAt (hM : ContinuousOn M (Ici s)) (hU : ∀ x y, ContinuousOn (fun t => U t x y) (Ici s)) (h1 : U s = 1)
    (hd : ∀ t, s < t → ∀ x y, HasDerivAt (fun t => U t x y) ((a • U t + M t * U t) x y) t) : Solves M s a U := by
  refine ⟨hU, fun t ht x y => ?_⟩
  have hU' : ContinuousOn U (Ici s) := continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => hU x y
  have hc : ContinuousOn (fun τ => (a • U τ + M τ * U τ) x y) (Icc s t) :=
    (continuousOn_entry ((hU'.const_smul a).add (hM.mul hU')) x y).mono Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht ((hU x y).mono Icc_subset_Ici_self) (fun τ hτ => hd τ hτ.1 x y)
    (by rw [← uIcc_of_le ht] at hc; exact hc.intervalIntegrable), h1]
  ring

/-- The factor `e^{b(t-s)}` changes the rate `a` into `a + b`. -/
theorem Solves.gauge (hM : ContinuousOn M (Ici s)) (h : Solves M s a U) (b : ℝ) : Solves M s (a + b) fun t => Real.exp (b * (t - s)) • U t := by
  have he : Continuous fun t : ℝ => Real.exp (b * (t - s)) := by fun_prop
  refine solves_of_hasDerivAt hM (fun x y => ?_) (by simp [h.start]) fun t ht x y => ?_
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact he.continuousOn.mul (h.continuousOn x y)
  · have h1 : HasDerivAt (fun t : ℝ => Real.exp (b * (t - s))) (Real.exp (b * (t - s)) * (b * 1)) t := (((hasDerivAt_id t).sub_const s).const_mul b).exp
    simp only [Matrix.smul_apply, smul_eq_mul]
    refine (h1.mul (h.hasDerivAt hM ht x y)).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul]
    ring

omit [Fintype X] [DecidableEq X] in
/-- The coefficients, extended by a constant to all times. -/
private theorem continuous_extend (hM : ContinuousOn M (Ici s)) : Continuous fun t : ℝ => M (s + max t 0) :=
  hM.comp_continuous (by fun_prop) fun t => le_add_of_nonneg_right (le_max_right t 0)

private theorem Solves.shift (h : Solves M s 0 U) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    U (s + t) x y = (1 : Matrix X X ℝ) x y + ∫ τ in (0 : ℝ)..t, (M (s + τ) * U (s + τ)) x y := by
  rw [h.eq _ (le_add_of_nonneg_right ht), intervalIntegral.integral_comp_add_left (fun τ => (M τ * U τ) x y) s, add_zero]
  simp only [zero_smul, zero_add]

private theorem integral_apply {F : ℝ → Matrix X X ℝ} (hF : Continuous F) (a b : ℝ) (x y : X) :
    let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
    (∫ τ in a..b, F τ) x y = ∫ τ in a..b, F τ x y := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix X X ℝ) := FiniteDimensional.complete ℝ _
  exact ((Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.intervalIntegral_comp_comm (hF.intervalIntegrable a b)).symm

private theorem exists_solves_zero (hM : ContinuousOn M (Ici s)) : ∃ U, Solves M s 0 U := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix X X ℝ) := FiniteDimensional.complete ℝ _
  have hc := continuous_extend hM
  obtain ⟨N, hN, hN1⟩ := Tangent.linear_exists (P := Unit) (A := fun _ t => ContinuousLinearMap.mul ℝ (Matrix X X ℝ) (M (s + max t 0)))
    ((ContinuousLinearMap.mul ℝ (Matrix X X ℝ)).continuous.comp (hc.comp continuous_snd)) 1
  have hN' : Continuous (N ()) := hN.comp (continuous_const.prodMk continuous_id)
  have hN2 : Continuous fun t => N () (t - s) := hN'.comp (by fun_prop)
  refine ⟨fun t => N () (t - s), fun x y => (hN2.matrix_elem x y).continuousOn, fun t ht x y => ?_⟩
  have h1 := congrFun (congrFun (hN1 () (t - s) (sub_nonneg.2 ht)) x) y
  rw [h1, Matrix.add_apply]
  congr 1
  refine (integral_apply (F := fun τ => M (s + max τ 0) * N () τ) (hc.mul hN') 0 (t - s) x y).trans ?_
  have h2 := intervalIntegral.integral_comp_sub_right (a := s) (b := t) (fun τ => (M (s + max τ 0) * N () τ) x y) s
  rw [sub_self] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le ht] at hτ
  simp only [zero_smul, zero_add, max_eq_left (sub_nonneg.2 hτ.1), add_sub_cancel]

theorem exists_solves (hM : ContinuousOn M (Ici s)) (a : ℝ) : ∃ U, Solves M s a U := by
  obtain ⟨U, hU⟩ := exists_solves_zero hM
  exact ⟨_, zero_add a ▸ hU.gauge hM a⟩

private theorem Solves.unique_zero (hM : ContinuousOn M (Ici s)) {V : ℝ → Matrix X X ℝ} (h : Solves M s 0 U) (h' : Solves M s 0 V) {t : ℝ} (ht : s ≤ t) : U t = V t := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  have hc := continuous_extend hM
  have hg : Continuous fun t => U (s + max t 0) - V (s + max t 0) := (continuous_extend h.continuousOn_matrix).sub (continuous_extend h'.continuousOn_matrix)
  have key := Tangent.linear_unique (A := fun t => ContinuousLinearMap.mul ℝ (Matrix X X ℝ) (M (s + max t 0)))
    ((ContinuousLinearMap.mul ℝ (Matrix X X ℝ)).continuous.comp hc) hg (fun t ht => by
      ext x y
      refine Eq.trans ?_ (integral_apply (F := fun τ => M (s + max τ 0) * (U (s + max τ 0) - V (s + max τ 0))) (hc.mul hg) 0 t x y).symm
      have i (W : ℝ → Matrix X X ℝ) (hW : Solves M s 0 W) : IntervalIntegrable (fun τ => (M (s + max τ 0) * W (s + max τ 0)) x y) volume 0 t :=
        ((hc.mul (continuous_extend hW.continuousOn_matrix)).matrix_elem x y).intervalIntegrable _ _
      have e (W : ℝ → Matrix X X ℝ) (hW : Solves M s 0 W) : W (s + t) x y = (1 : Matrix X X ℝ) x y + ∫ τ in (0 : ℝ)..t, (M (s + max τ 0) * W (s + max τ 0)) x y := by
        rw [hW.shift ht]
        congr 1
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le ht] at hτ
        simp only [max_eq_left hτ.1]
      rw [max_eq_left ht, Matrix.sub_apply, e U h, e V h', add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (i U h) (i V h')]
      simp only [Matrix.mul_sub, Matrix.sub_apply]) (t - s) (sub_nonneg.2 ht)
  rw [max_eq_left (sub_nonneg.2 ht), add_sub_cancel] at key
  exact sub_eq_zero.1 key

theorem Solves.unique (hM : ContinuousOn M (Ici s)) {V : ℝ → Matrix X X ℝ} (h : Solves M s a U) (h' : Solves M s a V) {t : ℝ} (ht : s ≤ t) : U t = V t := by
  have h1 := h.gauge hM (-a)
  have h2 := h'.gauge hM (-a)
  rw [add_neg_cancel] at h1 h2
  exact smul_right_injective _ (Real.exp_pos (-a * (t - s))).ne' (h1.unique_zero hM h2 ht)

/-- **The bounds.** The entries of `M` are nonnegative and at most those of the convolutions `M̄(t)`. -/
theorem Solves.bounds [AddCommGroup X] (hM : ContinuousOn M (Ici s)) {Mbar : ℝ → Matrix X X ℝ} (hMb : ContinuousOn Mbar (Ici s)) (hT : ∀ t a x y, Mbar t (x + a) (y + a) = Mbar t x y)
    (h0 : ∀ t x y, 0 ≤ M t x y) (hle : ∀ t x y, M t x y ≤ Mbar t x y) (h : Solves M s a U) {t : ℝ} (ht : s ≤ t) (x y : X) :
    0 ≤ U t x y ∧ U t x y ≤ Real.exp (a * (t - s)) * NormedSpace.exp (Matrix.of fun x y => ∫ τ in (0 : ℝ)..(t - s), Mbar (s + τ) x y) x y := by
  have h1 := h.gauge hM (-a)
  rw [add_neg_cancel] at h1
  set J : ℝ → Matrix X X ℝ := fun t => Real.exp (-a * (t - s)) • U t with hJ
  have hc := continuous_extend hM
  have hcb := continuous_extend hMb
  have hcJ := continuous_extend h1.continuousOn_matrix
  obtain ⟨hEc, hEe⟩ := SourceTangent.exp_integral_eq hcb fun t a x y => hT _ a x y
  have eJ (t : ℝ≥0) (x y : X) : J (s + max (t : ℝ) 0) x y = (1 : Matrix X X ℝ) x y + ∫ τ in (0 : ℝ)..t, (M (s + max (τ.toNNReal : ℝ) 0) * J (s + max (τ.toNNReal : ℝ) 0)) x y := by
    have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    rw [max_eq_left ht0, h1.shift ht0]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht0] at hτ
    simp only [Real.coe_toNNReal _ hτ.1, max_eq_left hτ.1]
  have k1 := (linearFlowOrder X (fun t => M (s + max (t : ℝ) 0)) (fun t => J (s + max (t : ℝ) 0)) (hc.comp NNReal.continuous_coe) (hcJ.comp NNReal.continuous_coe)
    (fun t x y _ => h0 _ x y) eJ).1 (t - s).toNNReal x y
  have k2 := linearFlowOrderMajorant X (fun t => M (s + max (t : ℝ) 0)) (fun t => Mbar (s + max (t : ℝ) 0)) (fun t => J (s + max (t : ℝ) 0))
    (fun t => NormedSpace.exp (Matrix.of fun x y => ∫ τ in (0 : ℝ)..t, Mbar (s + max τ 0) x y)) (hc.comp NNReal.continuous_coe) (hcb.comp NNReal.continuous_coe)
    (hcJ.comp NNReal.continuous_coe) (hEc.comp NNReal.continuous_coe) (fun t x y _ => h0 _ x y) (fun t x y => hle _ x y) eJ (fun t x y => by
      refine (hEe t x y).trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hτ
      simp only [Real.coe_toNNReal _ hτ.1]) (t - s).toNNReal x y
  have hts := sub_nonneg.2 ht
  have hU : U t x y = Real.exp (a * (t - s)) * J t x y := by
    simp only [hJ, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  simp only [Real.coe_toNNReal _ hts, max_eq_left hts, add_sub_cancel] at k1 k2
  rw [hU]
  refine ⟨mul_nonneg (Real.exp_pos _).le k1, mul_le_mul_of_nonneg_left (k2.trans_eq ?_) (Real.exp_pos _).le⟩
  refine congrArg (fun A : Matrix X X ℝ => NormedSpace.exp A x y) ?_
  ext x y
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hts] at hτ
  simp only [max_eq_left hτ.1]

end Phi44Eps.Proofs.LowerTangent
