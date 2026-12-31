module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Drift.Ward.Localization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Matched time jets commute with periodization (L2285–2286, L2424–2440)

The matched path is a finite sum of smooth scalar coefficients multiplying
absolutely summable tensor entries.
The scalar fold argument follows sigma-model, `SigmaModel/Proofs/Drift/FiniteJoint/Fold.lean`.

-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftJetDefects

/-- A derivative of a finite linear combination commutes with an absolutely
convergent sum of its fixed coefficient families. -/
theorem iteratedDeriv_tsum_separated {I Z : Type*} [Fintype I] (j : ℕ)
    (a : I → ℝ → ℝ) (b : I → Z → ℝ)
    (ha : ∀ i, ContDiffAt ℝ j (a i) 0) (hb : ∀ i, Summable (b i)) :
    iteratedDeriv j (fun t => ∑' z, ∑ i, a i t * b i z) 0 =
      ∑' z, iteratedDeriv j (fun t => ∑ i, a i t * b i z) 0 := by
  classical
  have he (t : ℝ) : (∑' z, ∑ i, a i t * b i z) =
      ∑ i, a i t * ∑' z, b i z := by
    rw [Summable.tsum_finsetSum (fun i _ => (hb i).mul_left _)]
    simp only [tsum_mul_left]
  have hd (z : Z) : iteratedDeriv j (fun t => ∑ i, a i t * b i z) 0 =
      ∑ i, iteratedDeriv j (a i) 0 * b i z := by
    rw [iteratedDeriv_fun_sum (fun i _ => (ha i).mul contDiffAt_const)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_comm _ (b i z), iteratedDeriv_const_mul _ (ha i)]
  rw [funext he, iteratedDeriv_fun_sum (fun i _ => (ha i).mul contDiffAt_const)]
  simp_rw [hd]
  rw [Summable.tsum_finsetSum (fun i _ => (hb i).mul_left _)]
  simp only [tsum_mul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm _ (∑' z, b i z), iteratedDeriv_const_mul _ (ha i)]

private theorem coupling_weight_smooth (α ζ : ℝ) (j k : ℕ) :
    ContDiffAt ℝ j (fun t => driftCoupling α ζ t *
      (t / driftCoupling α ζ t) ^ k) 0 := by
  have h : ContDiffAt ℝ j (driftCoupling α ζ) 0 := by
    unfold driftCoupling
    fun_prop
  exact h.mul ((contDiffAt_id.div h (by simp [driftCoupling])).pow _)

private theorem scalar_row_summable {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (j : Fin 3) (x : Lattice) :
    Summable (fun y => T.K j x y) := by
  obtain ⟨κ, hK, hs, _⟩ := hT.1 j
  have ha : Summable (fun z => |κ z|) := hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  simpa only [hK, convKer, Function.comp_def, Equiv.subRight_apply] using
    (Equiv.subRight x).summable_iff.mpr ha.of_abs

theorem scalar_fold_path {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (x y : X) :
    ((T.eval t).fold P).K x y =
      ∑ j : Fin 3, t ^ j.val * foldKernel P.lift P.proj (T.K j) x y := by
  change (∑' z : {z : Lattice // P.proj z = y}, ∑ j : Fin 3,
    t ^ j.val * T.K j (P.lift x) z) = _
  rw [Summable.tsum_finsetSum]
  · simp only [foldKernel, tsum_mul_left]
  · intro j _
    exact ((scalar_row_summable hh hT j (P.lift x)).subtype _).mul_left _

private theorem tensor_lifts_summable {d n : ℕ} {h : ℝ}
    {T : DriftTensor d Lattice (n + 1)} (hh : 0 < h) (hT : IsDriftTensor h T)
    {X : Type} [AddCommGroup X] (P : Periods X) (I : Fin (n + 1) → X)
    (w : Fin (n + 1) → Amb d) :
    Summable (fun z : (i : Fin n) → {x : Lattice // P.proj x = I i.succ} =>
      T (Fin.cons (P.lift (I 0)) fun i => (z i).val) w) := by
  let J' (z : Fin n → Lattice) : Fin (n + 1) → Lattice := Fin.cons (P.lift (I 0)) z
  have hs := DriftWard.summable_anchored hh hT w J' 0 (P.lift (I 0))
    Fin.succ (fun _ => rfl) (fun _ _ => rfl)
  let e (z : (i : Fin n) → {x : Lattice // P.proj x = I i.succ}) : Fin n → Lattice :=
    fun i => (z i).val
  change Summable ((fun z => T (J' z) w) ∘ e)
  apply hs.of_abs.comp_injective
  intro z z' he
  funext i
  exact Subtype.ext (congrFun he i)

theorem quartic_fold_path {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 4 → X) (w : Fin 4 → Amb d) :
    ((T.eval t).fold P).F I w = ∑ j : Fin 2, t ^ j.val * driftFoldTensor P (T.F j) I w := by
  change (∑' z : (i : Fin 3) → {x : Lattice // P.proj x = I i.succ},
    ∑ j : Fin 2, t ^ j.val * T.F j (Fin.cons (P.lift (I 0)) fun i => (z i).val) w) = _
  rw [Summable.tsum_finsetSum]
  · simp only [driftFoldTensor, tsum_mul_left]
  · intro j _
    exact (tensor_lifts_summable hh (hT.2.1 j) P I w).mul_left _

private theorem scalar_match {d : ℕ} {M : ℝ → DriftTensors d Lattice}
    {T : DriftSeries d Lattice} {α ζ : ℝ} (hd : 0 < d)
    (hM : DriftMapMatches M T α ζ) (j : ℕ) (hj : j < 3) (x y : Lattice) :
    iteratedDeriv j (fun t => (M t).K x y) 0 =
      iteratedDeriv j (fun t => driftCoupling α ζ t *
        (T.eval (t / driftCoupling α ζ t)).K x y) 0 := by
  let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hh := hM 2 (Or.inl rfl) ![x, y] (fun _ => e) j (by simpa using hj)
  simpa [DriftTensors.entry, real_inner_self_eq_norm_sq, he] using hh

theorem scalar_matched_fold {d : ℕ} {M : ℝ → DriftTensors d Lattice}
    {T : DriftSeries d Lattice} {α ζ h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hT : IsDriftJetLocal h T) (hM : DriftMapMatches M T α ζ)
    {X : Type} [AddCommGroup X] (P : Periods X) (j : ℕ) (hj : j < 3) (x y : X) :
    ((driftMapTimeJet M j).fold P).K x y =
      iteratedDeriv j (fun t => driftCoupling α ζ t *
        ((T.eval (t / driftCoupling α ζ t)).fold P).K x y) 0 := by
  let Z := {z : Lattice // P.proj z = y}
  let a (i : Fin 3) (t : ℝ) := driftCoupling α ζ t * (t / driftCoupling α ζ t) ^ i.val
  let b (i : Fin 3) (z : Z) := T.K i (P.lift x) z
  have hb (i : Fin 3) : Summable (b i) :=
    (scalar_row_summable hh hT i (P.lift x)).subtype _
  have he (t : ℝ) (z : Z) : driftCoupling α ζ t *
      (T.eval (t / driftCoupling α ζ t)).K (P.lift x) z = ∑ i, a i t * b i z := by
    simp [a, b, DriftSeries.eval, Finset.mul_sum, mul_assoc]
  change (∑' z : Z, iteratedDeriv j (fun t => (M t).K (P.lift x) z) 0) = _
  have hpoint (z : Z) : iteratedDeriv j (fun t => (M t).K (P.lift x) z) 0 =
      iteratedDeriv j (fun t => ∑ i, a i t * b i z) 0 := by
    rw [scalar_match hd hM j hj, funext (fun t => he t z)]
  rw [tsum_congr hpoint]
  rw [← iteratedDeriv_tsum_separated j a b (fun i => coupling_weight_smooth α ζ j _) hb]
  congr 1
  funext t
  rw [scalar_fold_path hh hT, Finset.mul_sum, Summable.tsum_finsetSum
    (fun i _ => (hb i).mul_left _)]
  simp only [a, b, foldKernel, tsum_mul_left, mul_assoc]
  rfl

theorem quartic_matched_fold {d : ℕ} {M : ℝ → DriftTensors d Lattice}
    {T : DriftSeries d Lattice} {α ζ h : ℝ} (hh : 0 < h)
    (hT : IsDriftJetLocal h T) (hM : DriftMapMatches M T α ζ)
    {X : Type} [AddCommGroup X] (P : Periods X) (j : ℕ) (hj : j < 2)
    (I : Fin 4 → X) (w : Fin 4 → Amb d) :
    ((driftMapTimeJet M j).fold P).F I w =
      iteratedDeriv j (fun t => driftCoupling α ζ t *
        ((T.eval (t / driftCoupling α ζ t)).fold P).F I w) 0 := by
  let Z := (i : Fin 3) → {z : Lattice // P.proj z = I i.succ}
  let J (z : Z) : Fin 4 → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
  let a (i : Fin 2) (t : ℝ) := driftCoupling α ζ t * (t / driftCoupling α ζ t) ^ i.val
  let b (i : Fin 2) (z : Z) := T.F i (J z) w
  have hb (i : Fin 2) : Summable (b i) :=
    tensor_lifts_summable hh (hT.2.1 i) P I w
  have he (t : ℝ) (z : Z) : driftCoupling α ζ t *
      (T.eval (t / driftCoupling α ζ t)).F (J z) w = ∑ i, a i t * b i z := by
    simp [a, b, DriftSeries.eval, mul_add, mul_assoc]
  change (∑' z : Z, iteratedDeriv j (fun t => (M t).F (J z) w) 0) = _
  have hpoint (z : Z) : iteratedDeriv j (fun t => (M t).F (J z) w) 0 =
      iteratedDeriv j (fun t => ∑ i, a i t * b i z) 0 := by
    have hm := hM 4 (Or.inr (Or.inl rfl)) (J z) w j (by simpa using hj)
    simp only [DriftTensors.entry] at hm
    rw [hm, funext (fun t => he t z)]
  rw [tsum_congr hpoint]
  rw [← iteratedDeriv_tsum_separated j a b (fun i => coupling_weight_smooth α ζ j _) hb]
  congr 1
  funext t
  rw [quartic_fold_path hh hT, Finset.mul_sum, Summable.tsum_finsetSum
    (fun i _ => (hb i).mul_left _)]
  simp only [a, b, J, driftFoldTensor, tsum_mul_left, mul_assoc]
  rfl

theorem sextic_matched_fold {d : ℕ} {M : ℝ → DriftTensors d Lattice}
    {T : DriftSeries d Lattice} {α ζ : ℝ} (hM : DriftMapMatches M T α ζ)
    {X : Type} [AddCommGroup X] (P : Periods X)
    (I : Fin 6 → X) (w : Fin 6 → Amb d) :
    ((driftMapTimeJet M 0).fold P).G I w = ((T.eval 0).fold P).G I w := by
  change (∑' z : (i : Fin 5) → {x : Lattice // P.proj x = I i.succ},
    iteratedDeriv 0 (fun t => (M t).G (Fin.cons (P.lift (I 0)) fun i => (z i).val) w) 0) = _
  apply tsum_congr
  intro z
  have hm := hM 6 (Or.inr (Or.inr rfl))
    (Fin.cons (P.lift (I 0)) fun i => (z i).val) w 0 (by decide)
  simpa [DriftTensors.entry, driftCoupling, DriftSeries.eval, iteratedDeriv_zero] using hm

end SigmaModel.DriftJetDefects
