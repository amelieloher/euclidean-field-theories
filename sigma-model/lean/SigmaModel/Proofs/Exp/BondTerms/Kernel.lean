module

public import SigmaModel.Defs.Exp.Place
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-!
# Absolute row estimates for the cancellations of L1407–L1416
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsFold

/-- The absolute row budget, including convergence. -/
@[expose] def RowLe {I J : Type} (A : I → J → ℝ) (b : ℝ) : Prop :=
  ∀ i, Summable (fun j => ‖A i j‖) ∧ (∑' j, ‖A i j‖) ≤ b

theorem rowLe_of_weighted {I J : Type} {A : I → J → ℝ} {d : I → J → ℝ}
    {c r b : ℝ} (hc : 0 ≤ c) (hd : ∀ i j, 0 ≤ d i j)
    (h : KernelLe d c A r b) : RowLe A r := by
  intro i
  have he (j : J) : ‖A i j‖ ≤ Real.exp (c * d i j) * ‖A i j‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc (hd i j)))
  have hs := (h.1 i).1.of_nonneg_of_le (fun j => norm_nonneg (A i j)) he
  exact ⟨hs, (hs.tsum_le_tsum he (h.1 i).1).trans (h.1 i).2⟩

/-- A tail cut at a distance in fine units. -/
theorem tail_row {I J : Type} {A : I → J → ℝ} {d D : I → J → ℝ}
    {c r b s t : ℝ} (hc : 0 ≤ c) (h : KernelLe d c A r b)
    (ht : ∀ i j, s < D i j → t ≤ d i j) :
    RowLe (fun i j => if s < D i j then A i j else 0) (r * Real.exp (-c * t)) := by
  classical
  intro i
  have he (j : J) :
      ‖if s < D i j then A i j else 0‖ ≤
        Real.exp (-c * t) * (Real.exp (c * d i j) * ‖A i j‖) := by
    split_ifs with hj
    · rw [← mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_left (norm_nonneg _)
      exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left (ht i j hj) hc])
    · simp only [norm_zero]
      positivity
  have hs := ((h.1 i).1.mul_left (Real.exp (-c * t))).of_nonneg_of_le
    (fun _ => norm_nonneg _) he
  refine ⟨hs, (hs.tsum_le_tsum he ((h.1 i).1.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, mul_comm r]
  exact mul_le_mul_of_nonneg_left (h.1 i).2 (Real.exp_pos _).le

theorem RowLe.cut {I J : Type} {A : I → J → ℝ} {a s : ℝ}
    (h : RowLe A a) (D : I → J → ℝ) :
    RowLe (fun i j => if D i j ≤ s then A i j else 0) a := by
  intro i
  have he (j : J) : ‖if D i j ≤ s then A i j else 0‖ ≤ ‖A i j‖ := by
    split_ifs <;> simp
  have hs := (h i).1.of_nonneg_of_le (fun _ => norm_nonneg _) he
  exact ⟨hs, (hs.tsum_le_tsum he (h i).1).trans (h i).2⟩

theorem cut_error_row {I J : Type} {A : I → J → ℝ} {d D : I → J → ℝ}
    {c r b s t : ℝ} (hc : 0 ≤ c) (h : KernelLe d c A r b)
    (ht : ∀ i j, s < D i j → t ≤ d i j) :
    RowLe (fun i j => (if D i j ≤ s then A i j else 0) - A i j)
      (r * Real.exp (-c * t)) := by
  intro i
  have he (j : J) : ‖(if D i j ≤ s then A i j else 0) - A i j‖ =
      ‖if s < D i j then A i j else 0‖ := by
    by_cases hd : D i j ≤ s
    · simp [hd, not_lt.mpr hd]
    · simp [hd, lt_of_not_ge hd]
  simpa only [he] using tail_row hc h ht i

variable {I J K E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Action on a bounded field. -/
@[expose] noncomputable def action (A : I → J → ℝ) (f : J → E) (i : I) : E :=
  ∑' j, A i j • f j

omit [CompleteSpace E] in
theorem action_summable {A : I → J → ℝ} {f : J → E} {a b : ℝ}
    (hA : RowLe A a) (_hb : 0 ≤ b) (hf : ∀ j, ‖f j‖ ≤ b) (i : I) :
    Summable (fun j => ‖A i j • f j‖) := by
  apply ((hA i).1.mul_right b).of_nonneg_of_le (fun _ => norm_nonneg _) _
  intro j
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _)

omit [CompleteSpace E] in
theorem action_le {A : I → J → ℝ} {f : J → E} {a b : ℝ}
    (hA : RowLe A a) (hb : 0 ≤ b) (hf : ∀ j, ‖f j‖ ≤ b) (i : I) :
    ‖action A f i‖ ≤ a * b := by
  unfold action
  refine (norm_tsum_le_tsum_norm (action_summable hA hb hf i)).trans ?_
  calc
    _ ≤ ∑' j, ‖A i j‖ * b :=
      (action_summable hA hb hf i).tsum_le_tsum
        (fun j => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _))
        ((hA i).1.mul_right b)
    _ ≤ a * b := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hA i).2 hb

theorem action_congr_sub {A B : I → J → ℝ} {f : J → E} {a b d : ℝ}
    (hA : RowLe A a) (hB : RowLe B b) (hd : 0 ≤ d) (hf : ∀ j, ‖f j‖ ≤ d) (i : I) :
    action A f i - action B f i = action (fun i j => A i j - B i j) f i := by
  simp only [action, sub_smul]
  exact ((action_summable hA hd hf i).of_norm.tsum_sub
    (action_summable hB hd hf i).of_norm).symm

theorem action_comp {A : I → J → ℝ} {B : J → K → ℝ} {f : K → E}
    (hA : AbsBound A) (hB : AbsBound B) {b : ℝ} (_hb : 0 ≤ b)
    (hf : ∀ j, ‖f j‖ ≤ b) (i : I) :
    action A (action B f) i = action (kerMul A B) f i := by
  have hs : Summable (fun p : J × K => (A i p.1 * B p.1 p.2) • f p.2) :=
    ((hA.rowProduct hB i).mul_right b).of_norm_bounded fun p => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hf p.2) (norm_nonneg _)
  unfold action kerMul
  calc
    _ = ∑' j, ∑' k, (A i j * B j k) • f k := by
      apply tsum_congr
      intro j
      have hsum : Summable (fun k => B j k • f k) :=
        ((hB.row j).mul_right b).of_norm_bounded fun k => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _)
      rw [← hsum.tsum_const_smul]
      exact tsum_congr (fun k => by rw [smul_smul])
    _ = ∑' k, ∑' j, (A i j * B j k) • f k := hs.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro k
      exact (((hA.mul hB).1 i k).of_norm.tsum_smul_const (f k))

theorem action_approx {A B : I → J → ℝ} {f g : J → E} {a b d t e : ℝ}
    (hA : RowLe A a) (hB : RowLe B b)
    (hAB : RowLe (fun i j => A i j - B i j) d)
    (ht : 0 ≤ t) (he : 0 ≤ e)
    (hf : ∀ j, ‖f j - g j‖ ≤ t) (hg : ∀ j, ‖g j‖ ≤ e)
    (hf' : ∀ j, ‖f j‖ ≤ t + e) (i : I) :
    ‖action A f i - action B g i‖ ≤ a * t + d * e := by
  have heq : action A f i - action A g i = action A (fun j => f j - g j) i := by
    unfold action
    rw [← (action_summable hA (add_nonneg ht he) hf' i).of_norm.tsum_sub
      (action_summable hA he hg i).of_norm]
    exact tsum_congr (fun j => (smul_sub _ _ _).symm)
  calc
    _ ≤ ‖action A f i - action A g i‖ + ‖action A g i - action B g i‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [heq, action_congr_sub hA hB he hg]
      exact add_le_add (action_le hA ht hf i) (action_le hAB he hg i)

omit [CompleteSpace E] in
theorem action_one {f : I → E} (i : I) : action kerOne f i = f i := by
  classical
  unfold action
  rw [tsum_eq_single i]
  · simp [kerOne]
  · intro j hj
    simp [kerOne, Ne.symm hj]

omit [CompleteSpace E] in
theorem action_zero (f : J → E) (i : I) : action (fun _ _ => 0) f i = 0 := by
  simp [action]

end SigmaModel.BondTerms
