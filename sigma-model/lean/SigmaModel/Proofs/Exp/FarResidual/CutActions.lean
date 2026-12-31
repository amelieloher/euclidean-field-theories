module

public import SigmaModel.Proofs.Exp.FarResidual.CutBudget
public import SigmaModel.Proofs.Exp.FarResidual.RowActionCalc

/-!
# Bounds on differences of full and cut row actions (FarResidual, L1378–L1389)
-/

public section

namespace SigmaModel.FarResidual

variable {I J : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem action_norm_summable {F : I → J → ℝ} {v : J → E} {B : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ B) (i : I) (h : Summable fun j => |F i j|) :
    Summable (fun j => ‖F i j • v j‖) :=
  (h.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

theorem rowBudget_action {F : I → J → ℝ} {v : J → E} {B C : ℝ}
    (hF : RowBudget F C) (hB : 0 ≤ B) (hv : ∀ j, ‖v j‖ ≤ B) (i : I) :
    ‖rowAction F v i‖ ≤ C * B :=
  rowAction_bound i hB hv (hF i).1 (hF i).2

theorem action_cut_error {F K : I → J → ℝ} {C ε : ℝ}
    (h : CutBudget F K C ε) {v : J → E} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ j, ‖v j‖ ≤ B) (i : I) :
    ‖rowAction F v i - rowAction K v i‖ ≤ ε * B := by
  have he : rowAction F v i - rowAction K v i = rowAction (fun i j => F i j - K i j) v i := by
    unfold rowAction
    rw [← (action_norm_summable hv i (h.full i).1).of_norm.tsum_sub
      (action_norm_summable hv i (h.cut i).1).of_norm]
    exact tsum_congr fun j => (sub_smul _ _ _).symm
  rw [he]
  exact rowBudget_action h.error hB hv i

theorem action_field_error {F : I → J → ℝ} {C : ℝ} (h : RowBudget F C)
    {v w : J → E} {B B' ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∀ j, ‖v j‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B')
    (he : ∀ j, ‖v j - w j‖ ≤ ε) (i : I) :
    ‖rowAction F v i - rowAction F w i‖ ≤ C * ε := by
  have heq : rowAction F v i - rowAction F w i = rowAction F (fun j => v j - w j) i := by
    unfold rowAction
    rw [← (action_norm_summable hv i (h i).1).of_norm.tsum_sub
      (action_norm_summable hw i (h i).1).of_norm]
    exact tsum_congr fun j => (smul_sub _ _ _).symm
  rw [heq]
  exact rowBudget_action h hε he i

variable {G : Type} [AddCommGroup G]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem vectorDiff_bound (T : Periods G) {v : G → E} {B : ℝ}
    (hv : ∀ x, ‖v x‖ ≤ B) (e : EdgeOf G) :
    ‖vectorDiff T v e‖ ≤ 2 * B := by
  exact (norm_sub_le _ _).trans (by linarith [hv (T.tip e), hv e.1])

theorem rowValue_bound (T : Periods G) {c : ℝ} (_hc : 0 ≤ c) (hc' : c ≤ 1)
    {root : EdgeOf G → EdgeOf G → ℝ} {C : ℝ} (hC : 1 ≤ C) (hR : RowBudget root C)
    {v : G → E} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ x, ‖v x‖ ≤ B) (r : RowOf G) :
    ‖rowValue T c root v r‖ ≤ C * (2 * B) := by
  classical
  unfold rowValue
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs : √c ≤ 1 := by simpa using Real.sqrt_le_sqrt hc'
    have h : √c ≤ C := hs.trans hC
    exact mul_le_mul h (vectorDiff_bound T hv r.2) (norm_nonneg _) (by linarith)
  · exact rowBudget_action hR (by positivity) (vectorDiff_bound T hv) r.2

theorem rowValue_cut_error (T : Periods G) (c : ℝ)
    {F K : EdgeOf G → EdgeOf G → ℝ} {C ε : ℝ} (h : CutBudget F K C ε) (hε : 0 ≤ ε)
    {v : G → E} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ x, ‖v x‖ ≤ B) (r : RowOf G) :
    ‖rowValue T c F v r - rowValue T c K v r‖ ≤ ε * (2 * B) := by
  classical
  unfold rowValue
  split
  · simp only [sub_self, norm_zero]
    positivity
  · exact action_cut_error h (by positivity) (vectorDiff_bound T hv) r.2

variable {G' : Type} [AddCommGroup G']

/-- The physical affine expression on a parent field, in the full space of rows. -/
@[expose] noncomputable def affineAction (T : Periods G) (T' : Periods G') (c : ℝ)
    (O : StepOps G G') (t : G → E) (v : G' → E) (h : RowOf G ⊕ G') : E :=
  Sum.elim (rowValue T c O.root t) (fun _ => 0) h -
    rowAction O.isoM (rowValue T' c O.root' v) h

theorem affineAction_error (T : Periods G) (T' : Periods G') (c : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) {F K : StepOps G G'} {C ε B : ℝ}
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hr : CutBudget F.root K.root C ε)
    (hr' : CutBudget F.root' K.root' C ε)
    (hM : CutBudget F.isoM K.isoM C ε)
    (t : G → E) (v : G' → E) (ht : ∀ x, ‖t x‖ ≤ B) (hv : ∀ Y, ‖v Y‖ ≤ B)
    (h : RowOf G ⊕ G') :
    ‖affineAction T T' c F t v h - affineAction T T' c K t v h‖ ≤
      ε * (2 * B) * (1 + 2 * C) := by
  let f := rowValue T' c F.root' v
  let k := rowValue T' c K.root' v
  have hf := rowValue_bound T' hc hc' hC hr'.full hB hv
  have hk := rowValue_bound T' hc hc' hC hr'.cut hB hv
  have htail := rowValue_cut_error T' c hr' hε hB hv
  have hm1 := action_cut_error hM (by positivity : 0 ≤ C * (2 * B)) hf h
  have hm2 := action_field_error hM.cut (by positivity : 0 ≤ ε * (2 * B)) hf hk htail h
  have hM' : ‖rowAction F.isoM f h - rowAction K.isoM k h‖ ≤
      ε * (C * (2 * B)) + C * (ε * (2 * B)) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (rowAction K.isoM f h) _).trans (add_le_add hm1 hm2)
  have hD : ‖Sum.elim (rowValue T c F.root t) (fun _ => 0) h -
      Sum.elim (rowValue T c K.root t) (fun _ => 0) h‖ ≤ ε * (2 * B) := by
    cases h with
    | inl r => exact rowValue_cut_error T c hr hε hB ht r
    | inr Y => simp only [Sum.elim_inr, sub_self, norm_zero]; positivity
  unfold affineAction
  rw [show (Sum.elim (rowValue T c F.root t) (fun _ => 0) h - rowAction F.isoM f h) -
      (Sum.elim (rowValue T c K.root t) (fun _ => 0) h - rowAction K.isoM k h) =
      (Sum.elim (rowValue T c F.root t) (fun _ => 0) h -
        Sum.elim (rowValue T c K.root t) (fun _ => 0) h) -
        (rowAction F.isoM f h - rowAction K.isoM k h) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add hD hM').trans_eq (by ring))

theorem full_affine_cancel {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    {T : Periods G} {T' : Periods G'} (hc : T.IsCoarse g T')
    (c : ℝ) (O : StepOps G G') (hO : FullKernelFacts T T' O c)
    (havg : O.avg = foldKernel T'.lift T.proj g.avg)
    (v : G' → E) {B P : ℝ} (hB : 0 ≤ B) (hv : ∀ Y, ‖v Y‖ ≤ B)
    (hP : RowBudget O.pred P) (h : RowOf G ⊕ G') :
    affineAction T T' c O (fun x => v (T.blockOf g T' x)) v h =
      rowAction (Sum.elim (rowKer T.step c O.root) (fun Y x => -O.avg Y x))
        (fun x => v (T.blockOf g T' x) - rowAction O.pred v x) h := by
  classical
  let t := fun x => v (T.blockOf g T' x)
  let D := Sum.elim (rowKer T.step c O.root) (fun Y x => -O.avg Y x)
  have hpred := predictor_row_action hO.exact hO.row hO.isoM hO.row' hO.pred hv h
  have hrow : rowAction D t h + Sum.elim (fun _ => 0) v h =
      Sum.elim (rowValue T c O.root t) (fun _ => 0) h := by
    cases h with
    | inl r =>
      simp only [Sum.elim_inl, add_zero]
      exact rowValue_eq T c hO.root (fun x => hv (T.blockOf g T' x)) r
    | inr Y =>
      simp only [Sum.elim_inr]
      change (∑' x, (-O.avg Y x) • t x) + v Y = 0
      simp only [neg_smul, tsum_neg]
      rw [show (∑' x, O.avg Y x • t x) = v Y by
        change rowAction O.avg t Y = _
        rw [havg]
        exact avg_action_parent hg hc v hv (havg ▸ hO.avg) Y]
      abel
  have hcoarse : rowValue T' c O.root' v = rowAction (rowKer T'.step c O.root') v :=
    funext fun r => (rowValue_eq T' c hO.root' hv r).symm
  unfold affineAction
  rw [hcoarse, ← hrow, rowAction_sub hO.row (fun x => hv (T.blockOf g T' x))
    (fun x => rowBudget_action hP hB hv x)]
  change rowAction D t h + Sum.elim (fun _ => 0) v h -
      rowAction O.isoM (rowAction (rowKer T'.step c O.root') v) h =
        rowAction D t h - rowAction D (rowAction O.pred v) h
  rw [← hpred]
  abel

end SigmaModel.FarResidual

