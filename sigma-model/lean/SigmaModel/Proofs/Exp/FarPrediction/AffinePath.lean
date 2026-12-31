module

public import SigmaModel.Proofs.Exp.FarPrediction.FieldRows
public import SigmaModel.Proofs.Exp.FarPrediction.CutBudgets
public import SigmaModel.Proofs.Exp.FarPrediction.FullRows

/-! Truncation error in the full affine path and the isometry cancellation (L1386–L1393). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof ObsFold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G')

/-- The fine part of the affine source, zero at block rows. -/
@[expose] noncomputable def finePath (c₀ : ℝ) (A : EdgeOf G → EdgeOf G → ℝ)
    (t : G → E → F) (h : RowOf G ⊕ G') (z : E) : F :=
  Sum.elim (fun r => rowPath T c₀ A t r z) (fun _ => 0) h

/-- The linear affine source before restricting to the chosen region. -/
@[expose] noncomputable def affinePath (c₀ : ℝ) (O : StepOps G G')
    (t : G → E → F) (v : G' → E → F) (h : RowOf G ⊕ G') (z : E) : F :=
  finePath (G' := G') T c₀ O.root t h z -
    act O.isoM (fun r => rowPath T' c₀ O.root' v r z) h

/-- The square root row with the observation component `-Q`. -/
@[expose] noncomputable def signedPath (c₀ : ℝ) (O : StepOps G G')
    (w : G → E → F) (h : RowOf G ⊕ G') (z : E) : F :=
  Sum.elim (fun r => rowPath T c₀ O.root w r z)
    (fun Y => -act O.avg (fun x => w x z) Y) h

omit [AddCommGroup G'] in
private theorem fine_path_error {t : G → E → F} {D B R S ε c₀ : ℝ}
    (ht : FieldJets t D B) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    {A A' : EdgeOf G → EdgeOf G → ℝ} (hA : RowBudget A R) (hA' : RowBudget A' S)
    (h : RowBudget (fun x y => A x y - A' x y) ε) :
    FieldJets (fun h z => finePath (G' := G') T c₀ A t h z - finePath T c₀ A' t h z)
      (ε * (2 * D)) (ε * (2 * B)) := by
  have hb := ht.bound_nonneg
  have hr := row_path_error T ht hD hε (c₀ := c₀) hA hA' h
  refine ⟨fun h z => ?_, fun h => ?_, by positivity⟩
  · cases h with
    | inl h => exact hr.global h z
    | inr h =>
      refine ⟨by simp [finePath, contDiffAt_const], fun k hk => ?_⟩
      cases k <;> simp [finePath] <;> positivity
  · cases h with
    | inl h => exact hr.atZero h
    | inr h =>
      refine ⟨by simp [finePath, contDiffAt_const], fun k hk => ?_⟩
      cases k <;> simp [finePath] <;> positivity

theorem affine_path_error {t : G → E → F} {v : G' → E → F} {D B R ε c₀ : ℝ}
    (ht : FieldJets t D B) (hv : FieldJets v D B) (hD : 0 ≤ D)
    (hR : 1 ≤ R) (hε : 0 ≤ ε) (hc₀ : c₀ ≤ 1)
    {O O' : StepOps G G'} (hO : StepRowBudgets R O) (hO' : StepRowBudgets R O')
    (hcut : StepRowErrors ε O O') :
    FieldJets (fun h z => affinePath T T' c₀ O t v h z - affinePath T T' c₀ O' t v h z)
      ((2 + 4 * R) * ε * D) ((2 + 4 * R) * ε * B) := by
  let p := rowPath T' c₀ O.root' v
  let p' := rowPath T' c₀ O'.root' v
  have hfine := fine_path_error (G' := G') T ht hD hε (c₀ := c₀) hO.root hO'.root hcut.root
  have hcoarse := row_path_jets T' hv hD hR hc₀ hO.root'
  have hcoarse' := row_path_error T' hv hD hε (c₀ := c₀) hO.root' hO'.root' hcut.root'
  have hM := kernel_path_error hcoarse (by positivity) hε hO.isoM hO'.isoM hcut.isoM
  have hM' := hcoarse'.rowMap (by positivity) (by linarith : 0 ≤ R) hO'.isoM
  have h := (hfine.sub hM).sub hM'
  have he (h : RowOf G ⊕ G') (z : E) :
      (finePath T c₀ O.root t h z - finePath T c₀ O'.root t h z) -
      (act O.isoM (fun r => p r z) h - act O'.isoM (fun r => p r z) h) -
      act O'.isoM (fun r => p r z - p' r z) h =
      affinePath T T' c₀ O t v h z - affinePath T T' c₀ O' t v h z := by
    have hsum (f : RowOf G' → E → F) (hf : FieldJets f (R * (2 * D)) (R * (2 * B))) :
        Summable (fun r => O'.isoM h r • f r z) := by
      apply ((hO'.isoM h).1.mul_right (R * (2 * D))).of_norm_bounded
      intro r
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [norm_iteratedFDeriv_zero] using (hf.global r z).bound 0 (by omega))
        (abs_nonneg _)
    have hp' := row_path_jets T' hv hD hR hc₀ hO'.root'
    have hsub : act O'.isoM (fun r => p r z - p' r z) h =
        act O'.isoM (fun r => p r z) h - act O'.isoM (fun r => p' r z) h := by
      simp only [act, smul_sub]
      exact (hsum _ hcoarse).tsum_sub (hsum _ hp')
    rw [hsub]
    simp only [affinePath, p, p']
    abel
  exact (h.congr he).weaken (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem affine_path_cancel (c₀ : ℝ) (O : StepOps G G') (he : O.IsExact T.step T'.step c₀)
    (hroot : AbsBound O.root) (hroot' : AbsBound O.root')
    (hM : AbsBound (fun x y => O.isoM (Sum.inl x) y))
    (hM' : AbsBound (fun x y => O.isoM (Sum.inr x) y))
    (hP : AbsBound O.pred) (hQ : AbsBound O.avg)
    (t : G → E → F) (v : G' → E → F) (z : E) {B C : ℝ} (hB : 0 ≤ B)
    (hv : ∀ y, ‖v y z‖ ≤ B) (ht : ∀ x, ‖t x z‖ ≤ C)
    (hq : act O.avg (fun x => t x z) = fun y => v y z) (h : RowOf G ⊕ G') :
    affinePath T T' c₀ O t v h z =
      signedPath T c₀ O (fun x z => t x z - act O.pred (fun y => v y z) x) h z := by
  have hD := row_abs_torus T c₀ hroot
  have hD' := row_abs_torus T' c₀ hroot'
  have hp₀ := act_bounded hP hB hv
  obtain ⟨M, hM₀, hp⟩ := hp₀
  have hw (x : G) : ‖t x z - act O.pred (fun y => v y z) x‖ ≤ C + M :=
    (norm_sub_le _ _).trans (add_le_add (ht x) (hp x))
  have hlin := linear_cancel O T.step T'.step c₀ he hD hD' hM hM' hP hQ
    (fun y => v y z) (fun x => t x z) hB hv ht hq
  have hrow (r : RowOf G') :
      rowPath T' c₀ O.root' v r z = act (rowKer T'.step c₀ O.root') (fun y => v y z) r := by
    rw [act_row T' c₀ hroot' _ hv]
    rfl
  cases h with
  | inl h =>
    simp only [affinePath, finePath, Sum.elim_inl, signedPath]
    simp_rw [hrow]
    have h₁ := congrFun hlin.1 h
    simp only [Pi.sub_apply] at h₁
    have hw' : ((fun x => t x z) - act O.pred (fun y => v y z)) =
        fun x => t x z - act O.pred (fun y => v y z) x := rfl
    rw [hw', act_row T c₀ hroot _ ht, act_row T c₀ hroot _ hw] at h₁
    exact h₁
  | inr Y =>
    simp only [affinePath, finePath, Sum.elim_inr, zero_sub, signedPath]
    simp_rw [hrow]
    exact congrFun hlin.2 Y

omit [AddCommGroup G'] in
theorem signed_path_error {w : G → E → F} {D B R S ε c₀ : ℝ}
    (hw : FieldJets w D B) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    {O O' : StepOps G G'}
    (hroot : RowBudget O.root R) (hroot' : RowBudget O'.root S)
    (hcut : RowBudget (fun x y => O.root x y - O'.root x y) ε)
    (havg : O.avg = O'.avg) :
    FieldJets (fun h z => signedPath T c₀ O w h z - signedPath T c₀ O' w h z)
      (ε * (2 * D)) (ε * (2 * B)) := by
  have hb := hw.bound_nonneg
  have hr := row_path_error T hw hD hε (c₀ := c₀) hroot hroot' hcut
  refine ⟨fun h z => ?_, fun h => ?_, by positivity⟩
  · cases h with
    | inl h => exact hr.global h z
    | inr h =>
      refine ⟨by simp [signedPath, havg, contDiffAt_const], fun k hk => ?_⟩
      cases k <;> simp [signedPath, havg] <;> positivity
  · cases h with
    | inl h => exact hr.atZero h
    | inr h =>
      refine ⟨by simp [signedPath, havg, contDiffAt_const], fun k hk => ?_⟩
      cases k <;> simp [signedPath, havg] <;> positivity

theorem affine_path_compare {t : G → E → F} {v : G' → E → F}
    {w : G → E → F} {D B D' B' R ε c₀ : ℝ}
    (ht : FieldJets t D B) (hv : FieldJets v D B) (hw : FieldJets w D' B')
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hR : 1 ≤ R) (hε : 0 ≤ ε) (hc₀ : c₀ ≤ 1)
    {O O' : StepOps G G'} (hO : StepRowBudgets R O) (hO' : StepRowBudgets R O')
    (hcut : StepRowErrors ε O O') (havg : O.avg = O'.avg)
    (he : ∀ h z, affinePath T T' c₀ O t v h z = signedPath T c₀ O w h z) :
    FieldJets (fun h z => affinePath T T' c₀ O' t v h z - signedPath T c₀ O' w h z)
      (ε * (2 * D') + (2 + 4 * R) * ε * D)
      (ε * (2 * B') + (2 + 4 * R) * ε * B) := by
  have hf := affine_path_error T T' ht hv hD hR hε hc₀ hO hO' hcut
  have hs := signed_path_error T hw hD' hε (c₀ := c₀) hO.root hO'.root hcut.root havg
  apply (hs.sub hf).congr
  intro h z
  rw [he h z]
  abel

end SigmaModel.FarPrediction
