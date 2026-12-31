module

public import SigmaModel.Proofs.Step.Symmetry.Vector
public import SigmaModel.Proofs.Step.Symmetry.Wick
public import SigmaModel.Statements.Step.Poly

/-!
# Spatial action on the formal step (FormalSymmetry, L1093, L1900–L1934)
All fields are transformed in the same action; a directed row has its orientation sign.
-/

@[expose] public section

namespace SigmaModel.StepSymmetry

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The geometric and kernel identities needed by the formal step for a spatial action. -/
structure SpatialAction (I : FormalInput G G') where
  fine : G ≃ G
  coarse : G' ≃ G'
  rows : RowOf G ≃ RowOf G
  rows' : RowOf G' ≃ RowOf G'
  faces : G' ≃ G'
  sign : RowOf G → ℝ
  sign' : RowOf G' → ℝ
  signFace : G' → ℝ
  sign_sq : ∀ r, sign r * sign r = 1
  sign'_sq : ∀ r, sign' r * sign' r = 1
  signFace_sq : ∀ r, signFace r * signFace r = 1
  parent : ∀ x, I.parent (fine x) = coarse (I.parent x)
  cov : KernelMoved fine fine (fun _ => 1) (fun _ => 1) I.ops.cov
  avg : KernelMoved coarse fine (fun _ => 1) (fun _ => 1) I.ops.avg
  row : KernelMoved rows fine sign (fun _ => 1) I.rows
  row' : KernelMoved rows' coarse sign' (fun _ => 1) I.rows'
  isoM : KernelMoved (Equiv.sumCongr rows coarse) rows'
    (Sum.elim sign fun _ => 1) sign' I.ops.isoM
  isoN : KernelMoved (Equiv.sumCongr rows' faces) rows'
    (Sum.elim sign' signFace) sign' I.ops.isoN
  fineWeight : ∀ Y r, I.rowWeight (coarse Y) (.inl (rows r)) = I.rowWeight Y (.inl r)
  coarseWeight : ∀ Y r, I.bondWeight (coarse Y) (rows' r) = I.bondWeight Y r
  faceWeight : ∀ Y Z, I.normalWeight (coarse Y) (.inr (faces Z)) = I.normalWeight Y (.inr Z)
  disp : Site 0 0 → Site 0 0
  disp_move : ∀ o r, fine (o + I.fine.proj (toLattice r)) =
    fine o + I.fine.proj (toLattice (disp r))
  unitSum : ∀ H : Site 0 0 → Formal G G',
    (∑ μ : Fin 2, (H (disp (step 0 0 μ)) + H (disp (-step 0 0 μ)))) =
      ∑ μ : Fin 2, (H (step 0 0 μ) + H (-step 0 0 μ))
  symSum : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (H : (Fin h → Site 0 0 × Site 0 0) → Formal G G'),
    ∑ γ ∈ I.sym, H (fun j => (disp (sqMap γ (r j).1), disp (sqMap γ (r j).2))) =
      ∑ γ ∈ I.sym, H (mapPairs γ r)

namespace SpatialAction

variable {I : FormalInput G G'} (A : SpatialAction I)

abbrev full := Equiv.sumCongr A.rows A.coarse
abbrev normal := Equiv.sumCongr A.rows' A.faces
abbrev fullSign : RowOf G ⊕ G' → ℝ := Sum.elim A.sign fun _ => 1
abbrev normalSign : RowOf G' ⊕ G' → ℝ := Sum.elim A.sign' A.signFace

private theorem full_sq (r : RowOf G ⊕ G') : A.fullSign r * A.fullSign r = 1 := by
  cases r <;> simp [fullSign, A.sign_sq]

private theorem normal_sq (r : RowOf G' ⊕ G') : A.normalSign r * A.normalSign r = 1 := by
  cases r <;> simp [normalSign, A.sign'_sq, A.signFace_sq]

private theorem cov_eq (x y : G) : I.ops.cov (A.fine x) (A.fine y) = I.ops.cov x y := by
  simpa only [one_mul] using A.cov x y

private theorem full_move :
    KernelMoved A.full A.fine A.fullSign (fun _ => 1) I.full := by
  intro h x
  cases h with
  | inl r => exact A.row r x
  | inr Y =>
    have h := A.avg Y x
    simp only [full, Equiv.sumCongr_apply, Sum.map_inr, FormalInput.full,
      Sum.elim_inr, one_mul, fullSign, h]

private theorem prec_move (x y : G) : I.prec (A.fine x) (A.fine y) = I.prec x y := by
  have h := kernel_mul_move (kernel_transpose_move A.row) A.row A.sign_sq x y
  have h' := kernel_mul_move (kernel_transpose_move A.avg) A.avg
    (fun _ => one_mul (1 : ℝ)) x y
  unfold FormalInput.prec StepOps.gram
  simp only [FormalInput.rows] at h
  simp only [h, h', one_mul]

private theorem ref_move (x : G) : VecMoved A.fine A.coarse 1 (I.ref x) (I.ref (A.fine x)) := by
  rw [FormalInput.ref, FormalInput.ref, A.parent]
  exact spin_move A.fine A.coarse _

private theorem dual_move (r : RowOf G') :
    VecMoved A.fine A.coarse (A.sign' r) (I.dual r) (I.dual (A.rows' r)) :=
  kernel_vec_move A.fine A.coarse A.row' (fun _ => one_mul _) (spin_move A.fine A.coarse) r

private theorem carry_move (r : RowOf G ⊕ G') :
    VecMoved A.fine A.coarse (A.fullSign r) (I.carry r) (I.carry (A.full r)) :=
  kernel_vec_move A.fine A.coarse A.isoM A.sign'_sq A.dual_move r

private theorem physicalIn_move {q : G → FormalVec G G'} {d : G' → FormalVec G G'}
    (hq : ∀ x, VecMoved A.fine A.coarse 1 (q x) (q (A.fine x)))
    (hd : ∀ Y, VecMoved A.fine A.coarse 1 (d Y) (d (A.coarse Y))) (r : RowOf G ⊕ G') :
    VecMoved A.fine A.coarse (A.fullSign r)
      (Sum.elim (kerVec I.rows q) (fun Y => outSpin Y - d Y) r)
      (Sum.elim (kerVec I.rows q) (fun Y => outSpin Y - d Y) (A.full r)) := by
  cases r with
  | inl r => exact kernel_vec_move A.fine A.coarse A.row (fun _ => one_mul _) hq r
  | inr Y => exact (spin_move A.fine A.coarse Y).sub A.fine A.coarse (hd Y)

private theorem physicalAt_move {q : G → FormalVec G G'} {d : G' → FormalVec G G'}
    (hq : ∀ x, VecMoved A.fine A.coarse 1 (q x) (q (A.fine x)))
    (hd : ∀ Y, VecMoved A.fine A.coarse 1 (d Y) (d (A.coarse Y))) (r : RowOf G ⊕ G') :
    VecMoved A.fine A.coarse (A.fullSign r)
      (I.physicalAt q d r) (I.physicalAt q d (A.full r)) :=
  (A.physicalIn_move hq hd r).sub A.fine A.coarse (A.carry_move r)

private theorem offset_move (r : RowOf G ⊕ G') :
    VecMoved A.fine A.coarse (A.fullSign r) (I.offset r) (I.offset (A.full r)) :=
  A.physicalAt_move A.ref_move (spin_move A.fine A.coarse) r

private theorem mean_move (x : G) : VecMoved A.fine A.coarse 1 (I.mean x) (I.mean (A.fine x)) := by
  unfold FormalInput.mean
  apply VecMoved.neg A.fine A.coarse
  apply tang_moved A.fine A.coarse (A.ref_move x)
  apply kernel_vec_move A.fine A.coarse A.cov (fun _ => one_mul _)
  intro y
  apply tang_moved A.fine A.coarse (A.ref_move y)
  exact kernel_vec_move A.fine A.coarse (kernel_transpose_move A.full_move)
    A.full_sq A.offset_move y

private theorem residual_move (r : RowOf G ⊕ G') :
    VecMoved A.fine A.coarse (A.fullSign r) (I.residual r) (I.residual (A.full r)) :=
  (kernel_vec_move A.fine A.coarse A.full_move (fun _ => one_mul _) A.mean_move r).add
    A.fine A.coarse (A.offset_move r)

private theorem chart_move (x : G) :
    VecMoved A.fine A.coarse 1 (I.chart x) (I.chart (A.fine x)) := by
  unfold FormalInput.chart
  apply VecMoved.add A.fine A.coarse (A.mean_move x)
  apply VecMoved.scalar A.fine A.coarse _ (renameFormal_g A.fine A.coarse).symm
  exact tang_moved A.fine A.coarse (A.ref_move x) (vec_leg A.fine A.coarse (.noise x))

private theorem dot_sq {s : ℝ} {U V U' V' : FormalVec G G'}
    (hs : s * s = 1) (hU : VecMoved A.fine A.coarse s U U')
    (hV : VecMoved A.fine A.coarse s V V') :
    formalDot U' V' = renameFormal A.fine A.coarse (formalDot U V) := by
  rw [dot_moved A.fine A.coarse hU hV, hs, one_smul]

private theorem fineSpin_move (x : G) :
    VecMoved A.fine A.coarse 1 (I.fineSpin x) (I.fineSpin (A.fine x)) := by
  unfold FormalInput.fineSpin
  apply VecMoved.add A.fine A.coarse _ (A.chart_move x)
  apply VecMoved.scalar A.fine A.coarse (A.ref_move x)
  rw [A.dot_sq (one_mul _) (A.chart_move x) (A.chart_move x), sqrt_move]

private theorem blockMean_move (Y : G') :
    VecMoved A.fine A.coarse 1 (I.blockMean Y) (I.blockMean (A.coarse Y)) :=
  kernel_vec_move A.fine A.coarse A.avg (fun _ => one_mul _) A.fineSpin_move Y

private theorem blockDir_move (Y : G') :
    VecMoved A.fine A.coarse 1 (I.blockDir Y) (I.blockDir (A.coarse Y)) := by
  unfold FormalInput.blockDir
  apply VecMoved.scalar A.fine A.coarse (A.blockMean_move Y)
  rw [← invSqrt_move, map_sub, map_one,
    A.dot_sq (one_mul _) (A.blockMean_move Y) (A.blockMean_move Y)]

private theorem phys_move (r : RowOf G ⊕ G') :
    VecMoved A.fine A.coarse (A.fullSign r) (I.physical r) (I.physical (A.full r)) :=
  A.physicalAt_move A.fineSpin_move A.blockDir_move r

private theorem cross_move (r : RowOf G') :
    I.crossTerm (A.rows' r) = renameFormal A.fine A.coarse (I.crossTerm r) := by
  unfold FormalInput.crossTerm
  apply A.dot_sq (A.sign'_sq r) (A.dual_move r)
  exact (kernel_vec_move A.fine A.coarse (kernel_transpose_move A.isoM)
    A.full_sq (A.physicalIn_move A.fineSpin_move A.blockDir_move) r).sub
      A.fine A.coarse (A.dual_move r)

private theorem normal_move (r : RowOf G' ⊕ G') :
    I.normalTerm (A.normal r) = renameFormal A.fine A.coarse (I.normalTerm r) := by
  unfold FormalInput.normalTerm
  have h := kernel_vec_move A.fine A.coarse A.isoN A.sign'_sq A.dual_move r
  rw [A.dot_sq (A.normal_sq r) h h, map_smul]

private theorem defect_move (r : RowOf G') :
    I.defectTerm (A.rows' r) = renameFormal A.fine A.coarse (I.defectTerm r) := by
  unfold FormalInput.defectTerm
  rw [map_smul]
  apply congrArg ((1 / 2 : ℝ) • ·)
  apply A.dot_sq (A.sign'_sq r) (A.dual_move r)
  apply VecMoved.sub A.fine A.coarse
  · apply VecMoved.sub A.fine A.coarse (A.dual_move r)
    exact kernel_vec_move A.fine A.coarse (kernel_transpose_move A.isoM)
      A.full_sq A.carry_move r
  · exact kernel_vec_move A.fine A.coarse (kernel_transpose_move A.isoN)
      A.normal_sq (kernel_vec_move A.fine A.coarse A.isoN A.sign'_sq A.dual_move) r

private theorem relative_move (o : G) (r : Site 0 0) :
    VecMoved A.fine A.coarse 1 (I.relative o r) (I.relative (A.fine o) (A.disp r)) := by
  unfold FormalInput.relative
  rw [← A.disp_move]
  exact tang_moved A.fine A.coarse (A.fineSpin_move o) (A.fineSpin_move _)

private theorem square_move (o : G) :
    I.square (A.fine o) = renameFormal A.fine A.coarse (I.square o) := by
  unfold FormalInput.square
  simp only [map_smul, map_sum, map_add]
  simp only [← A.dot_sq (one_mul (1 : ℝ)) (A.relative_move o _) (A.relative_move o _)]
  exact congrArg ((1 / 4 : ℝ) • ·) (A.unitSum
    (fun r => formalDot (I.relative (A.fine o) r) (I.relative (A.fine o) r))).symm

private theorem poly_move (o : G) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    I.polyAt (A.fine o) r = renameFormal A.fine A.coarse (I.polyAt o r) := by
  unfold FormalInput.polyAt
  simp only [map_sub, map_smul, map_sum, map_prod]
  have hC : renameFormal A.fine A.coarse
      (if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • I.square o else 0) =
      (if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • I.square (A.fine o) else 0) := by
    split_ifs
    · rw [map_smul, ← A.square_move]
    · rw [map_zero]
  rw [hC]
  simp only [← A.dot_sq (one_mul (1 : ℝ)) (A.relative_move o _) (A.relative_move o _)]
  have hS := A.symSum r (fun s => ∏ i,
    formalDot (I.relative (A.fine o) (s i).1) (I.relative (A.fine o) (s i).2))
  simp only [mapPairs] at hS
  rw [hS]

private theorem sum_move {α : Type*} (p : α ≃ α) {U V : α → Formal G G'}
    (h : ∀ x, V (p x) = renameFormal A.fine A.coarse (U x)) :
    formalSum V = renameFormal A.fine A.coarse (formalSum U) := by
  rw [← formalSum_reindex p, renameFormal_sum]
  congr 1
  funext x
  exact h x

private theorem radial_move (x y : G) :
    I.radial (A.fine x) (A.fine y) = renameFormal A.fine A.coarse (I.radial x y) := by
  unfold FormalInput.radial
  rw [A.prec_move, map_smul]
  apply congrArg (fun F : Formal G G' => (-(I.prec x y) / 2) • F)
  have h := (A.ref_move x).sub A.fine A.coarse (A.ref_move y)
  exact A.dot_sq (one_mul _) h h

private theorem covRadial_move (x y : G) :
    I.covRadial (A.fine x) (A.fine y) = renameFormal A.fine A.coarse (I.covRadial x y) := by
  unfold FormalInput.covRadial
  apply A.sum_move A.fine
  intro z
  rw [A.cov_eq, A.radial_move, map_smul]

private theorem mixed_move {U : G → FormalVec G G'}
    (hu : ∀ x, VecMoved A.fine A.coarse 1 (U x) (U (A.fine x))) (w : G) :
    I.mixed U (A.fine w) = renameFormal A.fine A.coarse (I.mixed U w) := by
  unfold FormalInput.mixed
  apply A.sum_move A.fine
  intro x
  rw [A.prec_move, A.dot_sq (one_mul _) (A.ref_move w) (hu x), map_smul]

private theorem tangentForm_move {U : G → FormalVec G G'}
    (hu : ∀ x, VecMoved A.fine A.coarse 1 (U x) (U (A.fine x))) (x : G) :
    I.tangentForm U (A.fine x) = renameFormal A.fine A.coarse (I.tangentForm U x) := by
  unfold FormalInput.tangentForm
  apply A.sum_move A.fine
  intro w
  rw [A.prec_move, A.dot_sq (one_mul _) (A.ref_move w) (hu x), map_mul, map_smul]
  congr 1
  apply A.sum_move A.fine
  intro z
  rw [A.cov_eq, A.mixed_move hu, map_sub, map_smul]
  congr 1
  apply A.sum_move A.fine
  intro w'
  rw [A.covRadial_move, A.cov_eq, map_mul, map_smul]

private theorem siteWeight_move (Y : G') (x : G) :
    I.siteWeight (A.coarse Y) (A.fine x) = I.siteWeight Y x := by
  unfold FormalInput.siteWeight
  rw [A.parent x, A.coarse.injective.eq_iff]

private theorem rowWeight_move (Y : G') (r : RowOf G ⊕ G') :
    I.rowWeight (A.coarse Y) (A.full r) = I.rowWeight Y r := by
  classical
  cases r with
  | inl r => exact A.fineWeight Y r
  | inr Z =>
    change (if A.coarse Z = A.coarse Y then (1 : ℝ) else 0) =
      (if Z = Y then 1 else 0)
    rw [A.coarse.injective.eq_iff]

private theorem normalWeight_move (Y : G') (r : RowOf G' ⊕ G') :
    I.normalWeight (A.coarse Y) (A.normal r) = I.normalWeight Y r := by
  cases r with
  | inl r => exact A.coarseWeight Y r
  | inr Z => exact A.faceWeight Y Z

private theorem squares_move (r : RowOf G ⊕ G') :
    formalDot (I.physical (A.full r)) (I.physical (A.full r)) -
        formalDot (kerVec I.full I.chart (A.full r) + I.offset (A.full r))
          (kerVec I.full I.chart (A.full r) + I.offset (A.full r)) +
        formalDot (I.residual (A.full r)) (I.residual (A.full r)) =
      renameFormal A.fine A.coarse
        (formalDot (I.physical r) (I.physical r) -
          formalDot (kerVec I.full I.chart r + I.offset r)
            (kerVec I.full I.chart r + I.offset r) +
          formalDot (I.residual r) (I.residual r)) := by
  have h := (kernel_vec_move A.fine A.coarse A.full_move (fun _ => one_mul _) A.chart_move r).add
    A.fine A.coarse (A.offset_move r)
  simp only [map_add, map_sub, A.dot_sq (A.full_sq r) (A.phys_move r) (A.phys_move r),
    A.dot_sq (A.full_sq r) h h, A.dot_sq (A.full_sq r) (A.residual_move r) (A.residual_move r)]

private theorem exponent_move (Y : G') :
    I.exponentAt (A.coarse Y) = renameFormal A.fine A.coarse (I.exponentAt Y) := by
  unfold FormalInput.exponentAt
  simp only [map_sub, map_add, map_mul, map_pow, map_smul, map_sum, renameFormal_g]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              apply A.sum_move A.fine
              intro x
              rw [A.siteWeight_move,
                A.dot_sq (one_mul _) (A.chart_move x) (A.chart_move x),
                halfLog_move, map_smul]
            · apply A.sum_move A.rows'
              intro r
              rw [A.coarseWeight, A.cross_move, A.defect_move, map_smul, map_add]
          · apply A.sum_move A.normal
            intro r
            rw [A.normalWeight_move, A.normal_move, map_smul]
        · apply Finset.sum_congr rfl
          intro p _
          congr 1
          apply A.sum_move A.fine
          intro o
          simp only [A.siteWeight_move, map_smul]
          congr 1
          rw [renameFormal_sum]
          congr 1
          funext r
          rw [A.poly_move, map_smul]
      · congr 1
        apply A.sum_move A.full
        intro r
        rw [A.rowWeight_move, A.squares_move, map_smul]
    · congr 1
      congr 1
      apply A.sum_move A.fine
      intro x
      rw [A.siteWeight_move, A.covRadial_move, map_smul, map_sub, map_smul]
      congr 1
      congr 1
      congr 1
      apply A.sum_move A.fine
      intro z
      rw [A.covRadial_move, A.covRadial_move, map_mul]
  · congr 1
    apply A.sum_move A.fine
    intro y
    rw [A.siteWeight_move, A.tangentForm_move A.chart_move, A.tangentForm_move A.mean_move,
      map_smul, map_sub]

private theorem term_move (j : ℕ) (Y : G') :
    I.term j (A.coarse Y) = renameGram A.fine A.coarse (I.term j Y) := by
  rw [FormalInput.term, A.exponent_move, renameFormal_coeff]
  rfl

private theorem second_move (Y : G') :
    I.second (A.coarse Y) = renameGram A.fine A.coarse (I.second Y) := by
  unfold FormalInput.second FormalInput.avgNoise
  rw [A.term_move, ← gramMean_move A.fine A.coarse A.cov_eq, map_neg]

private theorem fourth_move (Y : G') :
    I.fourth (A.coarse Y) = renameGram A.fine A.coarse (I.fourth Y) := by
  unfold FormalInput.fourth FormalInput.avgNoise
  rw [A.term_move, ← gramMean_move A.fine A.coarse A.cov_eq, map_sub, map_neg, map_smul]
  congr 1
  congr 1
  rw [← gramSum_reindex A.coarse, renameGram_sum]
  congr 1
  funext Z
  rw [A.term_move, A.term_move, gramCov_move A.fine A.coarse A.cov_eq]

private theorem second_fixed (Y : G') :
    renameGram A.fine (Equiv.refl G') (I.second Y) = I.second Y := by
  simp only [FormalInput.second, FormalInput.avgNoise, map_neg, gramMean_noise_fixed]

private theorem fourth_fixed (Y : G') :
    renameGram A.fine (Equiv.refl G') (I.fourth Y) = I.fourth Y := by
  simp only [FormalInput.fourth, FormalInput.avgNoise, map_sub, map_neg, map_smul,
    renameGram_sum, gramMean_noise_fixed, gramCov_noise_fixed]

theorem second_isMoved (Y : G') : Gram.IsMoved A.coarse (I.second Y) (I.second (A.coarse Y)) := by
  apply isMoved_of_rename
  rw [A.second_move, renameGram_split A.fine A.coarse, A.second_fixed]

theorem fourth_isMoved (Y : G') : Gram.IsMoved A.coarse (I.fourth Y) (I.fourth (A.coarse Y)) := by
  apply isMoved_of_rename
  rw [A.fourth_move, renameGram_split A.fine A.coarse, A.fourth_fixed]

theorem energy_isMoved (Y : G') (j : ℕ) :
    Gram.IsMoved A.coarse (PowerSeries.coeff j (I.energyAt Y))
      (PowerSeries.coeff j (I.energyAt (A.coarse Y))) := by
  apply isMoved_of_rename
  rw [← renameFormal_coeff]
  congr 1
  unfold FormalInput.energyAt
  rw [map_smul]
  congr 1
  rw [renameFormal_sum]
  conv_rhs => rw [← formalSum_reindex A.rows']
  congr 1
  funext r
  have h := kernel_vec_move (Equiv.refl G) A.coarse A.row' (fun _ => one_mul _)
    (spin_move (Equiv.refl G) A.coarse) r
  rw [A.coarseWeight, dot_moved (Equiv.refl G) A.coarse h h, A.sign'_sq, one_smul, map_smul]

end SpatialAction

end SigmaModel.StepSymmetry
