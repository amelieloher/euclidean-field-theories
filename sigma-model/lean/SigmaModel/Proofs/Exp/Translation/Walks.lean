module

public import SigmaModel.Proofs.Exp.Translation.StateEnergy
public import SigmaModel.Proofs.Exp.Translation.MatrixReindex

/-! Translation of the walk sums of WeightTranslation (L1460–L1461, L1604–L1634, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

noncomputable local instance (P : Finset Lattice) : DecidableEq P :=
  @Subtype.instDecidableEq Lattice (fun x => x ∈ P) (Classical.decEq Lattice)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s
local notation "d" => D.g.mat *ᵥ a

theorem freeIn_shift (R : Finset Lattice) :
    (X).freeIn s' (R.image (siteShift a)) =
      ((X).freeIn s R).image (siteShift d) := by
  classical
  unfold StepOn.freeIn StepOn.sites
  rw [sitesOf_shift, show (X).free (s').B (s').m =
    ((X).free s.B s.m).image (siteShift d) from free_shift a s.B s.m]
  ext z
  obtain ⟨x, rfl⟩ := (Equiv.addRight d).surjective z
  change x + d ∈ _ ↔ x + d ∈ _
  simp only [Finset.mem_inter, mem_siteShift_image]

@[expose] noncomputable def walkEquiv (R : Finset Lattice) :
    (X).freeIn s R ≃ (X).freeIn s' (R.image (siteShift a)) :=
  regionEquiv (Equiv.addRight d) _ _ (fun x => by
    rw [freeIn_shift a s]
    exact (mem_siteShift_image d ((X).freeIn s R) x).symm)

@[simp] theorem walkEquiv_val (R : Finset Lattice) (x : (X).freeIn s R) :
    (walkEquiv a s R x).val = x.val + d := rfl

include h

theorem walkA_shift (R : Finset Lattice) :
    pullMatrix (walkEquiv a s R) ((X).walkA s' (R.image (siteShift a))) =
      (X).walkA s R := by
  ext i j
  exact prec_shift (F := F) (K := K) h a i.val j.val

theorem walkC_shift (R : Finset Lattice) :
    pullMatrix (walkEquiv a s R) ((X).walkC s' (R.image (siteShift a))) =
      (X).walkC s R := by
  ext i j
  exact covK_shift (F := F) (K := K) h a s.B s.m i.val j.val 0

theorem walkT_shift (R : Finset Lattice) :
    (X).walkT s' (R.image (siteShift a)) ∘ walkEquiv a s R = (X).walkT s R := by
  funext x
  exact parent_shift (F := F) (K := K) h a s x.val

theorem windowDefect_shift (v : ℝ) (x y : Lattice) :
    @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
      ((X).free (s').B (s').m) D.range v (x + d) (y + d) =
      @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free s.B s.m) D.range v x y := by
  rw [show (X).free (s').B (s').m = ((X).free s.B s.m).image (siteShift d) from
    free_shift a s.B s.m, siteShift_image_map]
  exact @windowDefect_reindex Lattice (Classical.decEq Lattice) _ _ _ _ _ (Equiv.addRight d)
    (prec_shift (F := F) (K := K) h a)
    (fun x y => by simp [ExpReferenceWindows.plane_dist]) x y

theorem walkH_shift (R : Finset Lattice) :
    pullMatrix (walkEquiv a s R) ((X).walkH s' (R.image (siteShift a))) =
      (X).walkH s R := by
  classical
  classical
  let e := walkEquiv (D := D) (F := F) (K := K) a s R
  let U' : Matrix ((X).freeIn s' (R.image (siteShift a)))
      ((X).freeIn s' (R.image (siteShift a))) ℝ := Matrix.of fun x y =>
    @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
      ((X).free (s').B (s').m) D.range 0 x y
  let U : Matrix ((X).freeIn s R) ((X).freeIn s R) ℝ := Matrix.of fun x y =>
    @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
      ((X).free s.B s.m) D.range 0 x y
  have hU : pullMatrix e U' = U := by
    ext x y
    exact windowDefect_shift (F := F) (K := K) h a s 0 x.val y.val
  have hi : pullMatrix e (1 + U')⁻¹ = (1 + U)⁻¹ := by
    rw [pullMatrix_inv, map_add, map_one, hU]
  change pullMatrix e ((1 + U')⁻¹ * (X).walkA s' (R.image (siteShift a))) =
    (1 + U)⁻¹ * (X).walkA s R
  rw [map_mul, hi, walkA_shift (F := F) (K := K) h a s]

private theorem traceWalk_shift (R : Finset Lattice) (x : (X).freeIn s R)
    (M : Matrix ((X).freeIn s R) ((X).freeIn s R) ℝ)
    (M' : Matrix ((X).freeIn s' (R.image (siteShift a)))
      ((X).freeIn s' (R.image (siteShift a))) ℝ)
    (hM : pullMatrix (walkEquiv a s R) M' = M) (j : ℕ) :
    traceTerm ((X).walkC s' (R.image (siteShift a)))
      (chordMat M' ((X).walkT s' (R.image (siteShift a)))) j (walkEquiv a s R x) =
      traceTerm ((X).walkC s R) (chordMat M ((X).walkT s R)) j x := by
  have he := traceTerm_reindex (walkEquiv a s R) ((X).walkC s' (R.image (siteShift a)))
    (chordMat M' ((X).walkT s' (R.image (siteShift a)))) j x
  rw [← chordMat_reindex, hM, walkT_shift (F := F) (K := K) h a s,
    walkC_shift (F := F) (K := K) h a s] at he
  exact he.symm

private theorem tangentWalk_shift (R : Finset Lattice) (x : (X).freeIn s R)
    (M : Matrix ((X).freeIn s R) ((X).freeIn s R) ℝ)
    (M' : Matrix ((X).freeIn s' (R.image (siteShift a)))
      ((X).freeIn s' (R.image (siteShift a))) ℝ)
    (hM : pullMatrix (walkEquiv a s R) M' = M)
    (z : (X).freeIn s' (R.image (siteShift a)) → Amb n) (j : ℕ) :
    tangentTerm D.b M' ((X).walkC s' (R.image (siteShift a)))
      (chordMat M' ((X).walkT s' (R.image (siteShift a))))
      ((X).walkT s' (R.image (siteShift a))) z j (walkEquiv a s R x) =
    tangentTerm D.b M ((X).walkC s R) (chordMat M ((X).walkT s R)) ((X).walkT s R)
      (z ∘ walkEquiv a s R) j x := by
  have he := tangentTerm_reindex (walkEquiv a s R) D.b M'
    ((X).walkC s' (R.image (siteShift a))) (chordMat M' ((X).walkT s' (R.image (siteShift a))))
    ((X).walkT s' (R.image (siteShift a))) z j x
  rw [← chordMat_reindex, hM, walkT_shift (F := F) (K := K) h a s,
    walkC_shift (F := F) (K := K) h a s] at he
  exact he.symm

private theorem coordWalk_shift (R : Finset Lattice) :
    (fun y : (X).freeIn s' (R.image (siteShift a)) => (X).coord (s').V (s').q y) ∘
      walkEquiv a s R = (fun y : (X).freeIn s R => (X).coord s.V s.q y) :=
  funext fun y => coord_shift (F := F) (K := K) h a s y.val

private theorem muWalk_shift (R : Finset Lattice) :
    (fun y : (X).freeIn s' (R.image (siteShift a)) => (X).mu s' y) ∘
      walkEquiv a s R = (fun y : (X).freeIn s R => (X).mu s y) :=
  funext fun y => mu_shift (F := F) (K := K) h a s y.val

theorem matAt_shift (R : Finset Lattice) (j : ℕ) (x : (X).freeIn s R) :
    (X).matAt s' (R.image (siteShift a)) j (walkEquiv a s R x) = (X).matAt s R j x := by
  unfold StepOn.matAt
  dsimp only
  have hA := walkA_shift (F := F) (K := K) h a s R
  rw [traceWalk_shift h a s R x _ _ hA,
    tangentWalk_shift h a s R x _ _ hA, tangentWalk_shift h a s R x _ _ hA,
    coordWalk_shift h a s R, muWalk_shift h a s R]

private theorem defectWalk_shift (R : Finset Lattice) (x : Lattice) (j : ℕ) :
    @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s' (R.image (siteShift a))) kerOne
      (@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free (s').B (s').m)
        D.range 0) j (x + d) =
      @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s R) kerOne
        (@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
          ((X).free s.B s.m)
          D.range 0) j x := by
  rw [freeIn_shift a s, siteShift_image_map]
  exact @walkDiag_reindex Lattice (Classical.decEq Lattice) _ _ _ _ _ _ (Equiv.addRight d)
    (fun x y => by simp [kerOne]) (windowDefect_shift (F := F) (K := K) h a s 0) x

private theorem resolventWalk_shift (R : Finset Lattice) (x : Lattice) (j : ℕ) (v : ℝ) :
    @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s' (R.image (siteShift a)))
      (@windowCov Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free (s').B (s').m)
        D.range v)
      (fun x y => -@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free (s').B (s').m)
        D.range v x y) j (x + d) =
      @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s R)
        (@windowCov Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist ((X).free s.B s.m)
          D.range v)
        (fun x y => -@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
          ((X).free s.B s.m)
          D.range v x y) j x := by
  rw [freeIn_shift a s, siteShift_image_map]
  exact @walkDiag_reindex Lattice (Classical.decEq Lattice) _ _ _ _ _ _ (Equiv.addRight d)
    (fun x y => covK_shift (F := F) (K := K) h a s.B s.m x y v)
    (fun x y => congrArg Neg.neg (windowDefect_shift (F := F) (K := K) h a s v x y)) x

private theorem resTangent_shift (R : Finset Lattice) (x : (X).freeIn s R)
    (z : (X).freeIn s' (R.image (siteShift a)) → Amb n) :
    (let A := (X).walkA s' (R.image (siteShift a))
     let H := (X).walkH s' (R.image (siteShift a))
     D.b / 2 * ∑ y, (H - A) (walkEquiv a s R x) y *
       inner ℝ (z (walkEquiv a s R x)) (z y)) =
    (let A := (X).walkA s R
     let H := (X).walkH s R
     D.b / 2 * ∑ y, (H - A) x y * inner ℝ ((z ∘ walkEquiv a s R) x) ((z ∘ walkEquiv a s R) y)) := by
  dsimp only
  congr 1
  rw [← (walkEquiv (D := D) (F := F) (K := K) a s R).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  have hA := congrArg (fun M => M x y) (walkA_shift (F := F) (K := K) h a s R)
  have hH := congrArg (fun M => M x y) (walkH_shift (F := F) (K := K) h a s R)
  simp only [pullMatrix_apply] at hA hH
  simp only [Matrix.sub_apply, hA, hH, Function.comp_apply]

theorem resAt_shift (R : Finset Lattice) (x : (X).freeIn s R) :
    (X).resAt s' (R.image (siteShift a)) (walkEquiv a s R x) = (X).resAt s R x := by
  classical
  unfold StepOn.resAt
  dsimp only
  have hA := walkA_shift (F := F) (K := K) h a s R
  have hH := walkH_shift (F := F) (K := K) h a s R
  have ht := resTangent_shift (F := F) (K := K) h a s R x (fun y => (X).coord (s').V (s').q y)
  have hm := resTangent_shift (F := F) (K := K) h a s R x (fun y => (X).mu s' y)
  rw [ht, hm]
  simp only [traceWalk_shift h a s R x _ _ hA, traceWalk_shift h a s R x _ _ hH,
    tangentWalk_shift h a s R x _ _ hA, tangentWalk_shift h a s R x _ _ hH,
    coordWalk_shift h a s R, muWalk_shift h a s R,
    walkEquiv_val, defectWalk_shift h a s, resolventWalk_shift h a s]

theorem walkSum_shift (o : Lattice) (P : Finset Lattice)
    (f : (R : Finset Lattice) → (X).freeIn s R → ℝ)
    (f' : (R : Finset Lattice) → (X).freeIn s' R → ℝ)
    (hf : ∀ R x, f' (R.image (siteShift a)) (walkEquiv a s R x) = f R x) :
    (X).walkSum s' f' (o + a) (P.image (siteShift a)) = (X).walkSum s f o P := by
  classical
  unfold StepOn.walkSum
  rw [Finset.powerset_image, Finset.sum_image
    (fun _ _ _ _ h => Finset.image_injective (siteShift_injective a) h)]
  apply Finset.sum_congr rfl
  intro R _
  let P' := P.image (siteShift a)
  let R' := R.image (siteShift a)
  let _ : DecidableEq Lattice := Classical.decEq Lattice
  have hs : P' \ R' = (P \ R).image (siteShift a) := by
    ext y
    obtain ⟨x,rfl⟩ := (Equiv.addRight a).surjective y
    change x + a ∈ _ ↔ x + a ∈ _
    simp only [P', R', Finset.mem_sdiff, mem_siteShift_image]
    simp only [Finset.mem_image, siteShift, add_right_cancel_iff, exists_eq_right, Finset.mem_sdiff]
  have hcard : (P' \ R').card = (P \ R).card := by
    rw [hs, Finset.card_image_of_injective _ (siteShift_injective a)]
  rw [hcard, ← (walkEquiv (D := D) (F := F) (K := K) a s R).sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [hf]
  change (if Periods.plane.blockOf D.g Periods.plane (x.val + d) = o + a then f R x else 0) =
    (if Periods.plane.blockOf D.g Periods.plane x.val = o then f R x else 0)
  have hb : Periods.plane.blockOf D.g Periods.plane (x.val + d) = o + a ↔
      Periods.plane.blockOf D.g Periods.plane x.val = o := by
    rw [blockOf_shift h.grid, add_right_cancel_iff]
  exact if_congr hb rfl rfl

theorem matExp_shift (j : Fin 3) (o : Lattice) (P : Finset Lattice) :
    (X).matExp s' j (o + a) (P.image (siteShift a)) = (X).matExp s j o P := by
  unfold StepOn.matExp
  apply walkSum_shift (F := F) (K := K) h a s
  intro R x
  simp only [matAt_shift (F := F) (K := K) h a s]

theorem resExp_shift (o : Lattice) (P : Finset Lattice) :
    (X).resExp s' (o + a) (P.image (siteShift a)) = (X).resExp s o P := by
  unfold StepOn.resExp
  exact walkSum_shift (F := F) (K := K) h a s o P _ _ (resAt_shift (F := F) (K := K) h a s)

end SigmaModel.ExpTranslation
