module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateKernels
public import SigmaModel.Proofs.Exp.Translation.MatrixReindex

/-! Walk sums for WeightSquareSymmetry (L1460–L1461, L1604–L1634, L1752).
The matrix reindexing is adapted from the sigma-model repository's Exp/Translation/Walks.lean.
-/

@[expose] public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep pullMatrix pullMatrix_apply pullMatrix_inv traceTerm_reindex
  chordMat_reindex tangentTerm_reindex walkDiag_reindex windowDefect_reindex)

noncomputable local instance (P : Finset Lattice) : DecidableEq P :=
  @Subtype.instDecidableEq Lattice (fun x => x ∈ P) (Classical.decEq Lattice)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}

local notation "X" => PlaneStep D F K
variable (J : SquareData D h) (s : StepState n Lattice Lattice)
include J
local notation "s'" => pushState D.g h s
local notation "v₀" => fineSite D.g h

theorem freeIn_sym (R : Finset Lattice) :
    (X).freeIn s' (regionMap h R) = ((X).freeIn s R).map (v₀).toEmbedding := by
  classical
  unfold StepOn.freeIn StepOn.sites
  rw [show (s').B = regionMap h s.B from rfl, show (s').m = marksMap X h s.m from rfl,
    free_sym X h J.lawful J.compatible rfl rfl]
  rw [regionMap,sitesOf_sym J.lawful h J.compatible]
  ext x
  obtain ⟨y,rfl⟩ := (v₀).surjective x
  simp only [Finset.mem_inter,Finset.mem_map,Equiv.toEmbedding_apply]
  simp [(v₀).injective.eq_iff]

noncomputable def walkEquiv (R : Finset Lattice) :
    (X).freeIn s R ≃ (X).freeIn s' (regionMap h R) :=
  PlaneSymmetry.finsetEquiv v₀ _ _ (freeIn_sym (F := F) (K := K) J s R)

@[simp] theorem walkEquiv_val (R : Finset Lattice) (x : (X).freeIn s R) :
    (walkEquiv J s R x).val = D.g.symSite h x.val := rfl

theorem walkA_sym (R : Finset Lattice) :
    pullMatrix (walkEquiv J s R) ((X).walkA s' (regionMap h R)) =
      (X).walkA s R := by
  ext i j
  exact prec_sym (F := F) (K := K) J i.val j.val

theorem walkC_sym (R : Finset Lattice) :
    pullMatrix (walkEquiv J s R) ((X).walkC s' (regionMap h R)) =
      (X).walkC s R := by
  ext i j
  exact covK_sym (F := F) (K := K) J s.B s.m i.val j.val 0

theorem walkT_sym (R : Finset Lattice) :
    (X).walkT s' (regionMap h R) ∘ walkEquiv J s R = (X).walkT s R := by
  funext x
  exact parent_sym (F := F) (K := K) J s x.val

theorem windowDefect_sym (v : ℝ) (x y : Lattice) :
    @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
      ((X).free (s').B (s').m) D.range v (D.g.symSite h x) (D.g.symSite h y) =
      @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free s.B s.m) D.range v x y := by
  rw [show (s').B = regionMap h s.B from rfl, show (s').m = marksMap X h s.m from rfl,
    free_sym X h J.lawful J.compatible rfl rfl]
  exact @windowDefect_reindex Lattice (Classical.decEq Lattice) _ _ _ _ _ v₀
    (prec_sym (F := F) (K := K) J)
    (dist_sym D.g h) x y

theorem walkH_sym (R : Finset Lattice) :
    pullMatrix (walkEquiv J s R) ((X).walkH s' (regionMap h R)) =
      (X).walkH s R := by
  classical
  let e := walkEquiv (D := D) (F := F) (K := K) J s R
  let U' : Matrix ((X).freeIn s' (regionMap h R))
      ((X).freeIn s' (regionMap h R)) ℝ := Matrix.of fun x y =>
    @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
      ((X).free (s').B (s').m) D.range 0 x y
  let U : Matrix ((X).freeIn s R) ((X).freeIn s R) ℝ := Matrix.of fun x y =>
    @windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
      ((X).free s.B s.m) D.range 0 x y
  have hU : pullMatrix e U' = U := by
    ext x y
    exact windowDefect_sym (F := F) (K := K) J s 0 x.val y.val
  have hi : pullMatrix e (1 + U')⁻¹ = (1 + U)⁻¹ := by
    rw [pullMatrix_inv, map_add, map_one, hU]
  change pullMatrix e ((1 + U')⁻¹ * (X).walkA s' (regionMap h R)) =
    (1 + U)⁻¹ * (X).walkA s R
  rw [map_mul, hi, walkA_sym (F := F) (K := K) J s]

theorem traceWalk_sym (R : Finset Lattice) (x : (X).freeIn s R)
    (M : Matrix ((X).freeIn s R) ((X).freeIn s R) ℝ)
    (M' : Matrix ((X).freeIn s' (regionMap h R))
      ((X).freeIn s' (regionMap h R)) ℝ)
    (hM : pullMatrix (walkEquiv J s R) M' = M) (j : ℕ) :
    traceTerm ((X).walkC s' (regionMap h R))
      (chordMat M' ((X).walkT s' (regionMap h R))) j (walkEquiv J s R x) =
      traceTerm ((X).walkC s R) (chordMat M ((X).walkT s R)) j x := by
  have he := traceTerm_reindex (walkEquiv J s R) ((X).walkC s' (regionMap h R))
    (chordMat M' ((X).walkT s' (regionMap h R))) j x
  rw [← chordMat_reindex, hM, walkT_sym (F := F) (K := K) J s,
    walkC_sym (F := F) (K := K) J s] at he
  exact he.symm

theorem tangentWalk_sym (R : Finset Lattice) (x : (X).freeIn s R)
    (M : Matrix ((X).freeIn s R) ((X).freeIn s R) ℝ)
    (M' : Matrix ((X).freeIn s' (regionMap h R))
      ((X).freeIn s' (regionMap h R)) ℝ)
    (hM : pullMatrix (walkEquiv J s R) M' = M)
    (z : (X).freeIn s' (regionMap h R) → Amb n) (j : ℕ) :
    tangentTerm D.b M' ((X).walkC s' (regionMap h R))
      (chordMat M' ((X).walkT s' (regionMap h R)))
      ((X).walkT s' (regionMap h R)) z j (walkEquiv J s R x) =
    tangentTerm D.b M ((X).walkC s R) (chordMat M ((X).walkT s R)) ((X).walkT s R)
      (z ∘ walkEquiv J s R) j x := by
  have he := tangentTerm_reindex (walkEquiv J s R) D.b M'
    ((X).walkC s' (regionMap h R)) (chordMat M' ((X).walkT s' (regionMap h R)))
    ((X).walkT s' (regionMap h R)) z j x
  rw [← chordMat_reindex, hM, walkT_sym (F := F) (K := K) J s,
    walkC_sym (F := F) (K := K) J s] at he
  exact he.symm

theorem coordWalk_sym (R : Finset Lattice) :
    (fun y : (X).freeIn s' (regionMap h R) => (X).coord (s').V (s').q y) ∘
      walkEquiv J s R = (fun y : (X).freeIn s R => (X).coord s.V s.q y) :=
  funext fun y => coord_sym (F := F) (K := K) J s y.val

theorem defectWalk_sym (R : Finset Lattice) (x : Lattice) (j : ℕ) :
    @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s' (regionMap h R)) kerOne
      (@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free (s').B (s').m) D.range 0) j (D.g.symSite h x) =
      @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s R) kerOne
        (@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
          ((X).free s.B s.m) D.range 0) j x := by
  rw [freeIn_sym J s]
  exact @walkDiag_reindex Lattice (Classical.decEq Lattice) _ _ _ _ _ _ v₀
    (fun x y => by simp [kerOne, (v₀).injective.eq_iff])
    (windowDefect_sym (F := F) (K := K) J s 0) x

theorem resolventWalk_sym (R : Finset Lattice) (x : Lattice) (j : ℕ) (v : ℝ) :
    @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s' (regionMap h R))
      (@windowCov Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free (s').B (s').m) D.range v)
      (fun x y => -@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
        ((X).free (s').B (s').m)
        D.range v x y) j (D.g.symSite h x) =
      @walkDiag Lattice (Classical.decEq Lattice) ((X).freeIn s R)
        (@windowCov Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
          ((X).free s.B s.m) D.range v)
        (fun x y => -@windowDefect Lattice (Classical.decEq Lattice) (X).prec Periods.plane.dist
          ((X).free s.B s.m)
          D.range v x y) j x := by
  rw [freeIn_sym J s]
  exact @walkDiag_reindex Lattice (Classical.decEq Lattice) _ _ _ _ _ _ v₀
    (fun x y => covK_sym (F := F) (K := K) J s.B s.m x y v)
    (fun x y => congrArg Neg.neg (windowDefect_sym (F := F) (K := K) J s v x y)) x

theorem resTangent_sym (R : Finset Lattice) (x : (X).freeIn s R)
    (z : (X).freeIn s' (regionMap h R) → Amb n) :
    (let A := (X).walkA s' (regionMap h R)
     let H := (X).walkH s' (regionMap h R)
     D.b / 2 * ∑ y, (H - A) (walkEquiv J s R x) y *
       inner ℝ (z (walkEquiv J s R x)) (z y)) =
    (let A := (X).walkA s R
     let H := (X).walkH s R
     D.b / 2 * ∑ y, (H - A) x y * inner ℝ ((z ∘ walkEquiv J s R) x) ((z ∘ walkEquiv J s R) y)) := by
  dsimp only
  congr 1
  rw [← (walkEquiv (D := D) (F := F) (K := K) J s R).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  have hA := congrArg (fun M => M x y) (walkA_sym (F := F) (K := K) J s R)
  have hH := congrArg (fun M => M x y) (walkH_sym (F := F) (K := K) J s R)
  simp only [pullMatrix_apply] at hA hH
  simp only [Matrix.sub_apply, hA, hH, Function.comp_apply]

omit J in
theorem regionMap_image (P : Finset Lattice) :
    regionMap h P = P.image (symMap h) := by
  rw [regionMap,Finset.map_eq_image]
  rfl

theorem walkSum_sym (o : Lattice) (P : Finset Lattice)
    (f : (R : Finset Lattice) → (X).freeIn s R → ℝ)
    (f' : (R : Finset Lattice) → (X).freeIn s' R → ℝ)
    (hf : ∀ R x, f' (regionMap h R) (walkEquiv J s R x) = f R x) :
    (X).walkSum s' f' (symMap h o) (regionMap h P) = (X).walkSum s f o P := by
  classical
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  unfold StepOn.walkSum
  rw [regionMap_image, Finset.powerset_image, Finset.sum_image
    (fun _ _ _ _ he => Finset.image_injective hi he)]
  apply Finset.sum_congr rfl
  intro R _
  rw [← regionMap_image,← regionMap_image]
  let _ : DecidableEq Lattice := Classical.decEq Lattice
  have hs : regionMap h P \ regionMap h R = regionMap h (P \ R) := by
    simp [regionMap,Finset.map_sdiff]
  rw [hs,show (regionMap h (P \ R)).card = (P \ R).card from Finset.card_map _,
    ← (walkEquiv (F := F) (K := K) J s R).sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [hf]
  change (if D.g.index (D.g.symSite h x.val) = symMap h o then f R x else 0) =
    (if D.g.index x.val = o then f R x else 0)
  have hb : D.g.index (D.g.symSite h x.val) = symMap h o ↔ D.g.index x.val = o := by
    rw [index_sym J.lawful h J.compatible,hi.eq_iff]
  exact if_congr hb rfl rfl

end SigmaModel.ExpSquareSymmetry
