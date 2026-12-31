module

public import SigmaModel.Statements.Obs.Density
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Fold.TorusLaplacian
import Mathlib.Tactic.Linarith

/-! The finite free recursion is the fold of the plane recursion (L780-L782, L1011). -/

public section

namespace SigmaModel

open scoped Matrix
open ObsFold

private def latticeMap (g : StepGrid) : Lattice →+ Lattice where
  toFun x := g.mat *ᵥ x
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

private theorem kerMul_matrix {X Y Z : Type} [Fintype Y]
    (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) :
    kerMul A B = A * B := by
  funext x z
  exact tsum_fintype _

private theorem kerOne_matrix {X : Type} [DecidableEq X] :
    (kerOne : Matrix X X ℝ) = (1 : Matrix X X ℝ) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.one_apply]
  unfold kerOne
  split_ifs <;> rfl

private theorem freeStep_fold (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    {A : ℕ → ℝ} {F : FormClass} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : IsForm F κ)
    (hc : (ordinaryGrid φ L).IsCovariance κ C) :
    freeStep φ L w
      (foldKernel (Periods.square (L * w) (L * w)).lift (Periods.square (L * w) (L * w)).proj
        (convKer κ)) =
      foldKernel (Periods.square w w).lift (Periods.square w w).proj
        (convKer ((ordinaryGrid φ L).nextForm C)) := by
  let g := ordinaryGrid φ L
  let T := Periods.square (L * w) (L * w)
  let U := Periods.square w w
  let H := g.precision κ
  let Q := g.avg
  let K := convKer κ
  let K' := convKer (g.nextForm C)
  let P := g.pred C
  let u : U.proj.ker →+ Lattice := U.proj.ker.subtype
  let t := (latticeMap g).comp u
  let KF : Matrix (Site (L * w) (L * w)) (Site (L * w) (L * w)) ℝ := foldKernel T.lift T.proj K
  let CF : Matrix (Site (L * w) (L * w)) (Site (L * w) (L * w)) ℝ := foldKernel T.lift T.proj C
  let M := obsMatrix φ L w
  have hU (x : Lattice) : U.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hT (x : Lattice) : T.proj x = 0 ↔ x ∈ Set.range t := by
    refine (square_coarse φ L w x).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have hQ : AbsBound Q := avg_abs hg
  have hC : AbsBound C := cov_abs hc
  have hH : AbsBound H := precision_abs hg hκ
  have hK : AbsBound K := conv_abs hκ
  have hQinv (γ : U.proj.ker) (Y x : Lattice) : Q (u γ + Y) (t γ + x) = Q Y x := by
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = _
    rw [add_comm γ.val, add_comm (g.mat *ᵥ γ.val), avg_translate]
  have hCInv (γ : U.proj.ker) (x y : Lattice) : C (t γ + x) (t γ + y) = C x y := by
    change C (g.mat *ᵥ γ.val + x) (g.mat *ᵥ γ.val + y) = _
    rw [add_comm (g.mat *ᵥ γ.val) x, add_comm (g.mat *ᵥ γ.val) y, cov_translate hg hκ hc]
  have hQF : foldKernel U.lift T.proj Q = M := square_fold_avg φ L w
  have hQtF : foldKernel T.lift U.proj (kerT Q) = Mᵀ := by
    rw [fold_avg_transpose hg.lawful T U (square_coarse φ L w), hQF]
    rfl
  have hHF : foldKernel T.lift T.proj H = KF + Mᵀ * M := by
    change foldKernel T.lift T.proj (g.precision κ) = _
    rw [precision_eq hg.lawful, fold_add T T hK (hQ.transpose.mul hQ).2,
      fold_mul T U T u t hU hT hQ.transpose hQ hQinv, hQtF, hQF, kerMul_matrix]
    rfl
  have hCF : CF = (KF + Mᵀ * M)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    have h := fold_mul T T T t t hT hT hH hC hCInv
    change foldKernel T.lift T.proj (kerMul (g.precision κ) C) = _ at h
    rw [hc.right, fold_one, hHF] at h
    exact (kerMul_matrix (KF + Mᵀ * M) CF).symm.trans (h.symm.trans kerOne_matrix)
  have hP : P = kerMul C (kerT Q) := pred_eq hg.lawful
  have hPAbs : AbsBound P := by rw [hP]; exact (hC.mul hQ.transpose).2
  have hPInv (γ : U.proj.ker) (x Y : Lattice) : P (t γ + x) (u γ + Y) = P x Y := by
    rw [hP]
    let e : Lattice ≃ Lattice := Equiv.addLeft (t γ)
    change (∑' z, C (t γ + x) z * Q (u γ + Y) z) = ∑' z, C x z * Q Y z
    rw [← e.tsum_eq (fun z => C (t γ + x) z * Q (u γ + Y) z)]
    exact tsum_congr fun z => by
      change C (t γ + x) (t γ + z) * Q (u γ + Y) (t γ + z) = _
      rw [hCInv, hQinv]
  have hPF : foldKernel T.lift U.proj P = CF * Mᵀ := by
    rw [hP, fold_mul T T U t u hT hU hC hQ.transpose (fun γ x Y => hQinv γ Y x),
      hQtF]
    exact kerMul_matrix CF Mᵀ
  have hnext : K' = fun Y Z => kerOne Y Z - kerMul Q P Y Z := by
    funext Y Z
    have h := next_eq hg hκ hc Y Z
    change kerMul Q P Y Z = kerOne Y Z - K' Y Z at h
    linarith
  change 1 - M * (KF + Mᵀ * M)⁻¹ * Mᵀ = foldKernel U.lift U.proj K'
  rw [hnext, fold_sub U U absBound_one (hQ.mul hPAbs).2, fold_one, kerOne_matrix,
    fold_mul U T U t u hT hU hQ hPAbs hPInv, hQF, hPF, kerMul_matrix, hCF, Matrix.mul_assoc]
  apply Matrix.ext
  intro x y
  exact Matrix.sub_apply _ _ _ _

private theorem freeIter_fold (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    {A : ℕ → ℝ} {F : FormClass} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : ∀ j, IsForm F (κ j))
    (hc : IsFreeTower (fun _ => ordinaryGrid φ L) κ C)
    (w : ℕ) [NeZero w] (i j : ℕ) :
    let m := obsSide L w i
    freeIter φ L w i (foldKernel (Periods.square m m).lift (Periods.square m m).proj
      (convKer (κ j))) =
      foldKernel (Periods.square w w).lift (Periods.square w w).proj (convKer (κ (j + i))) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    let m := obsSide L w i
    change freeIter φ L w i
      (freeStep φ L m (foldKernel (Periods.square (L * m) (L * m)).lift
        (Periods.square (L * m) (L * m)).proj (convKer (κ j)))) = _
    rw [freeStep_fold φ L m hg (hκ j) (hc.cov j), ← hc.next j, ih (j + 1)]
    rw [show j + 1 + i = j + (i + 1) by omega]

theorem FreeKernelFold.proof : FreeKernelFold.Stmt := by
  intro φ A F L _ κ C hg hκ hzero hc i w _ x y
  have h := freeIter_fold φ L hg hκ hc w i 0
  rw [hzero, Nat.zero_add] at h
  have hl := congrArg (freeIter φ L w i) (fold_laplace (obsSide L w i))
  exact congrFun (congrFun (hl.symm.trans h) x) y

end SigmaModel
