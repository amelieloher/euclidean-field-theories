module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Fold.Periodisation
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-!
# The exact scalar fold in `DriftMapFolding`

L2238 and L2435. The observation matrix in the finite chart is the
periodised ordinary-grid average.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

open ObsFold

theorem fold_average {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] {g : StepGrid} (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) :
    foldKernel Q.lift P.proj g.avg = driftAverageMatrix g P Q := by
  classical
  funext Y x
  let V : Set Lattice := {v | P.proj v = x}
  change (∑' v : V, g.avg (Q.lift Y) v) = _
  rw [tsum_subtype]
  let e : Lattice ≃ Lattice := Equiv.addLeft (g.mat *ᵥ Q.lift Y)
  rw [← e.tsum_eq (V.indicator (g.avg (Q.lift Y)))]
  have he (k : Lattice) : V.indicator (g.avg (Q.lift Y)) (e k) =
      if P.siteOf g Q Y k = x then g.weight k else 0 := by
    have ha : g.avg (Q.lift Y) (e k) = g.weight k := by simp [e, StepGrid.avg]
    simp only [Set.indicator, Set.mem_ofPred_eq, V, ha]
    rfl
  simp only [he, driftAverageMatrix]
  apply tsum_eq_sum
  intro k hk
  have hz : g.index k ≠ 0 := fun h => hk ((mem_block hg k).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hz]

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

/-- The normal-equation folds use the calculation from this repository's
`SigmaModel/Proofs/Obs/Fold/FreeKernelFold.lean` for general compatible periods. -/
theorem fold_linear_step {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {A : ℕ → ℝ} {F : FormClass} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hc : g.IsCovariance κ C) (P : Periods X) (U : Periods Y) (hPU : P.IsCoarse g U) :
    let Q := driftAverageMatrix g P U
    let KF : Matrix X X ℝ := foldKernel P.lift P.proj (convKer κ)
    let CF : Matrix X X ℝ := foldKernel P.lift P.proj C
    CF = (KF + Qᵀ * Q)⁻¹ ∧
    (foldKernel P.lift U.proj (g.pred C) : Matrix X Y ℝ) = CF * Qᵀ ∧
    (1 - Q * CF * Qᵀ : Matrix Y Y ℝ) =
      foldKernel U.lift U.proj (convKer (g.nextForm C)) := by
  classical
  dsimp only
  let H := g.precision κ
  let K := convKer κ
  let K' := convKer (g.nextForm C)
  let Q := g.avg
  let B := g.pred C
  let W : Lattice →+ Lattice := ⟨⟨fun x => g.mat *ᵥ x, Matrix.mulVec_zero _⟩,
    Matrix.mulVec_add _⟩
  let u : U.proj.ker →+ Lattice := U.proj.ker.subtype
  let p := W.comp u
  let KF : Matrix X X ℝ := foldKernel P.lift P.proj K
  let CF : Matrix X X ℝ := foldKernel P.lift P.proj C
  let QF := driftAverageMatrix g P U
  change CF = (KF + QFᵀ * QF)⁻¹ ∧
    (foldKernel P.lift U.proj B : Matrix X Y ℝ) = CF * QFᵀ ∧
    (1 - QF * CF * QFᵀ : Matrix Y Y ℝ) = foldKernel U.lift U.proj K'
  have hU (x : Lattice) : U.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hP (x : Lattice) : P.proj x = 0 ↔ x ∈ Set.range p := by
    refine (hPU x).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have hQ : AbsBound Q := avg_abs hg
  have hC : AbsBound C := cov_abs hc
  have hH : AbsBound H := precision_abs hg hκ
  have hK : AbsBound K := conv_abs hκ
  have hQinv (γ : U.proj.ker) (Y x : Lattice) : Q (u γ + Y) (p γ + x) = Q Y x := by
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = _
    rw [add_comm γ.val, add_comm (g.mat *ᵥ γ.val), avg_translate]
  have hCInv (γ : U.proj.ker) (x y : Lattice) : C (p γ + x) (p γ + y) = C x y := by
    change C (g.mat *ᵥ γ.val + x) (g.mat *ᵥ γ.val + y) = _
    rw [add_comm (g.mat *ᵥ γ.val) x, add_comm (g.mat *ᵥ γ.val) y, cov_translate hg hκ hc]
  have hQF : foldKernel U.lift P.proj Q = QF := fold_average hg.lawful P U
  have hQtF : foldKernel P.lift U.proj (kerT Q) = QFᵀ := by
    rw [fold_avg_transpose hg.lawful P U hPU, hQF]
    rfl
  have hHF : foldKernel P.lift P.proj H = KF + QFᵀ * QF := by
    change foldKernel P.lift P.proj (g.precision κ) = _
    rw [precision_eq hg.lawful, fold_add P P hK (hQ.transpose.mul hQ).2,
      fold_mul P U P u p hU hP hQ.transpose hQ hQinv, hQtF, hQF, kerMul_matrix]
    rfl
  have hCF : CF = (KF + QFᵀ * QF)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    have h := fold_mul P P P p p hP hP hH hC hCInv
    change foldKernel P.lift P.proj (kerMul (g.precision κ) C) = _ at h
    rw [hc.right, fold_one, hHF] at h
    exact (kerMul_matrix (KF + QFᵀ * QF) CF).symm.trans (h.symm.trans kerOne_matrix)
  have hB : B = kerMul C (kerT Q) := pred_eq hg.lawful
  have hBF : foldKernel P.lift U.proj B = CF * QFᵀ := by
    rw [hB, fold_mul P P U p u hP hU hC hQ.transpose (fun γ x Y => hQinv γ Y x), hQtF]
    exact kerMul_matrix CF QFᵀ
  refine ⟨hCF, hBF, ?_⟩
  have hBInv (γ : U.proj.ker) (x Y : Lattice) : B (p γ + x) (u γ + Y) = B x Y := by
    rw [hB]
    let e : Lattice ≃ Lattice := Equiv.addLeft (p γ)
    change (∑' z, C (p γ + x) z * Q (u γ + Y) z) = ∑' z, C x z * Q Y z
    rw [← e.tsum_eq (fun z => C (p γ + x) z * Q (u γ + Y) z)]
    exact tsum_congr fun z => by
      change C (p γ + x) (p γ + z) * Q (u γ + Y) (p γ + z) = _
      rw [hCInv, hQinv]
  have hNext : K' = fun Y Z => kerOne Y Z - kerMul Q B Y Z := by
    funext Y Z
    have h := next_eq hg hκ hc Y Z
    change kerMul Q B Y Z = kerOne Y Z - K' Y Z at h
    linarith
  have hBAbs : AbsBound B := hB ▸ (hC.mul hQ.transpose).2
  rw [hNext, fold_sub U U absBound_one (hQ.mul hBAbs).2, fold_one, kerOne_matrix,
    fold_mul U P U p u hP hU hQ hBAbs hBInv, hQF, hBF, kerMul_matrix, Matrix.mul_assoc]
  apply Matrix.ext
  intro x y
  exact Matrix.sub_apply _ _ _ _

private theorem bilinear_diagonal_hessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun x => B x x) 0 u = B (u 0) (u 1) + B (u 1) (u 0) := by
  have h₁ : fderiv ℝ (fun x => B x x) = B + B.flip := by
    funext x
    change fderiv ℝ (fun y => B y (id y)) x = _
    rw [fderiv_clm_apply B.differentiableAt differentiableAt_id, B.fderiv, fderiv_id]
    ext y
    rfl
  rw [iteratedFDeriv_two_apply, h₁]
  change fderiv ℝ (B + B.flip : E →L[ℝ] E →L[ℝ] ℝ) 0 (u 0) (u 1) = _
  rw [(B + B.flip).fderiv]
  rfl

theorem quadratic_entry {Y : Type} [Fintype Y] [DecidableEq Y] {d : ℕ}
    (S : Matrix Y Y ℝ) (hS : ∀ x y, S x y = S y x)
    (I : Fin 2 → Y) (w : Fin 2 → Amb d) :
    driftDerivative (fun v : Y → Amb d =>
      (∑ x, ∑ y, S x y * inner ℝ (v x) (v y)) / 2) I w =
      S (I 0) (I 1) * inner ℝ (w 0) (w 1) := by
  let E := Y → Amb d
  let B : E →L[ℝ] E →L[ℝ] ℝ := ∑ x, ∑ y, (S x y / 2) •
    ((innerSL ℝ).bilinearComp (ContinuousLinearMap.proj x) (ContinuousLinearMap.proj y))
  have hB (u v : E) : B u v = ∑ x, ∑ y, (S x y / 2) * inner ℝ (u x) (v y) := by
    simp [B, ContinuousLinearMap.bilinearComp]
    rfl
  have hDiag (v : E) : B v v = (∑ x, ∑ y, S x y * inner ℝ (v x) (v y)) / 2 := by
    rw [hB]
    calc
      (∑ x, ∑ y, (S x y / 2) * inner ℝ (v x) (v y)) =
          ∑ x, ∑ y, (S x y * inner ℝ (v x) (v y)) / 2 := by
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => div_mul_eq_mul_div ..
      _ = _ := by simp only [Finset.sum_div]
  have hSingle (x y : Y) (u v : Amb d) :
      B (Pi.single x u) (Pi.single y v) = (S x y / 2) * inner ℝ u v := by
    rw [hB, Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  unfold driftDerivative
  simp_rw [← hDiag]
  rw [bilinear_diagonal_hessian, hSingle, hSingle, hS (I 1) (I 0),
    real_inner_comm (w 1) (w 0)]
  ring

theorem zero_time_scalar_entry {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (hS : let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
      ∀ x y, (1 - Q * C * Qᵀ : Matrix Y Y ℝ) x y = (1 - Q * C * Qᵀ : Matrix Y Y ℝ) y x)
    (I : Fin 2 → Y) (w : Fin 2 → Amb d) :
    driftFiniteMap Q T 0 2 I w =
      let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
      (1 - Q * C * Qᵀ : Matrix Y Y ℝ) (I 0) (I 1) * inner ℝ (w 0) (w 1) := by
  have hpow : (0 : ℝ) ^ (3 - 2 / 2 : ℕ) = 0 := by norm_num
  unfold driftFiniteMap
  simp only [ite_true, hpow, zero_mul, add_zero]
  exact quadratic_entry _ hS I w

end SigmaModel.DriftMapFold
