module

public import SigmaModel.Proofs.Pred.Supremum.Algebra
public import SigmaModel.Statements.Pred.Prediction
public import SigmaModel.Proofs.Pred.Supremum.EdgeSums

/-! Discrete integration by parts and the Green representation, P2:L2419–2421. -/

public section
namespace SigmaModel.PredSup
noncomputable section
open SigmaModel.Pred

@[expose] def difference (e : Edge) (x : Lattice) : ℝ :=
  kerOne (e.1 + unitStep e.2) x - kerOne e.1 x

theorem action_one {X : Type} (f : X → ℝ) (x : X) : action kerOne f x = f x := by
  classical
  unfold action
  rw [tsum_eq_single x]
  · simp [kerOne]
  · intro y h
    simp [kerOne, Ne.symm h]

theorem action_delta {X Y : Type} (K : X → Y → ℝ) (x : X) (y : Y) :
    action K (fun z => kerOne z y) x = K x y := by
  classical
  unfold action
  rw [tsum_eq_single y]
  · simp [kerOne]
  · intro z h
    simp [kerOne, h]

theorem difference_action (f : Lattice → ℝ) (e : Edge) :
    action difference f e = grad f e := by
  classical
  have hs (x : Lattice) : Summable (fun y => kerOne x y * f y) :=
    summable_of_ne_finset_zero (s := {x}) (fun y h => by simp_all [kerOne, eq_comm])
  simp only [action, difference, sub_mul, (hs _).tsum_sub (hs _)]
  exact congrArg₂ (· - ·) (action_one f _) (action_one f _)

theorem rowMass_difference : RowMass difference 2 := by
  classical
  intro e
  have h (x : Lattice) : Summable (fun y => |kerOne x y|) ∧
      (∑' y, |kerOne x y|) = 1 := by
    refine ⟨summable_of_ne_finset_zero (s := {x}) (fun y hy => ?_), ?_⟩
    · simp_all [kerOne, eq_comm]
    · rw [tsum_eq_single x]
      · simp [kerOne]
      · intro y hy; simp [kerOne, Ne.symm hy]
  have hs := ((h (e.1+unitStep e.2)).1.add (h e.1).1)
  have hle (x : Lattice) : |difference e x| ≤
      |kerOne (e.1+unitStep e.2) x| + |kerOne e.1 x| := by
    simpa [difference] using abs_sub_le (kerOne (e.1+unitStep e.2) x) 0 (kerOne e.1 x)
  have hs' := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_⟩
  rw [(h _).1.tsum_add (h _).1, (h _).2, (h _).2]
  norm_num

theorem transpose_difference_action (f : Edge → ℝ) (x : Lattice) :
    action (kerT difference) f x = div f x := by
  classical
  let j (i : Fin 2) : Lattice := x - unitStep i
  have hfin : Summable (fun e : Edge => difference e x * f e) := by
    apply summable_of_ne_finset_zero
      (s := (Finset.univ.image (fun i : Fin 2 => (j i,i))) ∪
        (Finset.univ.image (fun i : Fin 2 => (x,i))))
    intro e he
    have h₁ : e.1 + unitStep e.2 ≠ x := by
      intro h
      apply he
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨e.2, Finset.mem_univ _, Prod.ext (by dsimp [j]; rw [← h]; abel) rfl⟩
    have h₂ : e.1 ≠ x := by
      intro h
      apply he
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩)
    simp [difference, kerOne, h₁, h₂]
  unfold action kerT div
  rw [← (Equiv.prodComm (Fin 2) Lattice).tsum_eq (fun e : Edge => difference e x * f e)]
  change (∑' p : Fin 2 × Lattice, difference p.swap x * f p.swap) = _
  rw [hfin.prod_symm.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hs (t : Lattice) : Summable (fun y => kerOne y t * f (y,i)) :=
    summable_of_ne_finset_zero (s := {t}) (fun y hy => by simp_all [kerOne])
  have he (y : Lattice) : kerOne (y+unitStep i) x = kerOne y (j i) := by
    unfold kerOne
    have : y+unitStep i = x ↔ y = j i := by dsimp [j]; exact eq_sub_iff_add_eq.symm
    rw [this]
  simp only [Prod.swap, difference, he, sub_mul, (hs _).tsum_sub (hs _)]
  have hh (t : Lattice) : (∑' y, kerOne y t * f (y,i)) = f (t,i) := by
    rw [tsum_eq_single t]
    · simp [kerOne]
    · intro y hy; simp [kerOne, hy]
  rw [hh, hh]

theorem divergence_kernel {K : Lattice → Lattice → ℝ} {J : Edge → Edge → ℝ}
    (h : DivergenceForm K J) :
    K = kerMul (kerT difference) (kerMul J difference) := by
  classical
  funext x y
  let f (t : Lattice) := kerOne t x
  let u (t : Lattice) := kerOne t y
  have hf : (Function.support f).Finite := (Set.finite_singleton x).subset (by
    intro t ht
    simpa [f, Function.mem_support, kerOne] using ht)
  have hu : (Function.support u).Finite := (Set.finite_singleton y).subset (by
    intro t ht
    simpa [u, Function.mem_support, kerOne] using ht)
  have he := h f u hf hu
  have hd (a : Lattice) (e : Edge) : grad (fun t => kerOne t a) e = difference e a := rfl
  simp only [f, u, hd, kerMul, kerT] at he ⊢
  rw [tsum_eq_single x] at he
  · rw [show kerOne x x = 1 by simp [kerOne], one_mul] at he
    rw [tsum_eq_single y] at he
    · simpa [kerOne] using he
    · intro z hz; simp [kerOne, hz]
  · intro t ht; simp [kerOne, ht]

theorem rowMass_transpose_difference : RowMass (kerT difference) 4 := by
  classical
  intro x
  have hδ (y : Lattice) : Summable (fun z => |kerOne z y|) ∧
      (∑' z, |kerOne z y|) = 1 := by
    refine ⟨summable_of_ne_finset_zero (s := {y}) (fun z hz => by simp_all [kerOne]), ?_⟩
    rw [tsum_eq_single y]
    · simp [kerOne]
    · intro z hz; simp [kerOne, hz]
  have h := edge_sum_le (fun e => |difference e x|) (fun _ => abs_nonneg _) (R := 2)
    (fun j => by
      let y := x - unitStep j
      have he (z : Lattice) : kerOne (z+unitStep j) x = kerOne z y := by
        unfold kerOne
        rw [show z+unitStep j = x ↔ z = y by dsimp [y]; exact eq_sub_iff_add_eq.symm]
      have hle (z : Lattice) : |difference (z,j) x| ≤ |kerOne z y| + |kerOne z x| := by
        simp only [difference, he]
        simpa using abs_sub_le (kerOne z y) 0 (kerOne z x)
      have hs := (hδ y).1.add (hδ x).1
      have hs' := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hle
      refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_⟩
      rw [(hδ y).1.tsum_add (hδ x).1, (hδ y).2, (hδ x).2]
      norm_num)
  simpa only [kerT, show (2:ℝ)*2=4 by norm_num] using h

theorem difference_left {Y : Type} (K : Lattice → Y → ℝ) (e : Edge) (y : Y) :
    kerMul difference K e y = K (e.1 + unitStep e.2) y - K e.1 y :=
  difference_action (fun x => K x y) e

theorem difference_right {X : Type} (K : X → Lattice → ℝ) (x : X) (e : Edge) :
    kerMul K (kerT difference) x e = K x (e.1 + unitStep e.2) - K x e.1 := by
  classical
  have hs (z : Lattice) : Summable (fun y => K x y * kerOne z y) :=
    summable_of_ne_finset_zero (s := {z}) (fun y hy => by simp_all [kerOne, eq_comm])
  simp only [kerMul, kerT, difference, mul_sub, (hs _).tsum_sub (hs _)]
  have h (z : Lattice) : (∑' y, K x y * kerOne z y) = K x z := by
    rw [tsum_eq_single z]
    · simp [kerOne]
    · intro y hy; simp [kerOne, Ne.symm hy]
  rw [h, h]

end
end SigmaModel.PredSup

