module

public import YMFlow.M3.Proofs.Annulus.LeadId
public import YMFlow.M3.Proofs.Annulus.Moments
public import YMFlow.Lib.SUChart.SUChart04

/-!
# l.annulus, helper: permutations of the slots (B:988-992)

Sums over `Fin 3 → κ`, the sign of `𝔠` under a permutation of its slots, the invariance of `cPair` under a
simultaneous permutation of the slots, the sum over the shapes with the constraint `i_{σ0} = i_{σ2}` of the first
moment, and the slot values `slotV` as the factors `vgraphFactor` of (e.vgraph).
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

lemma sum_fin3 {κ : Type} [Fintype κ] (f : (Fin 3 → κ) → ℝ) :
    ∑ q, f q = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  congr 1

lemma sum_precomp {κ : Type} [Fintype κ] (σ : Equiv.Perm (Fin 3)) (f : (Fin 3 → κ) → ℝ) :
    ∑ q, f q = ∑ q : Fin 3 → κ, f (fun c => q (σ c)) := by
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl κ)).sum_comp f]
  rfl

/-! ## The colour tensor under permutations -/

open YMFlow.Lib.SUChart (cComp_swap01 cComp_swap12)

lemma cComp_swap02 (α β γ : LieIdx N) : cComp γ β α = -cComp α β γ := by
  rw [cComp_swap01 β γ α, cComp_swap12 β α γ, cComp_swap01 α β γ]; ring

lemma cComp_swap (x y : Fin 3) (hxy : x ≠ y) (q : Fin 3 → LieIdx N) :
    cComp (q (Equiv.swap x y 0)) (q (Equiv.swap x y 1)) (q (Equiv.swap x y 2)) = -cComp (q 0) (q 1) (q 2) := by
  fin_cases x <;> fin_cases y <;> simp at hxy <;> simp [Equiv.swap_apply_def] <;>
    first | exact cComp_swap01 _ _ _ | exact cComp_swap12 _ _ _ | exact cComp_swap02 _ _ _

lemma cComp_perm (σ : Equiv.Perm (Fin 3)) (q : Fin 3 → LieIdx N) :
    cComp (q (σ 0)) (q (σ 1)) (q (σ 2)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * cComp (q 0) (q 1) (q 2) := by
  revert q
  refine Equiv.Perm.swap_induction_on (motive := fun σ => ∀ q : Fin 3 → LieIdx N,
    cComp (q (σ 0)) (q (σ 1)) (q (σ 2)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * cComp (q 0) (q 1) (q 2)) σ ?_ ?_
  · intro q; simp
  · intro f x y hxy ih q
    simp only [Equiv.Perm.mul_apply]
    rw [ih (fun c => q (Equiv.swap x y c)), cComp_swap x y hxy, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast; ring

lemma sign_sq (σ : Equiv.Perm (Fin 3)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-! ## `cPair` -/

lemma cPair_eq_sum (M : Fin 3 → LieEnd N) :
    cPair (M 0) (M 1) (M 2) = ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
      cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) * ∏ c, M c (q c) (r c) := by
  rw [Finset.sum_comm]
  simp only [sum_fin3, Fin.prod_univ_three]
  unfold cPair
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma cPair_perm (M : Fin 3 → LieEnd N) (σ : Equiv.Perm (Fin 3)) :
    cPair (M (σ 0)) (M (σ 1)) (M (σ 2)) = cPair (M 0) (M 1) (M 2) := by
  rw [cPair_eq_sum (fun c => M (σ c)), cPair_eq_sum M, sum_precomp σ]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_precomp σ]
  refine sum_congr rfl fun r _ => ?_
  rw [cComp_perm σ q, cComp_perm σ r, ← Equiv.prod_comp σ (fun c => M c (q c) (r c))]
  have h := sign_sq σ
  linear_combination (cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) * ∏ c, M (σ c) (q (σ c)) (r (σ c))) * h

/-! ## The shapes -/

lemma sum_D3 (g : (Fin 3 → Dir) → ℝ) : ∑ δ : D3, g (dirs δ) = ∑ d, g d := by
  rw [sum_fin3]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The sum over the shapes with the constraint of the first moment: `d = ℓ ∘ σ⁻¹`, `ℓ = (j, i, j)`. -/
lemma sum_D3_constr (σ : Equiv.Perm (Fin 3)) (f : (Fin 3 → Dir) → ℝ) :
    ∑ δ : D3, (if dirs δ (σ 0) = dirs δ (σ 2) then f (dirs δ) else 0) =
      ∑ i, ∑ j, f (fun c => (![j, i, j] : Fin 3 → Dir) (σ.symm c)) := by
  rw [sum_D3 (fun d => if d (σ 0) = d (σ 2) then f d else 0), sum_precomp σ.symm, sum_fin3, Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (mem_univ j) h)]
  simp

/-! ## The slot values are the factors of (e.vgraph) -/

lemma uD1_single (X : Lie N) (t : ℝ) (i : Dir) (F : (Dir → ℝ) → LieEnd N) (x : Dir → ℝ) :
    LineFrame.uD1 X t (Pi.single i 1) F x = Dop1 X t F i x := by
  unfold LineFrame.uD1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (fun h => absurd (mem_univ i) h)]
  simp

lemma uD2_single (X : Lie N) (t : ℝ) (i : Dir) (F : (Dir → ℝ) → LieEnd N) :
    LineFrame.uD2 X t (Pi.single i 1) F = fun y => Dop2 X t F i y := by
  funext y
  unfold LineFrame.uD2
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (fun h => absurd (mem_univ i) h)]
  simp

lemma slotV_eq (X : Lie N) (t : ℝ) (G : Fin 3 → MatLine N) (σ₁ σ₂ : Equiv.Perm (Fin 3)) (i j i' j' : Dir)
    (x : Dir → ℝ) (c : Fin 3) :
    slotV X t (fun c => G c t ((![j, i, j] : Fin 3 → Dir) (σ₁.symm c)) ((![j', i', j'] : Fin 3 → Dir) (σ₂.symm c)))
      (σ₁ 0) (σ₂ 0) (Pi.single i 1) (Pi.single i' 1) x (σ₁ c) =
      vgraphFactor X (G (σ₁ c)) c (σ₂⁻¹ * σ₁) i j i' j' t x := by
  have h1 : (σ₁ c = σ₁ 0) ↔ c = 0 := σ₁.injective.eq_iff
  have h2 : (σ₁ c = σ₂ 0) ↔ (σ₂⁻¹ * σ₁) c = 0 := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have h3 : σ₂.symm (σ₁ c) = (σ₂⁻¹ * σ₁) c := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  unfold slotV vgraphFactor
  simp only [h1, h2, Equiv.symm_apply_apply, h3]
  split_ifs <;> simp [uD1_single, uD2_single]

end YMFlow.M3.Proofs.Annulus
