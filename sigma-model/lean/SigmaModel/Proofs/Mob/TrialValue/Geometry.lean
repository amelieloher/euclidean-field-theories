module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Mob.Nested.CellSums

/-! Translation and nested profile sums for MobTrialValue at L5521–L5530. -/

public section

namespace SigmaModel.MobTrialValueTools

/-- The corner of a child cell with side s in a lifted square. -/
@[expose] def corner {R d : ℕ} (a : Site R R) (s : ℕ) (x : MobOffset d) : Site R R :=
  a + (((s * x.1.val : ℕ) : ZMod R), ((s * x.2.val : ℕ) : ZMod R))

private def splitOffset (s d : ℕ) : MobOffset d × MobOffset s ≃ MobOffset (s * d) :=
  (Equiv.prodProdProdComm (Fin d) (Fin d) (Fin s) (Fin s)).trans
    (Equiv.prodCongr
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm d s)))
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm d s))))

private theorem splitOffset_val {s d : ℕ} (x : MobOffset d) (y : MobOffset s) :
    (splitOffset s d (x,y)).1.val = s * x.1.val + y.1.val ∧
    (splitOffset s d (x,y)).2.val = s * x.2.val + y.2.val := by
  simp [splitOffset, finProdFinEquiv, Nat.add_comm]

/-- A nested corner sum equals the corresponding one-level corner sum. -/
theorem corner_sum {R s d e : ℕ} {E : Type*} [AddCommMonoid E]
    (a : Site R R) (f : Site R R → E) :
    (∑ x : MobOffset e, ∑ y : MobOffset d, f (corner (corner a (s*d) x) s y)) =
      ∑ z : MobOffset (d*e), f (corner a s z) := by
  rw [← Fintype.sum_prod_type (fun z : MobOffset e × MobOffset d =>
    f (corner (corner a (s*d) z.1) s z.2))]
  apply Fintype.sum_equiv (splitOffset d e)
  intro ⟨x,y⟩
  congr 1
  obtain ⟨h₁,h₂⟩ := splitOffset_val x y
  ext <;> simp [corner, h₁, h₂] <;> ring

/-- Every site in a child square belongs to the parent square. -/
theorem child_subset {R s d : ℕ} (a : Site R R) (x : MobOffset d) :
    square (corner a s x) s ⊆ square a (s*d) := by
  intro z hz
  rw [MobNested.square_image] at hz ⊢
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
  refine Finset.mem_image.mpr ⟨splitOffset s d (x,y), Finset.mem_univ _, ?_⟩
  obtain ⟨h₁,h₂⟩ := splitOffset_val x y
  ext <;> simp [mobSite, corner, h₁, h₂, add_assoc]

private theorem offset_mem {R s : ℕ} (a : Site R R) {u v : ℕ}
    (hu : u < s) (hv : v < s) :
    a + ((u : ZMod R), (v : ZMod R)) ∈ square a s := by
  rw [MobNested.square_image]
  exact Finset.mem_image.mpr ⟨(⟨u,hu⟩,⟨v,hv⟩), Finset.mem_univ _, rfl⟩

/-- Profile differences inside a square are controlled by stepping along its two coordinates. -/
theorem profile_corner_diff {R s : ℕ} (a : Site R R) (Q : Finset (Site R R))
    (hsub : square a s ⊆ Q) (c : Site R R → ℂ) {r C ell : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hc : MobProfileBound Q r C ell c)
    (x : MobOffset s) :
    ‖c (mobSite a x) - c a‖ ≤ (x.1.val + x.2.val : ℝ) * (C / (ell*r)) := by
  have hC : 0 ≤ C := (mul_nonneg hell.le (norm_nonneg _)).trans
    (hc.1 (mobSite a x) (hsub (offset_mem a x.1.isLt x.2.isLt)))
  have hd (x : Site R R) (hx : x ∈ Q) (i : Fin 2)
      (hy : x + step R R i ∈ Q) :
      ‖c (x + step R R i) - c x‖ ≤ C / (ell*r) := by
    exact (le_div_iff₀ (mul_pos hell hr)).mpr (by simpa [mul_comm] using hc.2 x hx i hy)
  let z (u v : ℕ) := a + ((u : ZMod R), (v : ZMod R))
  have he₀ (u v : ℕ) : z (u+1) v = z u v + step R R 0 := by
    ext <;> simp [z, step, add_assoc]
  have he₁ (u v : ℕ) : z u (v+1) = z u v + step R R 1 := by
    ext <;> simp [z, step, add_assoc]
  have hrow (u : ℕ) (hu : u < s) : ‖c (z u 0) - c a‖ ≤ u * (C / (ell*r)) := by
    induction u with
    | zero => simp [z, ← Prod.zero_eq_mk]
    | succ u ih =>
      have h₁ := hd (z u 0) (hsub (offset_mem a (by omega) (by omega))) 0
        (he₀ u 0 ▸ hsub (offset_mem a hu (by omega)))
      rw [← he₀] at h₁
      calc
        _ ≤ ‖c (z (u+1) 0) - c (z u 0)‖ + ‖c (z u 0) - c a‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by push_cast; linarith [ih (by omega)]
  have hcol (v : ℕ) (hv : v < s) :
      ‖c (z x.1.val v) - c a‖ ≤ (x.1.val + (v : ℝ)) * (C / (ell*r)) := by
    induction v with
    | zero => simpa using hrow x.1.val x.1.isLt
    | succ v ih =>
      have h₁ := hd (z x.1.val v) (hsub (offset_mem a x.1.isLt (by omega))) 1
        (he₁ x.1.val v ▸ hsub (offset_mem a x.1.isLt hv))
      rw [← he₁] at h₁
      calc
        _ ≤ ‖c (z x.1.val (v+1)) - c (z x.1.val v)‖ +
            ‖c (z x.1.val v) - c a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by push_cast; linarith [ih (by omega)]
  exact hcol x.2.val x.2.isLt

/-- A parent cell's profile oscillation, including singleton intermediate cells. -/
theorem profile_oscillation {R s : ℕ} (a : Site R R) (Q : Finset (Site R R))
    (hsub : square a s ⊆ Q) (c : Site R R → ℂ) {r C ell B : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hB : 0 < B) (hC : 0 ≤ C)
    (hc : MobProfileBound Q r C ell c) (hs : s = 1 ∨ (s : ℝ) ≤ r / B ^ 2) :
    ∀ x ∈ square a s, ‖c x - c a‖ ≤ 2 * C / (ell * B ^ 2) := by
  intro x hx
  rw [MobNested.square_image] at hx
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  rcases hs with rfl | hs
  · have hz : mobSite a u = a := by simp [mobSite, ← Prod.zero_eq_mk]
    rw [hz, sub_self, norm_zero]
    positivity
  · refine (profile_corner_diff a Q hsub c hr hell hc u).trans ?_
    have hu : (u.1.val : ℝ) ≤ s := by exact_mod_cast u.1.isLt.le
    have hv : (u.2.val : ℝ) ≤ s := by exact_mod_cast u.2.isLt.le
    calc
      _ ≤ (2 * (r / B ^ 2)) * (C / (ell*r)) := by
        gcongr
        linarith
      _ = _ := by field_simp

end SigmaModel.MobTrialValueTools
