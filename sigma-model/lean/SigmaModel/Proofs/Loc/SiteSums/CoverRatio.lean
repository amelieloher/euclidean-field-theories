module

public import SigmaModel.Statements.Loc.Differences

/-! # LocCoverRatio (L2892–L2895)

Telescope the pointwise log density over the sites of the erased region.
-/

public section

namespace SigmaModel

private theorem finiteSiteOscillation {G : Type} {n : ℕ}
    (f : Config G n → ℝ) (B : ℝ)
    (hf : ∀ x q q', Set.EqOn q q' ({x} : Set G)ᶜ → |f q - f q'| ≤ B)
    (a : Finset G) (q q' : Config G n) (h : Set.EqOn q q' (a : Set G)ᶜ) :
    |f q - f q'| ≤ B * a.card := by
  classical
  induction a using Finset.induction_on generalizing q with
  | empty =>
    have he : q = q' := funext fun y => h (by simp)
    simp [he]
  | insert x a hx ih =>
    let p := Function.update q x (q' x)
    have hqp : Set.EqOn q p ({x} : Set G)ᶜ := by
      intro y hy
      exact (Function.update_of_ne (by simpa using hy) _ _).symm
    have hpq' : Set.EqOn p q' (a : Set G)ᶜ := by
      intro y hy
      by_cases hyx : y = x
      · subst y
        simp [p]
      · rw [show p y = q y from Function.update_of_ne hyx _ _]
        exact h (by simpa [hyx] using hy)
    calc
      |f q - f q'| = |(f q - f p) + (f p - f q')| := by ring_nf
      _ ≤ |f q - f p| + |f p - f q'| := abs_add_le _ _
      _ ≤ B + B * a.card := add_le_add (hf x q p hqp) (ih p hpq')
      _ = B * (insert x a).card := by
        rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
        ring

open Classical in
private theorem fillOutside_eq_at {G : Type} {n : ℕ}
    (fill : Finset G → Config G n → Config G n) (q : Config G n) (y : G)
    (remove : List (Finset G)) (p : Config G n) (v : Sph n)
    (h : ∀ a ∈ remove, y ∈ a → fill a q y = v) :
    remove.foldl (fun q' A x => if x ∈ A then fill A q x else q' x) p y =
      if ∃ a ∈ remove, y ∈ a then v else p y := by
  classical
  induction remove generalizing p with
  | nil => simp
  | cons a remove ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    by_cases hy : y ∈ a
    · have hex : ∃ a' ∈ a :: remove, y ∈ a' := ⟨a, by simp, hy⟩
      rw [ite_eq_left hex, ite_eq_left hy, h a (by simp) hy]
      split <;> rfl
    · rw [ite_eq_right hy]
      congr 1
      simp [List.mem_cons, hy]

open Classical in
private theorem fillOutside_erase_eqOn {G : Type} {n : ℕ}
    (A S : Finset (Finset G)) (hA : (A : Set (Finset G)).PairwiseDisjoint id)
    (a : Finset G)
    (fill : Finset G → Config G n → Config G n) (q : Config G n) :
    Set.EqOn (locFillOutside fill (A \ S).toList q)
      (locFillOutside fill (A \ S.erase a).toList q) (a : Set G)ᶜ := by
  classical
  intro y hy
  have subA (R : Finset (Finset G)) (c : Finset G) (hc : c ∈ (A \ R).toList) : c ∈ A :=
    (Finset.mem_sdiff.mp (Finset.mem_toList.mp hc)).1
  by_cases he : ∃ d ∈ A, y ∈ d
  · obtain ⟨d, hd, hyd⟩ := he
    have hfill (l : List (Finset G)) (hl : ∀ c ∈ l, c ∈ A) :
        ∀ c ∈ l, y ∈ c → fill c q y = fill d q y := by
      intro c hc hyc
      by_cases hcd : c = d
      · simp [hcd]
      · exact (Finset.disjoint_left.mp (hA (hl c hc) hd hcd) hyc hyd).elim
    unfold locFillOutside
    rw [fillOutside_eq_at fill q y _ q (fill d q y) (hfill _ (subA _)),
      fillOutside_eq_at fill q y _ q (fill d q y) (hfill _ (subA _))]
    congr 1
    apply propext
    constructor
    · rintro ⟨c, hc, hyc⟩
      exact ⟨c, by simpa using (show c ∈ A ∧ c ∉ S.erase a from
        ⟨(Finset.mem_sdiff.mp (Finset.mem_toList.mp hc)).1,
          fun hm => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hc)).2
            (Finset.mem_erase.mp hm).2⟩), hyc⟩
    · rintro ⟨c, hc, hyc⟩
      have hca : c ≠ a := fun e => hy (e ▸ hyc)
      obtain ⟨hcA, hcS⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hc)
      exact ⟨c, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
        ⟨hcA, fun hm => hcS (Finset.mem_erase.mpr ⟨hca, hm⟩)⟩), hyc⟩
  · have hfill (l : List (Finset G)) (hl : ∀ c ∈ l, c ∈ A) :
        ∀ c ∈ l, y ∈ c → fill c q y = q y := by
      intro c hc hyc
      exact (he ⟨c, hl c hc, hyc⟩).elim
    unfold locFillOutside
    rw [fillOutside_eq_at fill q y _ q (q y) (hfill _ (subA _)),
      fillOutside_eq_at fill q y _ q (q y) (hfill _ (subA _))]
    simp

theorem LocCoverRatio.proof : LocCoverRatio.Stmt := by
  intro G _ _ T n K u b C E hb hE hC U X hosc hcover A hA fill q S _ a _
  classical
  obtain ⟨c, hc⟩ := hcover
  let f := fun p => c - U p - X p
  have hsite : ∀ x p p', Set.EqOn p p' ({x} : Set G)ᶜ →
      |f p - f p'| ≤ 2 * C * b ^ E := by
    intro x p p' h
    obtain ⟨hU, hX⟩ := hosc x p p' h
    have hbE : b ≤ b ^ E := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb hE
    calc
      |f p - f p'| = |(U p' - U p) + (X p' - X p)| := by dsimp [f]; ring_nf
      _ ≤ |U p' - U p| + |X p' - X p| := abs_add_le _ _
      _ ≤ C * b + C * b ^ E := by rw [abs_sub_comm (U p'), abs_sub_comm (X p')]; gcongr
      _ ≤ 2 * C * b ^ E := by nlinarith [mul_le_mul_of_nonneg_left hbE hC]
  let p := locFillOutside fill (A \ S).toList q
  let p' := locFillOutside fill (A \ S.erase a).toList q
  change 0 < T.coverSum K u p / T.coverSum K u p' ∧
    |Real.log (T.coverSum K u p / T.coverSum K u p')| ≤ _
  rw [hc p, hc p', Real.log_div (Real.exp_ne_zero _) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  exact ⟨div_pos (Real.exp_pos _) (Real.exp_pos _),
    finiteSiteOscillation f _ hsite a p p' (fillOutside_erase_eqOn A S hA a fill q)⟩

end SigmaModel
