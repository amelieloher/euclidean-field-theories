module

public import SigmaModel.Proofs.Exp.PolynomialTerms.Value

/-! Chord length along a polynomial graph (L2086).
The elementary path argument is from SigmaModel/Proofs/Exp/PolynomialTerms/Value.lean
in this repository. -/

public section

namespace SigmaModel.Nominal

open LocSiteSums

private theorem int_chord_le {E : Type*} [NormedAddCommGroup E] (f : ℤ → E)
    (a : ℤ) {u : ℝ}
    (h : ∀ k ∈ Finset.Ico (min 0 a) (max 0 a), ‖f (k + 1) - f k‖ ≤ u) :
    ‖f a - f 0‖ ≤ (a.natAbs : ℝ) * u := by
  let l := min 0 a
  let r := max 0 a
  let m := (r - l).toNat
  have hml : l + (m : ℤ) = r := by
    dsimp [m, l, r]
    omega
  have hm : m = a.natAbs := by
    dsimp [m, l, r]
    omega
  have hsum := dist_le_range_sum_dist (fun k : ℕ => f (l + (k : ℤ))) m
  have hb : dist (f l) (f r) ≤ (m : ℝ) * u := by
    simp only [Nat.cast_zero, add_zero, hml] at hsum
    refine hsum.trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range m, u := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : (k : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hk
        rw [Nat.cast_succ, ← add_assoc, dist_comm, dist_eq_norm]
        exact h _ (Finset.mem_Ico.mpr ⟨by change l ≤ l + (k : ℤ); omega,
          by change l + (k : ℤ) < r; omega⟩)
      _ = _ := by simp
  rw [hm] at hb
  by_cases ha : 0 ≤ a
  · simpa only [l, r, min_eq_left ha, max_eq_right ha, dist_comm (f 0),
      dist_eq_norm] using hb
  · have ha' := le_of_not_ge ha
    simpa only [l, r, min_eq_right ha', max_eq_left ha', dist_eq_norm] using hb


theorem poly_path_chord_le {n : ℕ} (q : Config (Site 0 0) n) (o d : Site 0 0)
    {u : ℝ} (h : IsShort u (pathBonds o d) q) :
    ‖(q (o + d) : Amb n) - q o‖ ≤ (stepNorm (toLattice d) : ℝ) * u := by
  obtain ⟨a, b⟩ := d
  let fv (k : ℤ) : Amb n := q (o + ((0, k) : Site 0 0))
  let fh (k : ℤ) : Amb n := q (o + ((k, b) : Site 0 0))
  have hv := int_chord_le fv (coordInt b) (u := u) (by
    intro k hk
    have he : (o + ((0, k) : Site 0 0), (1 : Fin 2)) ∈ pathBonds o (a, b) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(0, k), Finset.mem_product.mpr ⟨by simp, hk⟩, rfl⟩)
    have hh := h _ he
    dsimp [fv]
    have hs : o + ((0, k) : Site 0 0) + step 0 0 1 =
        o + ((0, (k + 1 : ℤ)) : Site 0 0) := by
      change (o + ((0, k) : Site 0 0)) + ((0, 1) : Site 0 0) = _
      rw [add_assoc]
      rfl
    rwa [bondDiff, Bond.tip, hs] at hh)
  have hh := int_chord_le fh (coordInt a) (u := u) (by
    intro k hk
    have he : (o + ((k, b) : Site 0 0), (0 : Fin 2)) ∈ pathBonds o (a, b) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(k, coordInt b), Finset.mem_product.mpr ⟨hk, by simp⟩, rfl⟩)
    have hh := h _ he
    dsimp [fh]
    have hs : (o + ((k, b) : Site 0 0)) + step 0 0 0 =
        o + (((k + 1 : ℤ), b) : Site 0 0) := by
      change (o + ((k, b) : Site 0 0)) + ((1, 0) : Site 0 0) = _
      rw [add_assoc]
      congr 1
      exact Prod.ext rfl (add_zero b)
    rwa [bondDiff, Bond.tip, hs] at hh)
  have htri : ‖fh (coordInt a) - fv 0‖ ≤ ‖fh (coordInt a) - fv (coordInt b)‖ +
      ‖fv (coordInt b) - fv 0‖ := by
    have h := dist_triangle (fh (coordInt a)) (fv (coordInt b)) (fv 0)
    simpa only [dist_eq_norm] using h
  have hv' : fv 0 = q o := by
    change (q (o + (0 : Site 0 0)) : Amb n) = q o
    rw [add_zero]
  have hmid : fh 0 = fv (coordInt b) := rfl
  change ‖fh (coordInt a) - (q o : Amb n)‖ ≤
    (((coordInt a).natAbs + (coordInt b).natAbs : ℕ) : ℝ) * u
  rw [← hv', Nat.cast_add, add_mul]
  rw [hmid] at hh
  exact htri.trans (add_le_add hh hv)

end SigmaModel.Nominal
