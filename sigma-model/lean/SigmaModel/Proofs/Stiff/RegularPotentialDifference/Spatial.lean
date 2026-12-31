module

public import SigmaModel.Defs.Stiff.Locality
public import SigmaModel.Proofs.Stiff.Inverse.Weights
public import SigmaModel.Proofs.Compact.Quartic.Geometry

/-! # Spatial summation for the precision correction in RegularPotentialDifference
(P2:L2683–2687). -/

public section

namespace SigmaModel.RegularPotentialDifference

open Compact Stiff

noncomputable section

/-- The distance to the changed set has the stipulated value zero when it is empty. -/
theorem changedDist_self {R n : ℕ} (V : Config (Site R R) n) (x : Site R R) :
    changedDist V V x = 0 := by
  have : IsEmpty {Z // V Z ≠ V Z} := ⟨fun z => z.2 rfl⟩
  unfold changedDist iInf
  rw [Set.range_eq_empty, Real.sInf_empty]

/-- The distance to the changed set is nonnegative. -/
theorem changedDist_nonneg {R n : ℕ} (V W : Config (Site R R) n) (x : Site R R) :
    0 ≤ changedDist V W x := by
  by_cases h : V = W
  · subst W
    rw [changedDist_self]
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h
  have : Nonempty {Z // V Z ≠ W Z} := ⟨⟨y, hy⟩⟩
  exact le_ciInf fun _ => Nat.cast_nonneg _

theorem dist_triangle_real {R : ℕ} (x y z : Site R R) :
    (siteDist x z : ℝ) ≤ siteDist x y + siteDist y z := by
  exact_mod_cast Bg.PathGeometry.dist_triangle x y z

/-- Moving the point of reference by one distance costs at most that distance. -/
theorem changedDist_le_add {R n : ℕ} (V W : Config (Site R R) n) (x y : Site R R) :
    changedDist V W x ≤ siteDist x y + changedDist V W y := by
  by_cases h : V = W
  · subst W
    simp only [changedDist_self, add_zero, Nat.cast_nonneg]
  obtain ⟨z, hz⟩ := Function.ne_iff.mp h
  have : Nonempty {Z // V Z ≠ W Z} := ⟨⟨z, hz⟩⟩
  apply sub_le_iff_le_add'.mp
  apply le_ciInf
  intro u
  have hb : BddBelow (Set.range fun Z : {Z // V Z ≠ W Z} => (siteDist x Z.1 : ℝ)) :=
    ⟨0, by rintro _ ⟨Z, rfl⟩; positivity⟩
  have h₁ := ciInf_le hb u
  have h₂ := dist_triangle_real x y u.1
  change changedDist V W x ≤ _ at h₁
  linarith

/-- The weighted off-diagonal precision budget controls one entry in block units. -/
theorem offDiagonal_bound {g : Grid} {d : ℕ} (D : ConditionalData g d) (hg : g.Legal)
    {c B a : ℝ} (hA : D.Precision c B a) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (x y : g.X) (hxy : x ≠ y) :
    |g.A D.φ D.incoming.K x y| ≤
      (B * Real.exp (8*a)) * Real.exp (-a * siteDist (g.index x) (g.index y)) := by
  have hdist : 1 ≤ (siteDist x y : ℝ) := by
    have h : siteDist x y ≠ 0 := fun h => hxy ((Bg.PathGeometry.dist_zero_iff _ _).mp h)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  have h := Finset.single_le_sum (fun w _ => show 0 ≤
    |g.A D.φ D.incoming.K x w| * (siteDist x w : ℝ)^2 *
      Real.exp (a * siteDist x w / g.L) by positivity) (Finset.mem_univ y)
  have hb := h.trans (hA.2.2.1 x)
  have h' : |g.A D.φ D.incoming.K x y| * Real.exp (a * siteDist x y / g.L) ≤ B :=
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hdist)) (Real.exp_nonneg _)).trans hb
  have h'' : |g.A D.φ D.incoming.K x y| ≤ B * Real.exp (-a * siteDist x y / g.L) := by
    rw [neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h'
  exact h''.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ConditionalInverse.fine_exp_le_block_exp hg ha x y) hB)

private theorem le_min_add_dist {R : ℕ} (p x y : Site R R) :
    (siteDist p x : ℝ) ≤
      min (siteDist p x : ℝ) (siteDist p y : ℝ) + siteDist x y := by
  have ht := dist_triangle_real p y x
  rw [Bg.PathGeometry.dist_comm y x] at ht
  rcases le_total (siteDist p x : ℝ) (siteDist p y : ℝ) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · rwa [min_eq_right h]

/-- A pair of anchors absorbs the label diameter, the agreement distance, and a site weight. -/
theorem pair_exponent {R n m : ℕ} (V W : Config (Site R R) n) (J : Fin m → Site R R)
    (i : Fin m) (x y : Site R R) :
    let e := (siteDist x y : ℝ)
    let S := ∑ j, min (siteDist (J j) x : ℝ) (siteDist (J j) y : ℝ)
    let r := min (changedDist V W x) (changedDist V W y)
    (diameter J : ℝ) + changedDist V W (J i) + siteDist (J i) x ≤ 4 * (e + S + r) := by
  intro e S r
  let s := fun j => min (siteDist (J j) x : ℝ) (siteDist (J j) y : ℝ)
  have hs (j : Fin m) : 0 ≤ s j := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum (j : Fin m) : s j ≤ S := Finset.single_le_sum (fun k _ => hs k) (Finset.mem_univ j)
  have hdx (j : Fin m) : (siteDist (J j) x : ℝ) ≤ s j + e := le_min_add_dist _ _ _
  have hdy (j : Fin m) : (siteDist (J j) y : ℝ) ≤ s j + e := by
    simpa only [s, e, min_comm, Bg.PathGeometry.dist_comm y x] using
      le_min_add_dist (J j) y x
  have hd : (diameter J : ℝ) ≤ 2 * S + 2 * e := by
    have h (j k : Fin m) : (siteDist (J j) (J k) : ℝ) ≤ 2*S + 2*e := by
      have ht := dist_triangle_real (J j) x (J k)
      rw [Bg.PathGeometry.dist_comm x (J k)] at ht
      linarith [hdx j, hdx k, hsum j, hsum k]
    have h' : diameter J ≤ ⌊2*S + 2*e⌋₊ :=
      CompactQuartic.diameter_le J fun j k => Nat.le_floor (h j k)
    exact (Nat.cast_le.mpr h').trans (Nat.floor_le (by
      have he : 0 ≤ e := Nat.cast_nonneg _
      linarith [hs i, hsum i]))
  have hcr : changedDist V W (J i) ≤ r + s i + e := by
    rcases le_total (changedDist V W x) (changedDist V W y) with h | h
    · rw [show r = changedDist V W x from min_eq_left h]
      linarith [changedDist_le_add V W (J i) x, hdx i]
    · rw [show r = changedDist V W y from min_eq_right h]
      linarith [changedDist_le_add V W (J i) y, hdy i]
  have hr : 0 ≤ r := le_min (changedDist_nonneg ..) (changedDist_nonneg ..)
  linarith [hdx i, hsum i]

/-- Reserve half the precision decay for the sum in the other fine site. -/
theorem pair_exponent_split {R n m : ℕ} (V W : Config (Site R R) n)
    (J : Fin m → Site R R) (i : Fin m) (x y : Site R R)
    {q a r ρ : ℝ} (hqa : q ≤ a) (hqr : q ≤ r) (hρ : 0 ≤ ρ) (hρq : 8*ρ ≤ q) :
    let e := (siteDist x y : ℝ)
    let S := ∑ j, min (siteDist (J j) x : ℝ) (siteDist (J j) y : ℝ)
    let t := min (changedDist V W x) (changedDist V W y)
    (-a*e - q*S - r*t ≤
      -ρ * ((diameter J : ℝ) + changedDist V W (J i)) - ρ*siteDist (J i) x - (q/2)*e) := by
  intro e S t
  have he : 0 ≤ e := Nat.cast_nonneg _
  have ht : 0 ≤ t := le_min (changedDist_nonneg ..) (changedDist_nonneg ..)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_left (pair_exponent V W J i x y) hρ
  have hq : 0 ≤ q/2 := by linarith
  have hb := mul_le_mul_of_nonneg_right (show 4*ρ ≤ q/2 by linarith)
    (add_nonneg (add_nonneg he hS) ht)
  nlinarith [mul_le_mul_of_nonneg_right hqa he, mul_le_mul_of_nonneg_right hqr ht,
    mul_nonneg hq hS, mul_nonneg hq ht]

end
end SigmaModel.RegularPotentialDifference
