module

public import SigmaModel.Defs.Ends.Selection
public import SigmaModel.Proofs.Replace.Compare.Geometry
public import SigmaModel.Proofs.Replace.Integrability.Geometry

/-!
# u.cpt.ordinary-replace: the two tests (P2:L1671–1684)

The bound of the normalized energy `F` on a small square by the squared chords and
the sum of powers on a larger square (P2:L1677–1680), and the variation of the chord
powers of a move of one site (P2:L1683).
-/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.Replace.Compare

namespace SigmaModel.CompactOrdinaryReplace

variable {R : ℕ} [NeZero R]

/-- The normalized energy on a square of real radius `t` inside the square of radius `l`,
P2:L1679. -/
theorem F_le {lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u) (q : Config (Site R R) 3)
    (x : Site R R) {l : ℕ} (hl : 1 ≤ l) {t : ℝ} (ht : radius t ≤ l)
    (hq : ∀ e, chord q e ≤ 1) :
    Replace.F lam u (Replace.ambient q) x t ≤
      18 * (l : ℝ) ^ 2 / (lam * √u) + squarePower q x l / √u := by
  have hsq : 0 < √u := Real.sqrt_pos.mpr hu
  have hchord : ∀ e, 0 ≤ chord q e := fun e => norm_nonneg _
  have hdiff : ∀ e, ‖diff (Replace.ambient q) e‖ = chord q e := fun e => by
    unfold diff Replace.ambient chord
    exact norm_sub_rev _ _
  have hsum : squarePower q x l = ∑ e ∈ insideBonds (ball x l), chord q e ^ p := by
    unfold squarePower insideBonds
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp
  have hS : 0 ≤ squarePower q x l := by
    rw [hsum]
    exact Finset.sum_nonneg fun e _ => Real.rpow_nonneg (hchord e) _
  have hcard : ((insideBonds (ball x l)).card : ℝ) ≤ 18 * (l : ℝ) ^ 2 := by
    have h := Integrability.insideBonds_card_le x (t := (l : ℝ)) (by exact_mod_cast hl)
    rwa [show radius (l : ℝ) = l from Nat.floor_natCast l] at h
  have hsub : insideBonds (ball x (radius t)) ⊆ insideBonds (ball x l) := by
    intro e he
    simp only [insideBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at he ⊢
    exact ⟨ball_mono ht he.1, ball_mono ht he.2⟩
  have hE : E lam (Replace.ambient q) x t ≤
      18 * (l : ℝ) ^ 2 + lam * squarePower q x l := by
    calc E lam (Replace.ambient q) x t
        = ∑ e ∈ insideBonds (ball x (radius t)), (chord q e ^ 2 + lam * chord q e ^ p) := by
          unfold E energy W
          simp only [hdiff]
      _ ≤ ∑ e ∈ insideBonds (ball x l), (chord q e ^ 2 + lam * chord q e ^ p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
            add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (Real.rpow_nonneg (hchord e) _))
      _ ≤ ∑ e ∈ insideBonds (ball x l), (1 + lam * chord q e ^ p) :=
          Finset.sum_le_sum fun e _ => by
            have h2 : chord q e ^ 2 ≤ 1 := pow_le_one₀ (hchord e) (hq e)
            linarith
      _ = ((insideBonds (ball x l)).card : ℝ) + lam * squarePower q x l := by
          rw [Finset.sum_add_distrib, hsum, Finset.mul_sum]
          simp
      _ ≤ _ := by linarith
  have hscale : 0 < scale lam u := by unfold scale; positivity
  unfold Replace.F
  rw [div_le_iff₀ hscale]
  have h0 : 0 ≤ 18 * (l : ℝ) ^ 2 / (lam * √u) := by positivity
  have h1 : 0 ≤ squarePower q x l / √u := div_nonneg hS hsq.le
  have h2 : (18 * (l : ℝ) ^ 2 / (lam * √u) + squarePower q x l / √u) * (lam * √u) =
      18 * (l : ℝ) ^ 2 + lam * squarePower q x l := by
    field_simp
  have h3 : (18 * (l : ℝ) ^ 2 / (lam * √u) + squarePower q x l / √u) * (lam * √u) ≤
      (18 * (l : ℝ) ^ 2 / (lam * √u) + squarePower q x l / √u) * scale lam u := by
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg h0 h1)
    unfold scale
    linarith
  linarith

/-- The chord power `5/2` is Lipschitz on chords at most one. -/
theorem abs_rpow_sub_le {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |a ^ p - b ^ p| ≤ 5 * |a - b| := by
  wlog h : b ≤ a generalizing a b with H
  · rw [abs_sub_comm, abs_sub_comm a]
    exact H hb hb1 ha ha1 (le_of_not_ge h)
  have hpow : ∀ c : ℝ, 0 ≤ c → c ^ p = √c ^ 5 := fun c hc => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 5, ← Real.rpow_mul hc]
    norm_num [p]
  have hxy : √b ≤ √a := Real.sqrt_le_sqrt h
  have hy : 0 ≤ √b := Real.sqrt_nonneg _
  have hx : 0 ≤ √a := Real.sqrt_nonneg _
  have hx1 : √a ≤ 1 := Real.sqrt_le_one.mpr ha1
  have hax : √a ^ 2 = a := Real.sq_sqrt ha
  have hby : √b ^ 2 = b := Real.sq_sqrt hb
  rw [hpow a ha, hpow b hb, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy 5)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  set x := √a
  set y := √b
  rw [← hax, ← hby]
  have hterm : ∀ i j : ℕ, i + j = 4 → x ^ i * y ^ j ≤ x := fun i j hij => by
    calc x ^ i * y ^ j ≤ x ^ i * x ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy j) (pow_nonneg hx i)
      _ = x ^ 4 := by rw [← pow_add, hij]
      _ ≤ x ^ 1 := pow_le_pow_of_le_one hx hx1 (by norm_num)
      _ = x := pow_one x
  have hsum : x ^ 4 * y ^ 0 + x ^ 3 * y ^ 1 + x ^ 2 * y ^ 2 + x ^ 1 * y ^ 3 + x ^ 0 * y ^ 4 ≤
      5 * (x + y) := by
    linarith [hterm 4 0 rfl, hterm 3 1 rfl, hterm 2 2 rfl, hterm 1 3 rfl, hterm 0 4 rfl]
  have h := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hxy)
  linear_combination h

/-- At most four bonds touch one site. -/
theorem touchingBonds_singleton_card (y : Site R R) :
    (touchingBonds ({y} : Finset (Site R R))).card ≤ 4 := by
  have hsub : touchingBonds ({y} : Finset (Site R R)) ⊆
      {(y, 0), (y, 1), (y - step R R 0, 0), (y - step R R 1, 1)} := by
    rintro ⟨z, i⟩ he
    simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Bond.tip] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases he with h | h
    · subst h
      fin_cases i <;> simp
    · have hz : z = y - step R R i := by rw [← h]; simp
      subst hz
      fin_cases i <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_four

/-- The variation of the chord powers of a small move of one site, P2:L1683. -/
theorem variation_single {q q' : Config (Site R R) 3} {y : Site R R} {ε : ℝ}
    (hfix : ∀ z, z ≠ y → q' z = q z) (hy : ‖(q' y : Amb 3) - q y‖ ≤ ε)
    (h : ∀ e ∈ touchingBonds ({y} : Finset (Site R R)), chord q e ≤ 1 ∧ chord q' e ≤ 1) :
    localPowerVariation q q' {y} ≤ 40 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hy
  have hsite : ∀ z, ‖(q' z : Amb 3) - q z‖ ≤ ε := fun z => by
    by_cases hz : z = y
    · rw [hz]; exact hy
    · rw [hfix z hz, sub_self, norm_zero]; exact hε
  have hbond : ∀ e : Bond R, |chord q' e - chord q e| ≤ 2 * ε := fun e => by
    unfold chord
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show ((q' e.1 : Amb 3) - q' e.tip) - ((q e.1 : Amb 3) - q e.tip) =
      ((q' e.1 : Amb 3) - q e.1) - ((q' e.tip : Amb 3) - q e.tip) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hsite e.1, hsite e.tip])
  have hvar : localPowerVariation q q' {y} =
      ∑ e ∈ touchingBonds ({y} : Finset (Site R R)), |chord q' e ^ p - chord q e ^ p| := by
    unfold localPowerVariation touchingBonds
    rw [Finset.sum_filter]
  have hterm : ∀ e ∈ touchingBonds ({y} : Finset (Site R R)),
      |chord q' e ^ p - chord q e ^ p| ≤ 10 * ε := fun e he => by
    have h1 := abs_rpow_sub_le (a := chord q' e) (b := chord q e) (norm_nonneg _) (h e he).2
      (norm_nonneg _) (h e he).1
    linarith [hbond e]
  rw [hvar]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((touchingBonds ({y} : Finset (Site R R))).card : ℝ) ≤ 4 := by
    exact_mod_cast touchingBonds_singleton_card y
  calc ((touchingBonds ({y} : Finset (Site R R))).card : ℝ) * (10 * ε)
      ≤ 4 * (10 * ε) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 40 * ε := by ring

end SigmaModel.CompactOrdinaryReplace
