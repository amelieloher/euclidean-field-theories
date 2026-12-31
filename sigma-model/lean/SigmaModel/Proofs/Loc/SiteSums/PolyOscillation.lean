module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Proofs.Loc.SiteSums.PolyGeometry
import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude

/-! One-site oscillation of the masked polynomial series (L2890). -/

public section

namespace SigmaModel.LocSiteSums

variable {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)

omit [Fintype G] in
private theorem maskedPoly_bound {n k : ℕ} (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    (o : G) (r : Fin k → Site 0 0 × Site 0 0) (q : Config G n) :
    |maskedPoly T sym u o r q| ≤ 2 * displacementFactor r := by
  unfold maskedPoly
  dsimp only
  split_ifs
  · exact polyTermOn_bound _ _ _ _
  · rw [abs_zero]
    linarith [displacement_one_le r]

private theorem weighted_budget {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    let W (r : Fin p.2 → Site 0 0 × Site 0 0) := |a p.1 p.2 r| * displacementFactor r ^ 3
    Summable W ∧ (∑' r, W r) ≤ C := by
  dsimp only
  have hpos (r : Fin p.2 → Site 0 0 × Site 0 0) :
      0 ≤ |a p.1 p.2 r| * displacementFactor r ^ 3 := by
    have := displacement_one_le r
    positivity
  have hle (s : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
      (∑ r ∈ s, |a p.1 p.2 r| * displacementFactor r ^ 3) ≤ C := by
    refine (Finset.sum_le_sum fun r _ => ?_).trans ((ha p hp).2 s)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (displacement_cubed_le r (ha p hp).1.le).trans (le_add_of_nonneg_right ?_)
    split <;> positivity
  have hs := summable_of_sum_le hpos hle
  exact ⟨hs, hs.tsum_le_of_sum_le hle⟩

private theorem maskedPoly_anchor_delta {n k : ℕ} (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    (x : G) (r : Fin k → Site 0 0 × Site 0 0) {q q' : Config G n}
    (hq : Set.EqOn q q' ({x} : Set G)ᶜ) :
    (∑ o, |maskedPoly T sym u o r q - maskedPoly T sym u o r q'|) ≤
      100 * displacementFactor r ^ 3 := by
  classical
  let B := Finset.univ.filter fun o => T.graphDist x o ≤ polyRadius r
  have hcard : (B.card : ℝ) ≤ 25 * displacementFactor r ^ 2 := by
    have hb : B.card ≤ (2 * polyRadius r + 1) ^ 2 := graphBall_card T x _
    have hR := polyRadius_le r
    have hA := displacement_one_le r
    calc
      (B.card : ℝ) ≤ (2 * (polyRadius r : ℝ) + 1) ^ 2 := by exact_mod_cast hb
      _ ≤ (5 * displacementFactor r) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  rw [← Finset.sum_subset (Finset.subset_univ B)]
  · calc
      _ ≤ B.card • (4 * displacementFactor r) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun o _ => ?_
        have h := abs_sub (maskedPoly T sym u o r q) (maskedPoly T sym u o r q')
        linarith [maskedPoly_bound T sym u o r q, maskedPoly_bound T sym u o r q']
      _ ≤ (25 * displacementFactor r ^ 2) * (4 * displacementFactor r) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by linarith [displacement_one_le r])
      _ = _ := by ring
  · intro o _ ho
    have hfar : polyRadius r < T.graphDist o x := by
      rw [graphDist_comm T o x]
      exact lt_of_not_ge (fun h => ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rw [maskedPoly_eq_of_far T sym u o x r hq hfar, sub_self, abs_zero]

private theorem poly_order_oscillation {n : ℕ} (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) {p : ℕ × ℕ}
    (hp : p ∈ polyOrders) {x : G} {q q' : Config G n}
    (hq : Set.EqOn q q' ({x} : Set G)ᶜ) :
    |(∑ o, ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q) -
      (∑ o, ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q')| ≤ 100 * C := by
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) := |a p.1 p.2 r| * displacementFactor r ^ 3
  obtain ⟨hs, hW⟩ : Summable W ∧ (∑' r, W r) ≤ C := weighted_budget ha hp
  let f (v : Config G n) (o : G) (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    a p.1 p.2 r * maskedPoly T sym u o r v
  have hf (v : Config G n) (o : G) : Summable (fun r => |f v o r|) := by
    refine (hs.mul_left 2).of_nonneg_of_le (fun _ => abs_nonneg _) fun r => ?_
    dsimp only [f, W]
    rw [abs_mul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (maskedPoly_bound T sym u o r v).trans ?_
    have hr := displacement_one_le r
    have hc := pow_le_pow_right₀ hr (show 1 ≤ 3 by decide)
    simpa only [pow_one] using mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)
  let d o r := |f q o r - f q' o r|
  have hd (o : G) : Summable (d o) :=
    ((hf q o).add (hf q' o)).of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => abs_sub _ _
  have ho (o : G) : |(∑' r, f q o r) - (∑' r, f q' o r)| ≤ ∑' r, d o r := by
    have hsum (v : Config G n) : Summable (f v o) :=
      (hf v o).of_norm_bounded fun r => (Real.norm_eq_abs _).le
    rw [← (hsum q).tsum_sub (hsum q')]
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hd o :
        Summable fun r => ‖f q o r - f q' o r‖))
  change |(∑ o, ∑' r, f q o r) - (∑ o, ∑' r, f q' o r)| ≤ _
  calc
    _ ≤ ∑ o, ∑' r, d o r := (abs_sum_sub_le _ _ _).trans (Finset.sum_le_sum fun o _ => ho o)
    _ = ∑' r, ∑ o, d o r := (Summable.tsum_finsetSum fun o _ => hd o).symm
    _ ≤ ∑' r, 100 * W r := by
      refine (summable_sum fun o _ => hd o).tsum_le_tsum (fun r => ?_) (hs.mul_left 100)
      simp only [d, f, ← mul_sub, abs_mul, ← Finset.mul_sum, W]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (maskedPoly_anchor_delta T sym u x r hq) (abs_nonneg _)
    _ ≤ 100 * C := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hW (by norm_num)

private theorem poly_zpow_le {p : ℕ × ℕ} (hp : p ∈ polyOrders) {b : ℝ} (hb : 1 ≤ b) :
    b ^ ((p.2 : ℤ) - p.1) ≤ b := by
  have hh : (p.2 : ℤ) - p.1 ≤ 1 := by
    simp [polyOrders] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  simpa using zpow_le_zpow_right₀ hb hh

theorem poly_oscillation {n : ℕ} (sym : Finset (Bool × Bool × Bool)) {u b : ℝ} (hb : 1 ≤ b)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {x : G} {q q' : Config G n} (hq : Set.EqOn q q' ({x} : Set G)ᶜ) :
    |(∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
        ∑ o, ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q) -
      (∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
        ∑ o, ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q')| ≤ 500 * C * b := by
  have hC : 0 ≤ C := by
    simpa using (ha (1, 2) (by simp [polyOrders])).2 ∅
  calc
    _ ≤ ∑ p ∈ polyOrders, |b ^ ((p.2 : ℤ) - p.1) *
          (∑ o, ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q) -
          b ^ ((p.2 : ℤ) - p.1) *
          (∑ o, ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q')| := abs_sum_sub_le _ _ _
    _ ≤ ∑ _ ∈ polyOrders, b * (100 * C) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (zpow_nonneg (zero_le_one.trans hb) _)]
      exact mul_le_mul (poly_zpow_le hp hb) (poly_order_oscillation T sym u ha hp hq)
        (abs_nonneg _) (zero_le_one.trans hb)
    _ = _ := by
      have hcard : polyOrders.card = 5 := by decide
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring

end SigmaModel.LocSiteSums
