module

public import SigmaModel.Proofs.Screen.CommTwo.Decompose
public import SigmaModel.Proofs.Screen.CommTwo.Inverse
public import SigmaModel.Proofs.Screen.CommTwo.Scalars

/-! Summation of the inverse norms in L6038–L6042. -/

public section

namespace SigmaModel.ScreenCommTwo

open MeasureTheory FormCalc
open scoped ENNReal

noncomputable section

variable {n t w p : ℕ}

/-- Cauchy--Schwarz for two continuous conditional form sources. -/
theorem inverse_add (hn : 2 ≤ n) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (X : Finset (Site t w)) (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ]
    (U V : Source n t w p)
    (hU : ∀ I, Continuous (fun q => U q I)) (hV : ∀ I, Continuous (fun q => V q I)) :
    (∫ η, screenBoxInverse β r X (fun q I => U q I + V q I) η ∂μ) ≤
      2 * ((∫ η, screenBoxInverse β r X U η ∂μ) +
        ∫ η, screenBoxInverse β r X V η ∂μ) := by
  let F (o : Bool) : Source n t w p := if o then U else V
  have hF (o : Bool) (I : Idx (Site t w) n (p + 1)) : Continuous (fun q => F o q I) := by
    cases o <;> simp [F, hU, hV]
  have h := inverse_sum hn hβ hr X μ Finset.univ F (fun _ => 1) hF (fun _ => 1)
    (fun _ _ => by norm_num)
  simp only [Fintype.sum_bool, one_mul, norm_one, one_pow, div_one, F,
    ite_true, Bool.false_eq_true, ite_false] at h
  norm_num at h
  simpa only [add_comm] using h

namespace Chart

variable (c : Chart t w)

theorem diff_inverse_bound (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ]
    (f : Site t w → Site t w → ℝ) (B B' : Matrix (Fin n) (Fin n) ℝ)
    {j : ℕ} (hj : j ≤ c.k) {D : ℝ} (hD : 0 ≤ D)
    (hpiece : ∀ o : Bool,
      (∫ η, screenBoxInverse β (c.L ^ c.J : ℕ) c.X
        (wedgeField c.X (c.orientedCoeff f j o) B B') η ∂μ) ≤
        D * ∑ P ∈ c.oriented j o, c.tileCoeff f j P ^ 2 * P.1.card * P.2.card) :
    (∫ η, screenBoxInverse β (c.L ^ c.J : ℕ) c.X (wedgeField c.X (c.diff f j) B B') η ∂μ) ≤
      4 * D * ∑ z ∈ c.X ×ˢ c.X, c.diff f j z.1 z.2 ^ 2 := by
  let V (o : Bool) := wedgeField c.X (c.orientedCoeff f j o) B B'
  have hr : (0 : ℝ) < (c.L ^ c.J : ℕ) := by exact_mod_cast c.pos c.J
  have he : wedgeField c.X (c.diff f j) B B' = fun q I => V false q I + V true q I := by
    funext q I
    rw [c.wedge_diff_sum f hj B B' q I, Fintype.sum_bool]
    exact add_comm _ _
  rw [he]
  have h := inverse_add hn hβ hr c.X μ (V false) (V true)
    (wedgeField_continuous c.X _ _ _) (wedgeField_continuous c.X _ _ _)
  have hp (o : Bool) : (∫ η, screenBoxInverse β (c.L ^ c.J : ℕ) c.X (V o) η ∂μ) ≤
      D * ∑ z ∈ c.X ×ˢ c.X, c.diff f j z.1 z.2 ^ 2 :=
    (hpiece o).trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (c.oriented_sub j o)
        (fun _ _ _ => by positivity)).trans (c.tile_budget f hj)) hD)
  exact h.trans (by linarith [hp false, hp true])

theorem near_inverse_bound (hn : 2 ≤ n) {β : ℝ} (_hβ : 0 < β)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (f : Site t w → Site t w → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, |f x y| ≤ C)
    {b d : Fin n × Fin n} (hb : b ∈ planes n) (hd : d ∈ planes n) :
    (∫ η, screenBoxInverse β (c.L ^ c.J : ℕ) c.X
      (wedgeField c.X (c.remainder f) (planeGen b.1 b.2) (planeGen d.1 d.2)) η ∂μ) ≤
      361 * (n : ℝ) ^ 2 * c.X.card * (2 * C * (n : ℝ) ^ 2) ^ 2 := by
  let V := wedgeField c.X (c.remainder f) (planeGen b.1 b.2) (planeGen d.1 d.2)
  have hR (x y : Site t w) : |c.remainder f x y| ≤ C := by
    unfold Chart.remainder
    split_ifs
    · simpa using hC
    · exact hf _ _
  -- Only the labels in X are read by the conditional norm.
  let g (x y : Site t w) :=
    if siteMaxDist x y < 10 then c.remainder f x y else 0
  have hg (x y : Site t w) : |g x y| ≤ C := by
    unfold g
    split_ifs
    · exact hR _ _
    · simpa using hC
  have hgzero (x y : Site t w) (hxy : 10 ≤ siteMaxDist x y) : g x y = 0 := by
    simp [g, not_lt.mpr hxy]
  have he : V = wedgeField c.X g (planeGen b.1 b.2) (planeGen d.1 d.2) := by
    funext q I
    unfold V wedgeField
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hxy : siteMaxDist x y < 10
    · simp [g, hxy]
    · have ha : c.apart 0 x y := by
        by_contra hn
        exact hxy ((c.not_apart_zero hx hy).mp hn)
      simp [g, hxy, Chart.remainder, ha]
  let D : ℝ := 361 * (n : ℝ) ^ 2 * c.X.card * (2 * C * (n : ℝ) ^ 2) ^ 2
  have hpoint η : screenBoxInverse β (c.L ^ c.J : ℕ) c.X V η ≤ D := by
    rw [he]
    exact inverse_le_of_array_bound (by omega) β (c.L ^ c.J : ℕ) c.X _
      (wedgeField_continuous c.X g _ _) η (by positivity)
      (fun q => near_array_bound c.X g hC hg hgzero hb hd η q)
  have h := integral_mono_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const D) (Filter.Eventually.of_forall hpoint)
  simpa using h

theorem scales_inverse_bound (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (f : Site t w → Site t w → ℝ) (B B' : Matrix (Fin n) (Fin n) ℝ)
    {D E : ℝ} (hD : 0 ≤ D)
    (hlog : (∑ j ∈ Finset.range (c.J + 1), ((c.L : ℝ) ^ (c.J - j))⁻¹ *
        screenLog (c.L ^ c.J : ℕ) (c.L ^ j : ℕ) ^ 2) ≤ E)
    (hlevel : ∀ j ≤ c.J,
      (∫ η, screenBoxInverse β (c.L ^ c.J : ℕ) c.X (wedgeField c.X (c.diff f j) B B') η ∂μ) ≤
        D * (((c.L : ℝ) ^ (c.J - j))⁻¹) ^ 2 *
          screenLog (c.L ^ c.J : ℕ) (c.L ^ j : ℕ) ^ 2) :
    (∫ η, screenBoxInverse β (c.L ^ c.J : ℕ) c.X
      (fun q I => ∑ j ∈ Finset.range (c.J + 1), wedgeField c.X (c.diff f j) B B' q I) η ∂μ) ≤
      2 * D * E := by
  let w (j : ℕ) := ((c.L : ℝ) ^ (c.J - j))⁻¹
  have hLp : (0 : ℝ) < c.L := by exact_mod_cast (show 0 < c.L from by have := c.hL; omega)
  have hw j : 0 < w j := by positivity
  have hr : (0 : ℝ) < (c.L ^ c.J : ℕ) := by exact_mod_cast c.pos c.J
  have hs := inverse_sum hn hβ hr c.X μ (Finset.range (c.J + 1))
    (fun j => wedgeField c.X (c.diff f j) B B') (fun _ => 1)
    (fun j => wedgeField_continuous c.X (c.diff f j) B B') w (fun j _ => hw j)
  simp only [one_mul, norm_one, one_pow] at hs
  have hsum : (∑ j ∈ Finset.range (c.J + 1), 1 / w j *
      ∫ η, screenBoxInverse β (c.L ^ c.J : ℕ) c.X (wedgeField c.X (c.diff f j) B B') η ∂μ) ≤
      D * E := by
    calc
      _ ≤ ∑ j ∈ Finset.range (c.J + 1),
        (1 / w j) * (D * (w j) ^ 2 * screenLog (c.L ^ c.J : ℕ) (c.L ^ j : ℕ) ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hlevel j (by
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (by positivity)
      _ = D * ∑ j ∈ Finset.range (c.J + 1),
          w j * screenLog (c.L ^ c.J : ℕ) (c.L ^ j : ℕ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        field_simp [(hw j).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hD
  have hE : 0 ≤ E :=
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)).trans hlog
  refine hs.trans ?_
  calc
    _ ≤ 2 * (D * E) := mul_le_mul (weights_sum c.hL) hsum
      (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
        (integral_nonneg fun _ => sq_nonneg _)) (by norm_num)
    _ = _ := by ring

end Chart

end

end SigmaModel.ScreenCommTwo
