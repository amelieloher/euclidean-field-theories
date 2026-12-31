module

public import SigmaModel.Proofs.Screen.CommOne.Tiles
public import SigmaModel.Proofs.Screen.CommOne.Score
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The score profiles of successive centres (L6044–L6048)
The top profile is a single translate, and every later profile is a difference.
-/

public section

namespace SigmaModel.ScreenCommOne

noncomputable section

namespace TileHierarchy

variable {t w L J : ℕ} {a : Site t w} {X U : Finset (Site t w)}
    (H : TileHierarchy X a L J U)

@[expose] def profile (χ : Amb 2 → ℝ) (u v : ℝ) (d : ℕ)
    (D : Finset (Site t w)) (x : Site t w) : ℝ :=
  match d with
  | 0 => screenProfileAt (screenProfile χ u v) (H.center 0 D) x
  | e+1 => screenProfileAt (screenProfile χ u v) (H.center (e+1) D) x -
      screenProfileAt (screenProfile χ u v) (H.center e (H.parent e D)) x

@[expose] def quality (u v : ℝ) (d : ℕ) (D : Finset (Site t w)) : ℝ :=
  match d with
  | 0 => screenProfileSingleBound u v
  | e+1 => screenProfileDiffBound u v
      (screenProfileAt (fun z => ‖z‖) (H.center (e+1) D) (H.center e (H.parent e D)))

/-- Every profile has the boundary margin and close-centre distance of the corrected statement. -/
theorem profile_compatible (hL : 2 ≤ L) (χ : Amb 2 → ℝ) (u v : ℝ)
    (hmargin : ∀ y ∈ U, ∀ x ∉ X, 4 * v + 10 ≤ siteDist y x)
    (d : ℕ) (hd : d ≤ J) (D : Finset (Site t w)) (hD : D ∈ H.tiles d) :
    IsScreenScoreProfile X (L ^ J) u v χ (H.center d D)
      (H.profile χ u v d D) (H.quality u v d D) := by
  have hy := H.center_mem d hd D hD
  refine ⟨hmargin _ (H.subset d hd D hD hy), ?_⟩
  cases d with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ e =>
    refine Or.inr ⟨H.center e (H.parent e D), ?_, rfl, rfl⟩
    have hdist := H.center_dist e (by omega) D hD
    have hpow : L ^ (J-e) ≤ L ^ J := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    exact hdist.trans (by
      have hpr : ((L ^ (J-e) : ℕ) : ℝ) ≤ (L ^ J : ℕ) := by exact_mod_cast hpow
      linarith [show (0 : ℝ) ≤ (L ^ J : ℕ) by positivity])

/-- At depth d the squared profile budget is at most C L^{-2d}/a_f. -/
theorem quality_bound (hL : 2 ≤ L) {u v : ℝ} (hu : (L : ℝ) ^ J ≤ u)
    (ha : 1 ≤ screenProfileLog u v) (d : ℕ) (hd : d ≤ J)
    (D : Finset (Site t w)) (hD : D ∈ H.tiles d) :
    H.quality u v d D ≤ 4 * (L : ℝ) ^ 2 /
      (((L : ℝ) ^ d) ^ 2 * screenProfileLog u v) := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hu' : 0 < u := (pow_pos (by positivity : 0 < (L : ℝ)) J).trans_le hu
  have ha' : 0 < screenProfileLog u v := by linarith
  cases d with
  | zero =>
    simp only [quality, screenProfileSingleBound, pow_zero, one_pow, one_mul, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) ha'.le
  | succ e =>
    let δ := screenProfileAt (fun z => ‖z‖) (H.center (e+1) D)
      (H.center e (H.parent e D))
    have hδ : 0 ≤ δ := norm_nonneg _
    have hdist : δ ≤ 2 * (L : ℝ) ^ (J-e) := by
      exact_mod_cast H.center_dist e (by omega) D hD
    have hdprod : δ * (L : ℝ) ^ (e+1) ≤ 2 * (L : ℝ) * u := calc
      _ ≤ (2 * (L : ℝ) ^ (J-e)) * (L : ℝ) ^ (e+1) :=
        mul_le_mul_of_nonneg_right hdist (by positivity)
      _ = 2 * (L : ℝ) * (L : ℝ) ^ J := by
        rw [mul_assoc, ← pow_add, show J-e+(e+1) = J+1 by omega, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    have hsq := pow_le_pow_left₀ (mul_nonneg hδ (by positivity)) hdprod 2
    rw [mul_pow, mul_pow, mul_pow] at hsq
    change δ ^ 2 / (u ^ 2 * screenProfileLog u v ^ 2) ≤ _
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have he := mul_le_mul_of_nonneg_right hsq ha'.le
    have haa : screenProfileLog u v ≤ screenProfileLog u v ^ 2 := by nlinarith
    calc
      _ = (δ ^ 2 * ((L : ℝ) ^ (e+1)) ^ 2) * screenProfileLog u v := by ring
      _ ≤ (2 ^ 2 * (L : ℝ) ^ 2 * u ^ 2) * screenProfileLog u v := he
      _ ≤ (2 ^ 2 * (L : ℝ) ^ 2 * u ^ 2) * screenProfileLog u v ^ 2 :=
        mul_le_mul_of_nonneg_left haa (by positivity)
      _ = _ := by ring

/-- The score at the bottom centre is the telescoping sum of level scores. -/
theorem score_telescope {n : ℕ} (β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (χ : Amb 2 → ℝ) (u v : ℝ) (q : Config (Site t w) n)
    (x : Site t w) :
    (∑ d ∈ Finset.range (J+1), ∑ D ∈ H.tiles d, if x ∈ D then
      screenBoxScore β X A (H.profile χ u v d D) q else 0) =
      if x ∈ U then screenBoxScore β X A (screenProfileAt (screenProfile χ u v) x) q else 0 := by
  classical
  by_cases hx : x ∈ U
  · let F (d : ℕ) := ∑ D ∈ H.tiles d, if x ∈ D then
      screenBoxScore β X A (H.profile χ u v d D) q else 0
    have hs (d : ℕ) (hd : d ≤ J) (D : Finset (Site t w)) (hD : D ∈ H.tiles d)
        (hxD : x ∈ D) : F d = screenBoxScore β X A (H.profile χ u v d D) q := by
      unfold F
      rw [Finset.sum_eq_single D]
      · simp [hxD]
      · intro E hE hne
        have hn : x ∉ E := fun hxE =>
          Finset.disjoint_left.mp (H.disjoint d hd hE hD hne) hxE hxD
        simp [hn]
      · simp [hD]
    have hsum (d : ℕ) (hd : d ≤ J) (D : Finset (Site t w)) (hD : D ∈ H.tiles d)
        (hxD : x ∈ D) :
        (∑ e ∈ Finset.range (d+1), F e) =
          screenBoxScore β X A (screenProfileAt (screenProfile χ u v) (H.center d D)) q := by
      induction d generalizing D with
      | zero =>
        rw [Finset.sum_range_one]
        exact hs 0 hd D hD hxD
      | succ e ih =>
        rw [Finset.sum_range_succ, hs (e+1) hd D hD hxD,
          ih (by omega) _ (H.parent_mem e (by omega) D hD)
            (H.parent_subset e (by omega) D hD hxD)]
        change screenBoxScore β X A
          (screenProfileAt (screenProfile χ u v) (H.center e (H.parent e D))) q +
          screenBoxScore β X A
            (fun x => screenProfileAt (screenProfile χ u v) (H.center (e+1) D) x -
              screenProfileAt (screenProfile χ u v) (H.center e (H.parent e D)) x) q = _
        rw [score_sub]
        ring
    obtain ⟨D, ⟨hD, hxD⟩, _⟩ := H.unique_tile J le_rfl hx
    calc
      _ = _ := hsum J le_rfl D hD hxD
      _ = _ := by rw [H.bottom D hD x hxD, ite_eq_left hx]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro d hd
    apply Finset.sum_eq_zero
    intro D hD
    exact ite_eq_right fun h => hx (H.subset d (by simpa using hd) D hD h)

end TileHierarchy

/-- The annular logarithm is at least one for the permitted radii. -/
theorem log_ge_one {u v : ℝ} (hu : 0 < u) (hv : Real.exp 1 * u ≤ v) :
    1 ≤ screenProfileLog u v := by
  unfold screenProfileLog
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hu).2 hv)

end
end SigmaModel.ScreenCommOne
