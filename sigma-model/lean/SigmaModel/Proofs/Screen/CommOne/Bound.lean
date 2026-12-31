module

public import SigmaModel.Statements.Screen.Decrease
public import SigmaModel.Proofs.Screen.CommOne.InverseSum
public import SigmaModel.Proofs.Screen.CommOne.Expansion
public import SigmaModel.Proofs.Screen.CommOne.Summation

/-!
# ScreenCommOneBound
The retained score estimate at L6044–L6049, using the score-pair bound at L5909–L5913.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc ScreenCommOne

namespace ScreenCommOne

private theorem level_area_bound {t w L J : ℕ} {a : Site t w}
    {X U : Finset (Site t w)} (H : TileHierarchy X a L J U)
    (hUX : U ⊆ X) (hL : 2 ≤ L) {u v : ℝ} (hu : (L : ℝ) ^ J ≤ u)
    (ha : 1 ≤ screenProfileLog u v) (d : ℕ) (hd : d ≤ J) :
    (∑ D ∈ H.tiles d, (D.card : ℝ) * H.quality u v d D) ≤
      X.card * (4 * (L : ℝ) ^ 2 / (((L : ℝ) ^ d) ^ 2 * screenProfileLog u v)) := by
  have ha' : 0 < screenProfileLog u v := by linarith
  let G := 4 * (L : ℝ) ^ 2 / (((L : ℝ) ^ d) ^ 2 * screenProfileLog u v)
  calc
    _ ≤ ∑ D ∈ H.tiles d, (D.card : ℝ) * G :=
      Finset.sum_le_sum fun D hD => mul_le_mul_of_nonneg_left
        (H.quality_bound hL hu ha d hd D hD) (by positivity)
    _ = U.card * G := by rw [← Finset.sum_mul, H.sum_card d hd]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hUX)
      (by dsimp [G]; positivity)

private theorem coefficient_bound {n : ℕ} (A : Fin n × Fin n) (hA : A ∈ planes n)
    (z : (Fin n × Fin n) × (Fin n × Fin n)) (hz : z ∈ planes n ×ˢ planes n) :
    ‖(coefficient A z : ℂ)‖ ^ 2 ≤
      1 + ∑ a ∈ planes n, ∑ c ∈ planes n ×ˢ planes n, coefficient a c ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h₁ : coefficient A z ^ 2 ≤
      ∑ c ∈ planes n ×ˢ planes n, coefficient A c ^ 2 :=
    Finset.single_le_sum (fun c _ => sq_nonneg (coefficient A c)) hz
  have h₂ : (∑ c ∈ planes n ×ˢ planes n, coefficient A c ^ 2) ≤
      ∑ a ∈ planes n, ∑ c ∈ planes n ×ˢ planes n, coefficient a c ^ 2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun c _ =>
      sq_nonneg (coefficient a c)) hA
  linarith

end ScreenCommOne

theorem ScreenCommOneBound.proof_of (pairScore : ScreenPairScore.Stmt) :
    ScreenCommOneBound.Stmt := by
  classical
  intro n L hn hL K χ hK hχ
  obtain ⟨Cp, hCp, hPair⟩ := pairScore n L hn hL K χ hK hχ
  obtain ⟨Clog, hClog, hlog⟩ := log_weights_le hL
  let P := planes n ×ˢ planes n
  let Cc := 1 + ∑ a ∈ planes n, ∑ z ∈ P, coefficient a z ^ 2
  have hCc : 0 < Cc := by
    dsimp [Cc]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let C := 1 + 2 * (P.card : ℝ) ^ 2 * Cc * Cp * (4 * (L : ℝ) ^ 2) * Clog
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro β B J hData t w k hJk hbox a A hA X r₀ u v hv μ _ hμ M hM f T V
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hData.1
  have hL0 : 0 < L := by omega
  have hr : 0 < r₀ := pow_pos hL0 J
  have hu : (L : ℝ) ^ J ≤ u := by
    have hr' : 0 ≤ (L : ℝ) ^ J := by positivity
    change (L : ℝ) ^ J ≤ screenProfileInner ((L ^ J : ℕ) : ℝ) (1/100)
    rw [screenProfileInner, Nat.cast_pow]
    linarith
  have hu' : 0 < u := (pow_pos (by positivity : 0 < (L : ℝ)) J).trans_le hu
  have ha := log_ge_one hu' hv
  have ha' : 0 < screenProfileLog u v := by linarith
  let U := T.biUnion id
  have hT : T ⊆ screenTiles X a r₀ := Finset.filter_subset _ _
  obtain ⟨hUX, hU⟩ := ScreenAmplitude.selected_union hbox hr (pow_dvd_pow L hJk) hT
  have hmargin (y : Site t w) (hy : y ∈ U) (x : Site t w) (hx : x ∉ X) :
      4 * v + 10 ≤ siteDist y x := by
    obtain ⟨D, hD, hyD⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hD).2 y hyD x hx
  obtain ⟨H⟩ := hierarchy_exists hL hJk hbox a U hUX hU
  let S := P ×ˢ Finset.range (J+1)
  let W (z : ((Fin n × Fin n) × (Fin n × Fin n)) × ℕ) :=
    scoreField β X (planeGen z.1.1.1 z.1.1.2) (planeGen z.1.2.1 z.1.2.2)
      (H.tiles z.2) (H.profile χ u v z.2)
  let c (z : (Fin n × Fin n) × (Fin n × Fin n)) := (coefficient A z : ℂ)
  let weight (d : ℕ) := ((L : ℝ) ^ d)⁻¹
  let F z := ∫ η, screenBoxInverse β r₀ X (W z) η ∂μ
  let N := Cp * M.toReal * X.card * (4 * (L : ℝ) ^ 2) /
    (β * screenProfileLog u v)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hlevel (z : (Fin n × Fin n) × (Fin n × Fin n)) (hz : z ∈ P)
      (d : ℕ) (hd : d ≤ J) :
      F (z,d) ≤ N * screenLog r₀ ((L : ℝ) ^ (J-d)) ^ 2 / ((L : ℝ) ^ d) ^ 2 := by
    have hz' := Finset.mem_product.mp hz
    have h := hPair β B J hData t w k (J-d) hJk (Nat.sub_le _ _) hbox a
      z.1 z.2 hz'.1 hz'.2 v hv (H.tiles d) (H.center d) (H.profile χ u v d)
      (H.quality u v d) (H.valid d hd)
      (fun D hD => ⟨H.center_mem d hd D hD, H.profile_compatible hL χ u v hmargin d hd D hD⟩)
      μ hμ hM
    change F (z,d) ≤ Cp * M.toReal *
      screenLog r₀ (((L ^ (J-d) : ℕ) : ℝ)) ^ 2 / β *
        ∑ D ∈ H.tiles d, (D.card : ℝ) * H.quality u v d D at h
    simp only [Nat.cast_pow] at h
    refine h.trans ((mul_le_mul_of_nonneg_left
      (level_area_bound H hUX hL hu ha d hd) (by positivity)).trans_eq ?_)
    dsimp only [N]
    simp only [X, r₀, Nat.cast_pow]
    field_simp
  have heq : (fun q I => ∑ z ∈ S, c z.1 * W z q I) = V := by
    funext q I
    exact comm_score_expansion H hn A hA β χ u v q I
  have hW (z) (I) : Continuous fun q => W z q I := continuous_scoreField _ _ _ _ _ _ _
  rw [← heq]
  calc
    _ ≤ (∑ z ∈ S, weight z.2) * ∑ z ∈ S, (‖c z.1‖ ^ 2 / weight z.2) * F z :=
      inverse_sum_le (by omega : 2 ≤ n) β r₀ hβ (by exact_mod_cast hr) X μ S W hW
        (fun z => c z.1) (fun z => weight z.2) (fun _ _ => by dsimp [weight]; positivity)
    _ ≤ 2 * (P.card : ℝ) ^ 2 * Cc * N * Clog :=
      sum_product_bounds P hL (fun z => ‖c z‖ ^ 2) F N Cc Clog hN hCc.le hClog.le
        (fun z hz => ⟨sq_nonneg _, coefficient_bound A hA z hz⟩) hlevel (hlog J)
    _ ≤ _ := by
      dsimp only [C, N]
      have hp : 0 ≤ M.toReal * (X.card : ℝ) / (β * screenProfileLog u v) := by positivity
      calc
        _ = (2 * (P.card : ℝ) ^ 2 * Cc * Cp * (4 * (L : ℝ) ^ 2) * Clog) *
            (M.toReal * X.card / (β * screenProfileLog u v)) := by ring
        _ ≤ (1 + 2 * (P.card : ℝ) ^ 2 * Cc * Cp * (4 * (L : ℝ) ^ 2) * Clog) *
            (M.toReal * X.card / (β * screenProfileLog u v)) :=
          mul_le_mul_of_nonneg_right (by linarith) hp
        _ = _ := by ring

end SigmaModel
