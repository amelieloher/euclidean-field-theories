module

public import SigmaModel.Proofs.Point.Square.Square
public import SigmaModel.Proofs.Mass.MeanChord.Admitted
public import SigmaModel.Proofs.Mass.LocalPeriod.Dyadic

/-! Comparison tower admission for PointPredict and PointPredictionMean, L7602–L7609,
L7629 and L7684. Use a second margin at the end of the comparison square. -/

public section

namespace SigmaModel.PointPredictAux

open Real

theorem margin_of_square {L N j J R : ℕ} {B Pper : ℝ}
    (hL : 2 ≤ L) (hB : 1 ≤ B) (hj : j < J) (hJ : J ≤ N)
    (hsize : (L : ℝ) ^ j * B ^ (Pper + 2) ≤ (L : ℝ) ^ J)
    (hdvd : L ^ J ∣ R) : LocMarginAt L N j J R R B Pper := by
  have he : (L : ℝ) ^ J = (L : ℝ) ^ j * (L : ℝ) ^ (J - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj.le]
  rw [he] at hsize
  exact ⟨hj, hJ, hdvd, hdvd,
    (rpow_le_rpow_of_exponent_le hB (by linarith : Pper ≤ Pper + 2)).trans
      (le_of_mul_le_mul_left hsize (by positivity))⟩

theorem dyadic_pow {L : ℕ} (hL : IsDyadic L) (j : ℕ) : IsDyadic (L ^ j) := by
  obtain ⟨k, rfl⟩ := hL
  exact ⟨k * j, by rw [pow_mul]⟩

theorem near_side {R P m : ℕ} (hP : IsDyadic P) (hm : IsDyadic m)
    (hsize : (m : ℝ) ≤ R / 16) (hlo : (R : ℝ) / sqrt 2 ≤ P) :
    m ∣ P ∧ 4 * (m + 2) ≤ R := by
  have hs : sqrt (2 : ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
  have hRP := ((div_le_iff₀ (by positivity : 0 < sqrt (2 : ℝ))).mp hlo).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg P))
  have hmp : m ≤ P := by exact_mod_cast (show (m : ℝ) ≤ P by linarith)
  have hmr : 16 * m ≤ R := by exact_mod_cast (show 16 * (m : ℝ) ≤ R by linarith)
  have hmpos : 0 < m := by obtain ⟨k, rfl⟩ := hm; positivity
  exact ⟨MassLocalPeriod.dyadic_dvd hm hP hmp, by omega⟩

/-- A comparison side near any eligible microscopic period admits the entire
longer prediction tower, and the tower has the required margin at j. -/
theorem comparison_scales {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 4 ≤ L)
    (hdy : IsDyadic L) {H a A P D M₀ Pper : ℝ} (hH : 2 ≤ H) (ha : 0 < a)
    (hM : 0 ≤ M₀) (hP : 0 < Pper) :
    ∃ T : ℝ, 1 < T ∧ ∀ (β : ℝ) (b B : ℕ → ℝ),
      H ≤ β →
      (∀ k ≤ gridTop n L H β,
        IsRemaining n β ((L : ℝ) ^ k) (B k) ∧ |b k - B k| ≤ M₀) →
      ∀ (j : ℕ), j ≤ gridTop n L H β → T ≤ B j →
      let J := pointTop L j Pper (B j)
      j < J ∧ J ≤ gridTop n L H β ∧
      (L : ℝ) ^ j * (B j) ^ (Pper + 2) ≤ (L : ℝ) ^ J ∧
      ∀ R : ℕ, 3 ≤ R → a * rBeta n β ≤ R →
        ∃ t : ℕ, 0 < t ∧
          let Q := towerSide L t J 0
          3 ≤ Q ∧ IsDyadic Q ∧ (R : ℝ) / sqrt 2 ≤ Q ∧ (Q : ℝ) ≤ sqrt 2 * R ∧
          4 * (L ^ J + 2) ≤ R ∧
          ∀ k ≤ J, A * (StepScales.mk L H P D (gridTop n L H β) : StepScales n).M k
            ≤ (L : ℝ) ^ (J - k) * t := by
  obtain ⟨T₀, hT₀, hsquare⟩ := PointSquare.proof n L hn (by omega) H a Pper hH ha hP
  obtain ⟨T₁, hT₁, hsquare'⟩ := PointSquare.proof n L hn (by omega) H a 5 hH ha (by norm_num)
  obtain ⟨T₂, hT₂, hext⟩ := LocPrefixExtension.proof n L hn (by omega)
    (max A 3) (le_max_right ..) P D M₀ H hM hH 1 1 one_pos one_pos 5 (by norm_num)
  let T := max T₀ (2 * max T₁ T₂)
  refine ⟨T, hT₀.trans_le (le_max_left ..), ?_⟩
  intro β b B hβ hsc j hj hT J
  obtain ⟨hjJ, hJN, hsize, houter, B', hB', hhalf⟩ :=
    hsquare β hβ j hj (B j) (hsc j hj).1 ((le_max_left ..).trans hT)
  have he := isRemaining_unique hn hB' (hsc J hJN).1
  rw [he] at hhalf
  have hTB : max T₁ T₂ ≤ B J := by
    have h := (le_max_right T₀ _).trans hT
    linarith
  obtain ⟨hJJ', hJ'N, hsize', houter', -⟩ :=
    hsquare' β hβ J hJN (B J) (hsc J hJN).1 ((le_max_left ..).trans hTB)
  let J' := pointTop L J 5 (B J)
  refine ⟨hjJ, hJN, hsize, ?_⟩
  intro R hR hRa
  obtain ⟨Q, hQ, hQdy, hlo, hhi⟩ := MassLocalPeriod.nearby_dyadic hR
  have hsR : (L : ℝ) ^ J ≤ R / 16 := houter.trans (by linarith)
  have hsR' : (L : ℝ) ^ J' ≤ R / 16 := houter'.trans (by linarith)
  obtain ⟨hdvd, hfit⟩ := near_side hQdy (dyadic_pow hdy J)
    (by exact_mod_cast hsR : ((L ^ J : ℕ) : ℝ) ≤ R / 16) hlo
  obtain ⟨hdvd', _⟩ := near_side hQdy (dyadic_pow hdy J')
    (by exact_mod_cast hsR' : ((L ^ J' : ℕ) : ℝ) ≤ R / 16) hlo
  have hmar := margin_of_square (by omega : 2 ≤ L)
    (by linarith [hT₁.trans_le ((le_max_left ..).trans hTB)]) hJJ' hJ'N hsize' hdvd'
  obtain ⟨u, hu, hlag, hbounds⟩ := hext β hβ B b hsc J J' Q Q hQ hQ
    ((le_max_right ..).trans hTB) hmar
  have hJu : J ≤ u := by have := hlag J le_rfl; omega
  obtain ⟨t, ht, hQt, htower⟩ := MassMeanChord.tower_admission
    (s := (⟨L, H, P, D, gridTop n L H β⟩ : StepScales n)) (A := max A 3)
    (by omega : 0 < Q) hJu hu hdvd' (fun k hk => (hbounds k hk).2.2.2.1)
  refine ⟨t, ht, ?_⟩
  rw [← hQt]
  refine ⟨hQ, hQdy, hlo, hhi, hfit, fun k hk => ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left A 3) (Nat.cast_nonneg _)).trans
    (htower k hk)

end SigmaModel.PointPredictAux
