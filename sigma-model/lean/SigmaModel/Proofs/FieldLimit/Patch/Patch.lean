module

public import SigmaModel.Proofs.FieldLimit.Scale.Ancestor
public import SigmaModel.Proofs.FieldLimit.Patch.Geometry
public import SigmaModel.Proofs.FieldLimit.Patch.Margins
public import SigmaModel.Proofs.Point.Square.Square
public import SigmaModel.Proofs.Mass.LocalPeriod.Dyadic
public import SigmaModel.Proofs.Loc.Score.Scales

/-! FieldPatch, L7906–L7908: the ancestor, the common margin and the comparison period. -/

public section

namespace SigmaModel.FieldPatch

open Real Filter

private theorem loss_threshold {L : ℕ} (hL : 4 ≤ L) {C : ℝ} (hC : 0 < C) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ B ≥ T, ∀ m : ℝ, 1 ≤ m → m ≤ L * B →
      C * log (2 * m) ≤ B / 2 := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le 1 (a := 1) (ε := (4 * C)⁻¹)
      one_pos (by positivity))
  let T := max 2 (max U (4 * C * log (2 * L)))
  refine ⟨T, le_max_left .., ?_⟩
  intro B hB m hm hmB
  have hB2 : 2 ≤ B := (le_max_left .. : 2 ≤ T).trans hB
  have hLpos : 0 < (L : ℝ) := by positivity
  have hU' := hU B ((le_max_left U _).trans ((le_max_right _ _).trans hB))
  rw [rpow_one, rpow_one] at hU'
  have hlogB : C * log B ≤ B / 4 := by
    rw [← div_eq_inv_mul] at hU'
    have h := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hU'
    linarith
  have hconst : 4 * C * log (2 * L) ≤ B :=
    (le_max_right U _).trans ((le_max_right _ _).trans hB)
  have hlog := log_le_log (show 0 < 2 * m by positivity)
    (mul_le_mul_of_nonneg_left hmB (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_assoc, log_mul (by positivity) (by linarith : B ≠ 0)] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog hC.le
  linarith

private theorem period_bounds {L J R P : ℕ} (hL : 4 ≤ L) (hdy : IsDyadic L)
    (hPd : IsDyadic P) (hlo : (R : ℝ) / sqrt 2 ≤ P)
    (hsize : (L : ℝ) ^ J ≤ (R : ℝ) / 16) :
    L ^ J ∣ P ∧ 4 * (L ^ J + 2) ≤ R := by
  have hsizeR : 16 * L ^ J ≤ R := by
    exact_mod_cast (show 16 * (L : ℝ) ^ J ≤ R by linarith)
  have hpow : 0 < L ^ J := by positivity
  have hs : sqrt (2 : ℝ) ≤ 2 := by
    rw [sqrt_le_iff]
    norm_num
  have hs' : 0 < sqrt (2 : ℝ) := by positivity
  have hRP : (R : ℝ) ≤ 2 * P :=
    ((div_le_iff₀ hs').mp hlo).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg P))
  have hsizeP : L ^ J ≤ P := by
    exact_mod_cast (show (L : ℝ) ^ J ≤ P by linarith)
  have hJdy : IsDyadic (L ^ J) := by
    obtain ⟨d, rfl⟩ := hdy
    exact ⟨d * J, by rw [pow_mul]⟩
  exact ⟨MassLocalPeriod.dyadic_dvd hJdy hPd hsizeP, by omega⟩

end SigmaModel.FieldPatch

namespace SigmaModel

open Real FieldPatch

theorem FieldPatch.proof : FieldPatch.Stmt := by
  intro n L hn hL hdy H a Pper hH ha hPper
  have hL2 : 2 ≤ L := by omega
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hl := log_pos hL'
  obtain ⟨C, A, hC, _, ancestor⟩ := FieldAncestor.proof n L hn hL hdy H hH
  obtain ⟨_, _, scale⟩ := FieldScale.proof n hn
  obtain ⟨S, _, point⟩ := PointSquare.proof n L hn hL2 H a Pper hH ha (by linarith)
  obtain ⟨T, _, loss⟩ := loss_threshold hL hC
  let M := max 1 (max S (2 * stiffGamma n L * Pper / log L))
  let B₀ := max H (max A (max T (2 * M)))
  refine ⟨B₀, le_max_left .., ?_⟩
  intro β r B hB hrem R hR hRa
  have hBH : H ≤ B := (le_max_left .. : H ≤ B₀).trans hB
  have hβ : H ≤ β := hBH.trans (hrem.le hn)
  have hB1 : 1 ≤ B := by linarith
  have hBA : A ≤ B := (le_max_left A _).trans ((le_max_right _ _).trans hB)
  have hBT : T ≤ B :=
    (le_max_left T _).trans ((le_max_right A _).trans ((le_max_right _ _).trans hB))
  have hBM : M ≤ B / 2 := by
    have h := (le_max_right T _).trans
      ((le_max_right A _).trans ((le_max_right H _).trans hB))
    linarith
  obtain ⟨P, hP, hPd, hlo, hhi⟩ := MassLocalPeriod.nearby_dyadic hR
  refine ⟨P, hP, hPd, hlo, hhi, ?_⟩
  let k := fieldLevel L r B
  let m := fieldSide L r B
  let j := k + ⌈log (100 * m ^ 2) / log L⌉₊
  have hkj : k ≤ j := Nat.le_add_right ..
  obtain ⟨hjN, hsize, b, bj, hb, hbj, hdiff, _⟩ := ancestor β r B hBA hrem
  obtain ⟨_, hmmin, hmhi, b₁, hb₁, _, hBb₁, _, _⟩ := scale L hL2 H hH β r B hBH hrem
  have hm₀ : 1 ≤ fieldMin r B :=
    le_min hrem.1 (one_le_rpow hB1 (by norm_num))
  have hm : 1 ≤ m := hm₀.trans hmmin
  have hmB : m ≤ L * B :=
    hmhi.le.trans (mul_le_mul_of_nonneg_left
      ((min_le_right ..).trans (by
        simpa only [rpow_one] using
          rpow_le_rpow_of_exponent_le hB1 (by norm_num : (1 / 6 : ℝ) ≤ 1))) (by positivity))
  have hBb : B ≤ b := (isRemaining_unique hn hb₁ hb) ▸ hBb₁
  have hhalf : B / 2 ≤ bj := by linarith [loss B hBT m hm hmB]
  have hMj := hBM.trans hhalf
  have hbj1 : 1 ≤ bj := (le_max_left .. : 1 ≤ M).trans hMj
  have hSj : S ≤ bj := (le_max_left S _).trans ((le_max_right _ _).trans hMj)
  have hlarge : 2 * stiffGamma n L * Pper ≤ bj * log L :=
    (div_le_iff₀ hl).mp ((le_max_right S _).trans ((le_max_right _ _).trans hMj))
  obtain ⟨hjJ, hJN, hmar, houter, bJ, hbJ, hbJlo⟩ := point β hβ j hjN bj hbj hSj
  let J := pointTop L j Pper bj
  have houterR : (L : ℝ) ^ J ≤ (R : ℝ) / 16 := houter.trans (by linarith)
  obtain ⟨hdvd, hbox⟩ := period_bounds hL hdy hPd hlo houterR
  have he : (L : ℝ) ^ J = (L : ℝ) ^ j * (L : ℝ) ^ (J - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjJ.le]
  change (L : ℝ) ^ j * bj ^ (Pper + 2) ≤ (L : ℝ) ^ J at hmar
  rw [he] at hmar
  have hmargin : LocMarginAt L (gridTop n L H β) j J P P bj Pper :=
    ⟨hjJ, hJN, hdvd, hdvd, (rpow_le_rpow_of_exponent_le hbj1 (by linarith :
      Pper ≤ Pper + 2)).trans (le_of_mul_le_mul_left hmar (by positivity))⟩
  obtain ⟨a₀, o, hinner, hmiddle⟩ := place_cells hL hdy hkj hjJ hm hsize
  refine ⟨J, a₀, o, hjJ, hJN, ?_, ⟨bJ, hbJ, by linarith⟩, hdvd, hbox, hinner, hmiddle⟩
  intro i hij x hx
  exact marginAt_down hn hL2 hx hbj hij hbj1 (by linarith) hlarge hmargin

end SigmaModel
