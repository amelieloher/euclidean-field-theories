module

public import KPZ.Proofs.Sec10.Localisation.Dyadic
public import KPZ.Proofs.Sec10.Localisation.DiskCover
import KPZ.Proofs.Sec10.Localisation.StationaryFree

/-! Summing the probabilities of the excluded dyadic jumps in
Step 3 of the proof of Proposition 10.5. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

/-- The fluctuation scale comparison gives the square-root decay of the
observation radii down the mesh. -/
public theorem mesh_radius {A : ℝ → ℝ} {t T G : ℝ} (ht : 0 < t) (htT : t ≤ T) (hG : 1 ≤ G)
    (hA : ∀ s, 1 ≤ A s) (hcomp : ∀ s, 2 ≤ s → s ≤ T → A s ≤ G * A T)
    (j : ℕ) (hj : 2 ≤ meshLength t j) :
    Real.sqrt (meshLength t j * A (meshLength t j)) ≤
      G * (5 / 7 : ℝ) ^ j * Real.sqrt (T * A T) := by
  let s := meshLength t j
  have hs : 0 ≤ s := (meshLength_pos ht j).le
  have hT : 0 ≤ T := ht.le.trans htT
  have hAs : 0 ≤ A s := zero_le_one.trans (hA s)
  have hAT : 0 ≤ A T := zero_le_one.trans (hA T)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hst : s ≤ t := div_le_self ht.le (one_le_pow₀ (by norm_num))
  have hs' : s ≤ (5 / 7 : ℝ) ^ (2 * j) * T := by
    have hbase : (1 / 2 : ℝ) ≤ (5 / 7 : ℝ) ^ 2 := by norm_num
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hbase j
    rw [← pow_mul] at hpow
    calc
      s = (1 / 2 : ℝ) ^ j * t := by
        change t / (2 : ℝ) ^ j = _
        rw [one_div, inv_pow, inv_mul_eq_div]
      _ ≤ _ := mul_le_mul hpow htT ht.le (by positivity)
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hs hAs), Real.sq_sqrt (mul_nonneg hT hAT),
    ← pow_mul, mul_comm j 2]
  calc
    _ ≤ ((5 / 7 : ℝ) ^ (2 * j) * T) * (G * A T) :=
      mul_le_mul hs' (hcomp s hj (hst.trans htT)) hAs (by positivity)
    _ = G * ((5 / 7 : ℝ) ^ (2 * j) * (T * A T)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hG hG₀])
        (by positivity)

private theorem disk_mesh_exponent {G R r M p : ℝ} (hG : 1 ≤ G) (hR : 0 < R)
    (hr : 0 < r) (hM : 1 ≤ M) (hp : 1 ≤ p) (j : ℕ)
    (hratio : r ≤ G * (5 / 7 : ℝ) ^ j * R) :
    let D := meshStep (M * R) j / r
    (5 * (2 * (M * R / r) + 1)) ^ 2 * D ^ (-(p + 12)) ≤
      ((5 * (2 + G) * 32) ^ 2 * (32 * G) ^ (p + 10)) * M ^ (-p) * (1 / 4 : ℝ) ^ j := by
  intro D
  have hM₀ := zero_lt_one.trans_le hM
  have hG₀ := zero_lt_one.trans_le hG
  have hD : 0 < D := by dsimp only [D, meshStep]; positivity
  have hrR : r ≤ G * R := by
    have hh := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num : (5 / 7 : ℝ) ≤ 1) (n := j)
    exact hratio.trans (by nlinarith only [mul_le_mul_of_nonneg_left hh hG₀.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hG₀.le) hR.le])
  have hGdiv : 1 ≤ G * (M * R / r) := by
    rw [← mul_div_assoc, one_le_div hr]
    calc
      _ ≤ G * R := hrR
      _ ≤ G * (M * R) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR.le hM) hG₀.le
  have hTd : M * R / r = 32 * (8 / 7 : ℝ) ^ j * D := by
    dsimp only [D, meshStep]
    have hn : (7 / 8 : ℝ) ≠ 0 := by norm_num
    rw [show (8 / 7 : ℝ) ^ j = ((7 / 8 : ℝ) ^ j)⁻¹ by
      rw [← inv_pow]; norm_num]
    field_simp [hr.ne', pow_ne_zero _ hn]
  have hcover : 5 * (2 * (M * R / r) + 1) ≤ 5 * (2 + G) * 32 * (8 / 7 : ℝ) ^ j * D := by
    rw [show 5 * (2 + G) * 32 * (8 / 7 : ℝ) ^ j * D =
      5 * (2 + G) * (32 * (8 / 7 : ℝ) ^ j * D) by ring, ← hTd]
    nlinarith only [hGdiv]
  have hlow : M / (32 * G) * (6 / 5 : ℝ) ^ j ≤ D := by
    have hg : (6 / 5 : ℝ) ^ j * (5 / 7 : ℝ) ^ j ≤ (7 / 8 : ℝ) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    change _ ≤ (M * R / 32 * (7 / 8 : ℝ) ^ j) / r
    apply (le_div_iff₀ hr).2
    calc
      _ ≤ M / (32 * G) * (6 / 5 : ℝ) ^ j * (G * (5 / 7 : ℝ) ^ j * R) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (M * R / 32) * ((6 / 5 : ℝ) ^ j * (5 / 7 : ℝ) ^ j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  let e := -(p + 10)
  have he : e < 0 := by dsimp only [e]; linarith
  have hpower : D ^ e ≤ (32 * G) ^ (p + 10) * M ^ (-p) * ((6 / 5 : ℝ) ^ e) ^ j := by
    have hh := Real.rpow_le_rpow_of_nonpos (show 0 < M / (32 * G) * (6 / 5 : ℝ) ^ j by positivity)
      hlow he.le
    have hbase : (((6 / 5 : ℝ) ^ j) : ℝ) ^ e = ((6 / 5 : ℝ) ^ e) ^ j := by
      rw [← Real.rpow_natCast (6 / 5 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6 / 5),
        mul_comm (j : ℝ) e, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6 / 5), Real.rpow_natCast]
    have hL : (32 * G) ^ e = ((32 * G) ^ (p + 10))⁻¹ :=
      Real.rpow_neg (by positivity) _
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hM₀.le (by positivity),
      hbase, hL, div_inv_eq_mul, mul_comm (M ^ e)] at hh
    refine hh.trans ?_
    have hMpow : M ^ e ≤ M ^ (-p) := Real.rpow_le_rpow_of_exponent_le hM (by dsimp only [e]; linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMpow (by positivity)) (by positivity)
  have hgeom : (8 / 7 : ℝ) ^ 2 * (6 / 5 : ℝ) ^ e ≤ 1 / 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6 / 5)
      (show e ≤ -(10 : ℝ) by dsimp only [e]; linarith)
    rw [show (6 / 5 : ℝ) ^ (-(10 : ℝ)) = (((6 / 5 : ℝ) ^ (10 : ℕ)))⁻¹ by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6 / 5)]
      norm_cast] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by norm_num)
  have hDe : D ^ 2 * D ^ (-(p + 12)) = D ^ e := by
    rw [← Real.rpow_two D, ← Real.rpow_add hD]
    congr 1
    dsimp only [e]
    ring
  have hDj : (((8 / 7 : ℝ) ^ j) : ℝ) ^ 2 = ((8 / 7 : ℝ) ^ 2) ^ j := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
  calc
    _ ≤ (5 * (2 + G) * 32 * (8 / 7 : ℝ) ^ j * D) ^ 2 * D ^ (-(p + 12)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcover 2) (by positivity)
    _ = (5 * (2 + G) * 32) ^ 2 * ((8 / 7 : ℝ) ^ 2) ^ j * D ^ e := by
      rw [mul_pow, mul_pow (5 * (2 + G) * 32), hDj, mul_assoc (_ * _) (D ^ 2), hDe]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hpower (by positivity)).trans ?_
      calc
        _ = ((5 * (2 + G) * 32) ^ 2 * (32 * G) ^ (p + 10)) * M ^ (-p) *
            (((8 / 7 : ℝ) ^ 2) * (6 / 5 : ℝ) ^ e) ^ j := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hgeom _) (by positivity)

/-- The single-edge probabilities with later endpoints in small disks
sum to a geometric bound at any given dyadic level. -/
public theorem mesh_jump_tail {Ω : Type} [MeasurableSpace Ω] {L : Measure (Ω × Path)}
    {t r R M p G C : ℝ} (hr : 0 < r) (hR : 0 < R) (hM : 1 ≤ M) (hp : 1 ≤ p)
    (hG : 1 ≤ G) (hC : 0 ≤ C) (y : Plane) (j i : ℕ)
    (hsize : r ≤ G * (5 / 7 : ℝ) ^ j * R)
    (htail : ∀ z : Plane,
      L {w | meshStep (M * R) j < ‖w.2 (meshTime t j i) - w.2 (meshTime t j (i + 1))‖ ∧
        ‖w.2 (meshTime t j (i + 1)) - z‖ ≤ r} ≤
          ENNReal.ofReal (C * (meshStep (M * R) j / r) ^ (-(p + 12)))) :
    L (Prod.snd ⁻¹' meshJump t (M * R) y j i) ≤
      ENNReal.ofReal ((C * ((5 * (2 + G) * 32) ^ 2 * (32 * G) ^ (p + 10))) *
        M ^ (-p) * (1 / 4 : ℝ) ^ j) := by
  obtain ⟨S, c, hcard, hcover⟩ := disk_cover (show 0 ≤ M * R by positivity) hr y
  let D := meshStep (M * R) j / r
  let E (k : S) : Set (Ω × Path) :=
    {w | meshStep (M * R) j < ‖w.2 (meshTime t j i) - w.2 (meshTime t j (i + 1))‖ ∧
        ‖w.2 (meshTime t j (i + 1)) - c k‖ ≤ r}
  have hsub : Prod.snd ⁻¹' meshJump t (M * R) y j i ⊆ ⋃ k, E k := by
    rintro w ⟨h₁, h₂⟩
    obtain ⟨k, hk, h⟩ := hcover _ h₂
    exact mem_iUnion.2 ⟨⟨k, hk⟩, h₁, h⟩
  refine ((measure_mono hsub).trans (measure_iUnion_le E)).trans ?_
  calc
    _ ≤ ∑' k : S, ENNReal.ofReal (C * D ^ (-(p + 12))) :=
      ENNReal.tsum_le_tsum (fun k => htail (c k))
    _ = ENNReal.ofReal (S.card * (C * D ^ (-(p + 12)))) := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ C * ((5 * (2 * (M * R / r) + 1)) ^ 2 * D ^ (-(p + 12))) := by
          rw [← mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by dsimp only [D, meshStep]; positivity) _)) hC
        _ ≤ _ := by
          rw [mul_assoc C, mul_assoc C]
          exact mul_le_mul_of_nonneg_left (disk_mesh_exponent hG hR hr hM hp j hsize) hC

/-- Union bound for a finite collection of events with a common bound. -/
public theorem measure_finite_union {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (L : Measure Ω) (E : ι → Set Ω) {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ i, L (E i) ≤ ENNReal.ofReal C) :
    L (⋃ i, E i) ≤ ENNReal.ofReal (Fintype.card ι * C) := by
  refine ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum h)).trans_eq ?_
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Summing the dyadic jump probabilities over all intervals and levels. -/
public theorem measure_mesh_jumps {Ω : Type} [MeasurableSpace Ω] {L : Measure (Ω × Path)}
    {t R C : ℝ} (hC : 0 ≤ C) (y : Plane) (J : ℕ)
    (h : ∀ (j : Fin (J + 1)) (i : Fin (2 ^ j.val)),
      L (Prod.snd ⁻¹' meshJump t R y j.val i.val) ≤ ENNReal.ofReal (C * (1 / 4 : ℝ) ^ j.val)) :
    L (Prod.snd ⁻¹' (⋃ j : Fin (J + 1), ⋃ i : Fin (2 ^ j.val), meshJump t R y j.val i.val)) ≤
      ENNReal.ofReal (2 * C) := by
  simp only [preimage_iUnion]
  refine (measure_iUnion_le _).trans ?_
  have hlevel (j : Fin (J + 1)) :
      L (⋃ i : Fin (2 ^ j.val), Prod.snd ⁻¹' meshJump t R y j.val i.val) ≤
        ENNReal.ofReal (C * (1 / 2 : ℝ) ^ j.val) := by
    refine (measure_finite_union L _ (by positivity) (h j)).trans_eq ?_
    congr 1
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm, ← mul_pow]
    norm_num
  refine (ENNReal.tsum_le_tsum hlevel).trans ?_
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hh := mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (J + 1))
  apply ENNReal.ofReal_le_ofReal
  norm_num
  nlinarith only [hh]

/-- The factor from the number of final intervals is absorbed by the
Gaussian excursion tail. -/
public theorem last_piece_power {p C c M R t : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hc : 0 < c) (hM : 1 ≤ M) (ht : 2 ≤ t) (_hR : 0 < R) (hRt : t ≤ R ^ 2) :
    C * Real.exp (-(c * (M * R) ^ 2)) ≤
      (C * ((p + 2) / c) ^ (p + 2)) * M ^ (-p) / t := by
  have ht₀ : 0 < t := by linarith
  have hM₀ := zero_lt_one.trans_le hM
  have hscale : 1 ≤ M * Real.sqrt t :=
    one_le_mul_of_one_le_of_one_le hM ((Real.le_sqrt (by norm_num) ht₀.le).2 (by linarith))
  have hg := gaussian_power_bound hc hscale (show 0 < p + 2 by linarith)
  have he : c * (M * Real.sqrt t) ^ 2 ≤ c * (M * R) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht₀.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRt (sq_nonneg _)) hc.le
  refine (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg he)).trans hg) hC).trans ?_
  rw [Real.mul_rpow hM₀.le (Real.sqrt_nonneg _), ← mul_assoc, div_eq_mul_inv (C * ((p + 2) / c) ^ (p + 2) * M ^ (-p)) t]
  have hMp : M ^ (-(p + 2)) ≤ M ^ (-p) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have htp : (Real.sqrt t) ^ (-(p + 2)) ≤ t⁻¹ := by
    have hs : 1 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) ht₀.le).2 (by linarith)
    refine (Real.rpow_le_rpow_of_exponent_le hs (show -(p + 2) ≤ -2 by linarith)).trans_eq ?_
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt ht₀.le]
  rw [mul_assoc (C * ((p + 2) / c) ^ (p + 2))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hMp htp (by positivity) (by positivity)) (by positivity)

end KPZ.LocalisationProof
