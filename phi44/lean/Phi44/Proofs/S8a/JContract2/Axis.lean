module

public import Phi44.Proofs.S8a.JContract2.Spectral
import Phi44.Proofs.S8a.JContract2.Taylor
import Phi44.Proofs.S8a.Symbols.FilterBounds
import Phi44.Proofs.S8a.Symbols.Aliases
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit

/-!
# The contracted multiplier along the first coordinate

The central alias contributes to fourth order. Every other alias supplies
a factor of the axial momentum in its filter. These are the estimates in
line 1999, in a form that can be used in a real difference quotient.
-/

open Matrix Finset

namespace Phi44.Proofs.JContract2

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Momentum on the first coordinate axis. -/
@[expose] public def axis (s : ℝ) : Fin 4 → ℝ := fun i => if i = 0 then s else 0

/-- The squared Euclidean norm of an axial momentum. -/
private theorem axis_sq (s : ℝ) : (∑ i, axis s i ^ 2) = s^2 := by
  simp only [axis, apply_ite (· ^ (2 : ℕ)), zero_pow two_ne_zero, sum_ite_eq', mem_univ, ite_true]

private theorem axis_box (s : ℝ) (hs : 0 ≤ s) (hπ : s ≤ Real.pi) : axis s ∈ momentumBox := by
  intro i _
  by_cases hi : i = 0
  · simpa only [axis, hi, ite_true] using
      (show s ∈ Set.Icc (-Real.pi) Real.pi from ⟨by linarith only [hs, Real.pi_pos], hπ⟩)
  · simp only [axis, hi, ite_false, Set.mem_Icc]
    exact ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩

private theorem central_alias (a : ℕ) [NeZero a] (s : ℝ) :
    aliasMomentum a (axis s) 0 = axis (s / a) := by
  funext i
  simp only [aliasMomentum, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, axis]
  split_ifs <;> simp only [zero_div]

private theorem precision_le_near_axis (j : ℕ) {ν t s : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hs : 0 ≤ s) (hπ : s ≤ Real.pi) :
    (refSymbol b j ν t (axis s))⁻¹ ≤ 768 * (s^2 + t) := by
  let a := b ^ j
  let q := axis s
  let w := omegaSymbol (aliasMomentum a q 0)
  have ha : (0 : ℝ) < a := Nat.cast_pos.mpr (NeZero.pos _)
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hw : w ≤ (s / a)^2 := by
    change omegaSymbol (aliasMomentum a (axis s) 0) ≤ _
    rw [central_alias, ← axis_sq (s / a)]
    unfold omegaSymbol
    refine sum_le_sum fun i _ => ?_
    have h := one_sub_cos (axis (s / a) i)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))] at h
    linarith only [h]
  have hw₀ : 0 ≤ w := Symbols.omega_nonneg _
  have hB : 3 / 4 ≤ 1 - w / 64 := by linarith only [Symbols.omega_le_sixteen (aliasMomentum a q 0)]
  have hs2 : (a : ℝ)^2 * w ≤ s^2 := by
    refine (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq ?_
    field_simp
  have hnum := (mul_le_mul_of_nonneg_left hs2 hν').trans
    (mul_le_mul_of_nonneg_right hν.2 (sq_nonneg s))
  have hA : aliasA a ν t q 0 ≤ 3 * (s^2 + t) := by
    change ν * (a : ℝ)^2 * w / (1 - w / 64) + t ≤ _
    rw [mul_assoc]
    have h : ν * ((a : ℝ)^2 * w) / (1 - w / 64) ≤ 3 * s^2 := by
      apply (div_le_iff₀ (by linarith only [hB])).mpr
      nlinarith only [hnum, mul_le_mul_of_nonneg_left hB (show 0 ≤ 3 * s^2 by positivity)]
    linarith only [h, ht]
  have hAa (k : Fin 4 → Fin a) : 0 < aliasA a ν t q k := by
    unfold aliasA
    exact add_pos_of_nonneg_of_pos (div_nonneg
      (mul_nonneg (mul_nonneg hν' (sq_nonneg _)) (Symbols.omega_nonneg _))
      (Symbols.smoothing_pos _).le) ht
  have hfilter := Symbols.central_filter_sq_lower (s := a) (axis_box s hs hπ)
  have hτ : 0 ≤ tau b j := sum_nonneg fun _ _ => by positivity
  have hsmall : aliasF a q 0 ^ 2 / aliasA a ν t q 0 ≤ refSymbol b j ν t q :=
    (single_le_sum (f := fun k => aliasF a q k^2 / aliasA a ν t q k)
      (fun k _ => div_nonneg (sq_nonneg _) (hAa k).le) (mem_univ 0)).trans
      (le_add_of_nonneg_left hτ)
  have hpos := refZ4_cov_pos (b := b) j hν' ht q
  apply (inv_le_iff_one_le_mul₀ hpos).mpr
  have hlarge := (div_le_iff₀ (hAa 0)).mp hsmall
  have hh := mul_le_mul_of_nonneg_right hA hpos.le
  nlinarith only [hfilter, hlarge, hh]

private theorem sin_lower {x : ℝ} {a : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ Real.pi - a) :
    2 / Real.pi * a ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (Real.mul_le_sin (ha.trans hl) hx)
  · rw [← Real.sin_pi_sub]
    apply (mul_le_mul_of_nonneg_left (show a ≤ Real.pi - x by linarith only [hu]) (by positivity)).trans
    exact Real.mul_le_sin (by linarith only [hu, ha]) (by linarith only [lt_of_not_ge hx])

private theorem axis_factor_damp {s : ℝ} (hs : 0 ≤ s) (hπ : s ≤ Real.pi)
    (k : Fin 4 → Fin b) (i : Fin 4) (hk : k i ≠ 0) :
    |aliasFactor b (aliasMomentum b (axis s) k i)| ≤ s / 2 := by
  let q := axis s
  let p := aliasMomentum b q k i
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hki : (0 : ℕ) < (k i).val := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
  have hkl : (1 : ℝ) ≤ (k i : ℕ) := by exact_mod_cast hki
  have hku : ((k i : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast (k i).isLt
  have hq : 0 ≤ q i ∧ q i ≤ s := by
    dsimp only [q, axis]
    split_ifs
    · exact ⟨hs, le_rfl⟩
    · exact ⟨le_rfl, hs⟩
  have hl : Real.pi / (2 * b : ℝ) ≤ p / 2 := by
    change Real.pi / (2 * b : ℝ) ≤ (q i + 2 * Real.pi * (k i : ℕ)) / b / 2
    rw [div_div, mul_comm (b : ℝ) 2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hq.1, mul_le_mul_of_nonneg_left hkl (show 0 ≤ 2 * Real.pi by positivity), Real.pi_pos]
  have hu : p / 2 ≤ Real.pi - Real.pi / (2 * b : ℝ) := by
    change (q i + 2 * Real.pi * (k i : ℕ)) / b / 2 ≤ _
    rw [div_div, mul_comm (b : ℝ) 2]
    apply (div_le_iff₀ (by positivity : 0 < (2 * b : ℝ))).mpr
    rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 * b : ℝ) ≠ 0)]
    nlinarith only [hq.2, hπ, mul_le_mul_of_nonneg_left hku (show 0 ≤ 2 * Real.pi by positivity)]
  have hS := sin_lower (by positivity) hl hu
  have hden : 1 ≤ (b : ℝ) * Real.sin (p / 2) := by
    refine ((show (b : ℝ) * (2 / Real.pi * (Real.pi / (2 * b : ℝ))) = 1 by
      field_simp [Real.pi_pos.ne', hb.ne']).ge.trans ?_)
    exact mul_le_mul_of_nonneg_left hS hb.le
  have hsin : 0 < Real.sin (p / 2) := pos_of_mul_pos_right (zero_lt_one.trans_le hden) hb.le
  have hphase : (b : ℝ) * p / 2 = q i / 2 + ((k i : ℕ) : ℝ) * Real.pi := by
    dsimp [p, aliasMomentum]
    field_simp
  change |aliasFactor b p| ≤ _
  rw [aliasFactor, ite_eq_right hsin.ne', abs_div, abs_of_pos (mul_pos hb hsin), hphase,
    ← Int.cast_natCast, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, one_mul]
  apply (div_le_iff₀ (mul_pos hb hsin)).mpr
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_of_nonneg (div_nonneg hq.1 (by norm_num))]
  exact (div_le_div_of_nonneg_right hq.2 (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) hden)

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

private theorem alias_factor_le_one {s : ℕ} [NeZero s] (p : ℝ) :
    |aliasFactor s p| ≤ 1 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  rw [aliasFactor]
  split_ifs with h
  · have hc : |Real.cos (p / 2)| = 1 := by
      have hc := Real.sin_sq_add_cos_sq (p / 2)
      rw [h, zero_pow two_ne_zero, zero_add] at hc
      have hsq : |Real.cos (p / 2)| ^ 2 = 1 := (sq_abs _).trans hc
      nlinarith only [hsq, abs_nonneg (Real.cos (p / 2))]
    rw [abs_div, hc, div_one]
    exact Real.abs_cos_le_one _
  · rw [abs_div, abs_mul, abs_of_pos hs, div_le_iff₀ (mul_pos hs (abs_pos.mpr h)),
      show (s : ℝ) * p / 2 = (s : ℝ) * (p / 2) by ring, one_mul]
    exact abs_sin_nat_mul s (p / 2)

private theorem noncentral_filter {s : ℝ} (hs : 0 ≤ s) (hπ : s ≤ Real.pi)
    (k : Fin 4 → Fin b) (hk : k ≠ 0) : |aliasF b (axis s) k| ≤ s := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  unfold aliasF
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ i)]
  have he : (∏ j ∈ (univ : Finset (Fin 4)).erase i,
      |aliasFactor b (aliasMomentum b (axis s) k j)|) ≤ 1 :=
    prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => alias_factor_le_one _)
  exact ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq (one_mul _)).trans
    ((axis_factor_damp hs hπ k i hi).trans (by linarith only [hs]))

/-- An axial estimate with a remainder that vanishes after division by
the squared momentum, at fixed positive mass. -/
public theorem axis_multiplier_bound (ho : Odd b) (m : ℕ) {ν t C r ε : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hC : 0 ≤ C) (hr : 0 < r)
    (hcov : ∀ q ∈ momentumBox, refSymbol b m ν t q ≤ C / ((∑ i, q i ^ 2) + t))
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (hs : MatrixLatticeSymmetric F)
    (h0 : matrixTotal F = 0) (h2 : secondMoment F = 0)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε)
    (s : ℝ) (hpos : 0 ≤ s) (hπ : s ≤ Real.pi) :
    |contractSymbol b m ν t F (axis s)| ≤
      (768^2 * (24 / r^4 * C^2) * (1 + (b : ℝ)^4)) *
        ε * s^2 * (s^2 + (s^2 + (b : ℝ)^2 * t)^2) := by
  classical
  let q := axis s
  let L := 24 / r^4 * C^2
  let B := (b : ℝ)
  let u := s^2 + B^2 * t
  let P := (refSymbol b (m + 1) ν (B^2 * t) q)⁻¹
  let f (k : Fin 4 → Fin b) := aliasF b q k^2 *
    (refSymbol b m ν t (aliasMomentum b q k)^2 * liftSymbol F (aliasMomentum b q k))
  have hb : 0 < B := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : 1 ≤ B := by
    dsimp only [B]
    exact_mod_cast (show 1 ≤ b from NeZero.pos b)
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hε := (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans hF
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hP₀ : 0 ≤ P := inv_nonneg.mpr (refZ4_cov_pos _ hν' (by positivity) q).le
  have hP : P ≤ 768 * u := precision_le_near_axis (m + 1) hν (by positivity) hpos hπ
  have hcentral : |P^2 * f 0| ≤ 768^2 * L * ε * s^4 := by
    let a := s / B
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have haπ : a ≤ Real.pi := (div_le_self hpos hb₁).trans hπ
    have hq : aliasMomentum b q 0 = axis a := central_alias _ _
    have hv : 0 < a^2 + t := by positivity
    have hre := hcov (axis a) (axis_box a ha haπ)
    rw [axis_sq] at hre
    have hmul : P * refSymbol b m ν t (axis a) ≤ 768 * C * B^2 := by
      refine (mul_le_mul hP hre (refZ4_cov_pos _ hν' ht _).le (by positivity)).trans_eq ?_
      have he : u = B^2 * (a^2 + t) := by
        dsimp only [u, a]
        field_simp
      rw [he]
      field_simp
    have hmul0 : 0 ≤ P * refSymbol b m ν t (axis a) := mul_nonneg hP₀ (refZ4_cov_pos _ hν' ht _).le
    have hF' := lift_fourth F hs h0 h2 hr hF (axis a)
    rw [axis_sq] at hF'
    have hfilter : |aliasF b q 0|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Symbols.aliasF_abs_le_one _ _)
    rw [sq_abs] at hfilter
    have H (X Y Z W : ℝ) : X^2 * (Y^2 * (Z^2 * W)) = Y^2 * ((X * Z)^2 * W) := by ring
    dsimp only [f]
    rw [hq, H, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (aliasF b q 0)),
      abs_of_nonneg (sq_nonneg (P * refSymbol b m ν t (axis a)))]
    refine (mul_le_of_le_one_left (by positivity) hfilter).trans ?_
    refine (mul_le_mul (pow_le_pow_left₀ hmul0 hmul 2) hF' (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
    dsimp only [L, a]
    field_simp
  have hhigh (k : Fin 4 → Fin b) (hk : k ≠ 0) :
      |P^2 * f k| ≤ 768^2 * L * ε * s^2 * u^2 := by
    have hfilter : aliasF b q k^2 ≤ s^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (noncentral_filter hpos hπ k hk) 2
    have hv := compensated_bound ho m hν' ht hC hr hcov F hs h0 h2 hF _
      (alias_in_cube q (fun i => by
        dsimp only [q, axis]
        split_ifs
        · exact ⟨hpos, by linarith only [hπ, Real.pi_pos]⟩
        · exact ⟨le_rfl, by positivity⟩) k)
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (sq_nonneg P), abs_mul,
      abs_of_nonneg (sq_nonneg (aliasF b q k))]
    exact (mul_le_mul (pow_le_pow_left₀ hP₀ hP 2)
      (mul_le_mul hfilter hv (abs_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (sq_nonneg _)).trans_eq (by dsimp only [L]; ring)
  have hsum : |∑ k, P^2 * f k| ≤
      768^2 * L * ε * s^4 + B^4 * (768^2 * L * ε * s^2 * u^2) := by
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin 4 → Fin b))]
    refine (abs_add_le ..).trans ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun _ => 768^2 * L * ε * s^2 * u^2)
        fun k hk => hhigh k (ne_of_mem_erase hk))) hcentral).trans ?_)
    rw [sum_const, nsmul_eq_mul, add_comm]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcount := card_le_card (erase_subset (0 : Fin 4 → Fin b) univ)
    dsimp only [B]
    exact_mod_cast (show (univ.erase (0 : Fin 4 → Fin b)).card ≤ b^4 by
      simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using hcount)
  change |(B^2)⁻¹ * P^2 * ∑ k, f k| ≤ _
  rw [mul_assoc, mul_sum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B^2)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))).trans (hsum.trans ?_)
  change _ ≤ (768^2 * L * (1 + B^4)) * ε * s^2 * (s^2 + u^2)
  have hnon : 0 ≤ 768^2 * L * ε * s^2 * (u^2 + B^4 * s^2) := by positivity
  linarith only [show (768^2 * L * (1 + B^4)) * ε * s^2 * (s^2 + u^2) -
    (768^2 * L * ε * s^4 + B^4 * (768^2 * L * ε * s^2 * u^2)) =
      768^2 * L * ε * s^2 * (u^2 + B^4 * s^2) by ring, hnon]

end Phi44.Proofs.JContract2
