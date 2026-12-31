module

public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Proofs.Grad.CompactLift.Profiles

/-!
# The area term for `ScaledRemainder` (P2:L2714–2716)

The logarithm of the area with the cut coordinate, less its terms of degree two and four. Its
derivative is of order `s⁶` with a polynomial weight, also where the cutoff acts: there a
coordinate is of order `τ/s`, which a higher power absorbs.
-/

public section

open Finset SigmaModel.Stiff SigmaModel.Compact
open SigmaModel.GradCompactLift (contDiff_cutCoord hasCompactSupport_cutCoord)
open scoped ContDiff Topology

namespace SigmaModel.ScaledRemainder

variable {d : ℕ} (χ : PassProfile (1/32) (1/16))

/-- The logarithm of the area in the cut coordinate, with the scale `s`, less its expansion
through degree four. -/
@[expose] noncomputable def areaRest (τ s : ℝ) (u : Amb d) : ℝ :=
  Real.log (1 - ‖cutCoord χ τ (s • u)‖ ^ 2) / 2 + s ^ 2 * ‖u‖ ^ 2 / 2 + s ^ 4 * ‖u‖ ^ 4 / 4

private theorem norm_cut_le {τ : ℝ} (hτ : 0 < τ) (w : Amb d) :
    ‖cutCoord χ τ w‖ ≤ τ / 16 := by
  unfold cutCoord
  rw [norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
  by_cases h : 1 / 16 ≤ ‖w‖ / τ
  · rw [χ.zero _ h, zero_mul]
    positivity
  · have h1 : ‖w‖ ≤ τ / 16 := by
      rw [not_le, div_lt_iff₀ hτ] at h
      linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2).trans h1

private theorem area_pos {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (w : Amb d) :
    0 < 1 - ‖cutCoord χ τ w‖ ^ 2 := by
  have h := norm_cut_le χ hτ w
  have h0 := norm_nonneg (cutCoord χ τ w)
  nlinarith

theorem contDiff_areaLog {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    ContDiff ℝ ∞ (fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) :=
  ((contDiff_const.sub ((contDiff_cutCoord χ hτ).norm_sq ℝ)).log
    fun w => (area_pos χ hτ hτ1 w).ne').div_const 2

theorem contDiff_areaRest {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (s : ℝ) :
    ContDiff ℝ ∞ (areaRest (d := d) χ τ s) := by
  refine (((contDiff_areaLog χ hτ hτ1).comp (contDiff_const_smul s)).add ?_).add ?_
  · exact (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _
  · have h : (fun u : Amb d => s ^ 4 * ‖u‖ ^ 4 / 4) = fun u => s ^ 4 * (‖u‖ ^ 2) ^ 2 / 4 := by
      funext u
      rw [← pow_mul]
    rw [h]
    exact (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2)).div_const _

/-- The derivative of the cut coordinate is bounded uniformly in the radius. -/
private theorem fderiv_cut_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 < τ → ∀ w : Amb d,
      ‖fderiv ℝ (cutCoord (d := d) χ τ) w‖ ≤ K := by
  have hc := contDiff_cutCoord (d := d) χ one_pos
  obtain ⟨K, hK⟩ := ((hasCompactSupport_cutCoord (d := d) χ one_pos).fderiv
    ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun τ hτ w => ?_⟩
  have he : cutCoord (d := d) χ τ = fun v => τ • cutCoord χ 1 (τ⁻¹ • v) := by
    funext v
    unfold cutCoord
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le), div_one, inv_mul_eq_div,
      smul_comm τ, smul_inv_smul₀ hτ.ne']
  have h := (((hc.differentiable (by simp)).differentiableAt
    (x := τ⁻¹ • w)).hasFDerivAt.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul τ⁻¹)).const_smul τ
  have h' : HasFDerivAt (cutCoord (d := d) χ τ) (fderiv ℝ (cutCoord χ 1) (τ⁻¹ • w)) w := by
    rw [he]
    refine h.congr_fderiv ?_
    ext v : 1
    simp [smul_smul, mul_inv_cancel₀ hτ.ne']
  rw [h'.fderiv]
  exact hK _

private theorem fderiv_areaLog_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ w v : Amb d,
      |fderiv ℝ (fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) w v| ≤ K * ‖v‖ := by
  obtain ⟨K, hK0, hK⟩ := fderiv_cut_bound (d := d) χ
  refine ⟨K, hK0, fun τ hτ hτ1 w v => ?_⟩
  have hd := (((contDiff_cutCoord (d := d) χ hτ).differentiable (by simp)).differentiableAt
    (x := w)).hasFDerivAt
  have h := ((hd.norm_sq.const_sub 1).log (area_pos χ hτ hτ1 w).ne').mul_const (2⁻¹ : ℝ)
  have he : (fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) =
      fun w => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) * 2⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  rw [he, h.fderiv]
  set c := cutCoord χ τ w with hc
  set a := fderiv ℝ (cutCoord (d := d) χ τ) w v with ha
  have hcn : ‖c‖ ≤ 1 / 16 := (norm_cut_le χ hτ w).trans (by linarith)
  have han : ‖a‖ ≤ K * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hK τ hτ w) (norm_nonneg _))
  have hden : 1 / 2 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  simp only [_root_.smul_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ← ha, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hval : (2 : ℝ)⁻¹ * ((1 - ‖c‖ ^ 2)⁻¹ * -(2 * inner ℝ c a)) =
      -(inner ℝ c a / (1 - ‖c‖ ^ 2)) := by ring
  rw [hval, abs_neg, abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hden),
    div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
  have h1 : |inner ℝ c a| ≤ 1 / 16 * (K * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hcn han (norm_nonneg _) (by norm_num))
  have h2 : 0 ≤ K * ‖v‖ := mul_nonneg hK0 (norm_nonneg _)
  nlinarith

private theorem hasFDerivAt_powers (s : ℝ) (u : Amb d) :
    HasFDerivAt (fun u : Amb d => s ^ 2 * ‖u‖ ^ 2 / 2 + s ^ 4 * ‖u‖ ^ 4 / 4)
      ((s ^ 2 + s ^ 4 * ‖u‖ ^ 2) • innerSL ℝ u) u := by
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) u).norm_sq
  have h := (h2.const_mul (s ^ 2 * 2⁻¹)).add ((h2.pow 2).const_mul (s ^ 4 * 4⁻¹))
  have he : (fun u : Amb d => s ^ 2 * ‖u‖ ^ 2 / 2 + s ^ 4 * ‖u‖ ^ 4 / 4) =
      fun u => s ^ 2 * 2⁻¹ * ‖id u‖ ^ 2 + s ^ 4 * 4⁻¹ * (‖id u‖ ^ 2) ^ 2 := by
    funext v
    simp only [id_eq]
    ring
  rw [he]
  refine h.congr_fderiv ?_
  ext v : 1
  simp only [id_eq, ContinuousLinearMap.comp_id, _root_.add_apply, _root_.smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  ring

private theorem fderiv_areaRest (τ s : ℝ) (hτ : 0 < τ) (hτ1 : τ < 1) (u e : Amb d) :
    fderiv ℝ (areaRest χ τ s) u e =
      fderiv ℝ (fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) (s • u) (s • e) +
        (s ^ 2 + s ^ 4 * ‖u‖ ^ 2) * inner ℝ u e := by
  have h1 := (((contDiff_areaLog (d := d) χ hτ hτ1).differentiable (by simp)).differentiableAt
    (x := s • u)).hasFDerivAt.comp u ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul s)
  have h := h1.add (hasFDerivAt_powers s u)
  have he : areaRest χ τ s =
      ((fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) ∘ fun v => s • v) +
        fun u => s ^ 2 * ‖u‖ ^ 2 / 2 + s ^ 4 * ‖u‖ ^ 4 / 4 := by
    funext v
    simp only [areaRest, Pi.add_apply, Function.comp_apply]
    ring
  rw [he, h.fderiv]
  simp [innerSL_apply_apply]

/-- Where the cutoff is the identity only the terms of degree six and more remain. -/
private theorem fderiv_areaLog_near {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {w v : Amb d}
    (hw : ‖w‖ < τ / 32) :
    fderiv ℝ (fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) w v =
      -(inner ℝ w v / (1 - ‖w‖ ^ 2)) := by
  have he : (fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) =ᶠ[𝓝 w]
      fun w => Real.log (1 - ‖id w‖ ^ 2) * 2⁻¹ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with y hy
    have h2 : ‖y‖ / τ ≤ 1 / 32 := by
      rw [div_le_iff₀ hτ]
      have : ‖y‖ < τ / 32 := hy
      linarith
    rw [cutCoord, χ.one _ h2, one_smul, id_eq, div_eq_mul_inv]
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h := (((hasFDerivAt_id (𝕜 := ℝ) w).norm_sq.const_sub 1).log hpos.ne').mul_const (2⁻¹ : ℝ)
  rw [he.fderiv_eq, h.fderiv]
  simp only [id_eq, ContinuousLinearMap.comp_id, _root_.smul_apply, _root_.neg_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The derivative of the area term is of order `s⁶` at every coordinate, once `s` is small in
terms of the radius. -/
theorem fderiv_areaRest_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ s : ℝ, 0 < τ → τ < 1 → 0 < s → s ≤ 1 → (32 / τ) ^ 7 * s ^ 2 ≤ 1 →
      ∀ u e : Amb d, |fderiv ℝ (areaRest χ τ s) u e| ≤
        K * s ^ 6 * (1 + ‖u‖ ^ 2) ^ 4 * ‖e‖ := by
  obtain ⟨K, hK0, hK⟩ := fderiv_areaLog_bound (d := d) χ
  refine ⟨K + 2, by linarith, fun τ s hτ hτ1 hs hs1 hsmall u e => ?_⟩
  set n := ‖u‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg u
  have he0 : 0 ≤ ‖e‖ := norm_nonneg e
  have hw : ‖s • u‖ = s * n := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have hpow (k : ℕ) (hk : k ≤ 8) : n ^ k ≤ (1 + n ^ 2) ^ 4 := by
    have h1 : n ≤ 1 + n ^ 2 := by nlinarith [sq_nonneg (n - 1)]
    have h2 : 1 ≤ 1 + n ^ 2 := by nlinarith
    rcases le_or_gt n 1 with h | h
    · exact (pow_le_one₀ hn0 h).trans (one_le_pow₀ h2)
    · calc n ^ k ≤ n ^ 8 := pow_le_pow_right₀ h.le hk
        _ = (n ^ 2) ^ 4 := by ring
        _ ≤ (1 + n ^ 2) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) (by linarith) 4
  have hinner : |inner ℝ u e| ≤ n * ‖e‖ := abs_real_inner_le_norm u e
  rw [fderiv_areaRest χ τ s hτ hτ1]
  rcases lt_or_ge ‖s • u‖ (τ / 32) with h | h
  · rw [fderiv_areaLog_near χ hτ hτ1 h, hw, real_inner_smul_left, real_inner_smul_right]
    have hsn : s * n ≤ 1 / 32 := by
      rw [hw] at h
      linarith
    have hsn0 : 0 ≤ s * n := mul_nonneg hs.le hn0
    have hden : 1 / 2 ≤ 1 - (s * n) ^ 2 := by nlinarith
    have hden0 : 0 < 1 - (s * n) ^ 2 := lt_of_lt_of_le (by norm_num) hden
    have hid : -(s * (s * inner ℝ u e) / (1 - (s * n) ^ 2)) +
        (s ^ 2 + s ^ 4 * n ^ 2) * inner ℝ u e =
        -(s ^ 6 * n ^ 4 * inner ℝ u e / (1 - (s * n) ^ 2)) := by
      have hd := hden0.ne'
      rw [mul_pow] at hd ⊢
      field_simp
      ring
    rw [hid, abs_neg, abs_div, abs_of_pos hden0, div_le_iff₀ hden0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 6 * n ^ 4)]
    have h1 : s ^ 6 * n ^ 4 * |inner ℝ u e| ≤ s ^ 6 * (n ^ 5 * ‖e‖) := by
      calc s ^ 6 * n ^ 4 * |inner ℝ u e| ≤ s ^ 6 * n ^ 4 * (n * ‖e‖) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = s ^ 6 * (n ^ 5 * ‖e‖) := by ring
    have h2 : s ^ 6 * (n ^ 5 * ‖e‖) ≤ s ^ 6 * ((1 + n ^ 2) ^ 4 * ‖e‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow 5 (by norm_num)) he0)
        (by positivity)
    set X := s ^ 6 * ((1 + n ^ 2) ^ 4 * ‖e‖) with hX
    have hX0 : 0 ≤ X := by positivity
    have h3 : (K + 2) * s ^ 6 * (1 + n ^ 2) ^ 4 * ‖e‖ = (K + 2) * X := by
      rw [hX]
      ring
    rw [h3]
    have h4 : 2 * X * (1 / 2) ≤ (K + 2) * X * (1 - (s * n) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hX0) hden (by norm_num)
        (mul_nonneg (by linarith) hX0)
    exact (h1.trans h2).trans (le_of_eq_of_le (by ring) h4)
  · set R := 32 / τ with hR
    have hR1 : 1 ≤ R := by
      rw [hR, one_le_div hτ]
      linarith
    have hfar : 1 ≤ R * (s * n) := by
      rw [hw] at h
      rw [hR, div_mul_eq_mul_div, one_le_div hτ]
      linarith
    have hRs (k : ℕ) (hk : k ≤ 7) : R ^ k * s ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 hk) (sq_nonneg _)).trans hsmall
    have hsn0 : 0 ≤ R * (s * n) := le_trans zero_le_one hfar
    -- a lower power gains from a higher power of the large coordinate
    have gain (i j k : ℕ) (hk : k ≤ 7) (hik : i + k = 8) (hjk : j + k ≤ 7) :
        s ^ i * n ^ j ≤ s ^ 6 * n ^ (j + k) := by
      have h1 : s ^ i * n ^ j ≤ s ^ i * n ^ j * (R * (s * n)) ^ k :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hfar)
      have h2 : s ^ i * n ^ j * (R * (s * n)) ^ k = R ^ k * s ^ 2 * (s ^ 6 * n ^ (j + k)) := by
        have h3 : s ^ i * s ^ k = s ^ 2 * s ^ 6 := by rw [← pow_add, ← pow_add, hik]
        rw [mul_pow, mul_pow, pow_add n]
        linear_combination (R ^ k * n ^ j * n ^ k) * h3
      rw [h2] at h1
      exact h1.trans (mul_le_of_le_one_left (by positivity) (hRs k hk))
    have h1 : |fderiv ℝ (fun w : Amb d => Real.log (1 - ‖cutCoord χ τ w‖ ^ 2) / 2) (s • u)
        (s • e)| ≤ K * (s ^ 6 * (1 + n ^ 2) ^ 4) * ‖e‖ := by
      refine (hK τ hτ hτ1 _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hs.le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK0) he0
      have h := gain 1 0 7 le_rfl rfl le_rfl
      rw [pow_one, pow_zero, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hpow _ (by norm_num)) (by positivity))
    have h2 : |(s ^ 2 + s ^ 4 * n ^ 2) * inner ℝ u e| ≤ 2 * (s ^ 6 * (1 + n ^ 2) ^ 4) * ‖e‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 + s ^ 4 * n ^ 2)]
      refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ he0
      have ha := gain 2 1 6 (by norm_num) rfl le_rfl
      have hb := gain 4 3 4 (by norm_num) rfl le_rfl
      have ha' := ha.trans (mul_le_mul_of_nonneg_left (hpow 7 (by norm_num))
        (by positivity : (0 : ℝ) ≤ s ^ 6))
      have hb' := hb.trans (mul_le_mul_of_nonneg_left (hpow 7 (by norm_num))
        (by positivity : (0 : ℝ) ≤ s ^ 6))
      rw [pow_one] at ha'
      have h3 : (s ^ 2 + s ^ 4 * n ^ 2) * n = s ^ 2 * n + s ^ 4 * n ^ 3 := by ring
      rw [h3]
      linarith
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring

/-! ## The sum over the sites -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates of one site. -/
private noncomputable def siteL (x : ι) : EuclidCoords ι d →L[ℝ] Amb d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (x, k))

omit [DecidableEq ι] in
theorem contDiff_euclidSite (x : ι) :
    ContDiff ℝ ∞ (fun z : EuclidCoords ι d => euclidSite z x) :=
  (siteL (d := d) x).contDiff

/-- A coordinate derivative of a sum of one-site functions is at one site. -/
theorem fderiv_sum_site {f : Amb d → ℝ} (hf : ContDiff ℝ ∞ f) (z : EuclidCoords ι d)
    (c : EuclidCoord ι d) :
    fderiv ℝ (fun z => ∑ x, f (euclidSite z x)) z (Pi.single c 1) =
      fderiv ℝ f (euclidSite z c.1) (EuclideanSpace.single c.2 1) := by
  have h (x : ι) : HasFDerivAt (fun z : EuclidCoords ι d => f (euclidSite z x))
      ((fderiv ℝ f (euclidSite z x)).comp (siteL x)) z :=
    ((hf.differentiable (by simp)).differentiableAt
      (x := euclidSite z x)).hasFDerivAt.comp z (siteL x).hasFDerivAt
  rw [(HasFDerivAt.fun_sum fun x (_ : x ∈ univ) => h x).fderiv, _root_.sum_apply,
    sum_eq_single c.1]
  · rw [ContinuousLinearMap.comp_apply]
    congr 1
    ext k
    change (Pi.single c (1 : ℝ) : EuclidCoords ι d) (c.1, k) =
      (EuclideanSpace.single c.2 (1 : ℝ) : Amb d) k
    simp [Pi.single_apply, Prod.ext_iff]
  · intro x _ hx
    have h0 : siteL x (Pi.single c (1 : ℝ) : EuclidCoords ι d) = 0 := by
      ext k
      change (Pi.single c (1 : ℝ) : EuclidCoords ι d) (x, k) = 0
      rw [Pi.single_eq_of_ne]
      exact fun h => hx (congrArg Prod.fst h)
    rw [ContinuousLinearMap.comp_apply, h0, map_zero]
  · exact fun h => (h (mem_univ _)).elim

end SigmaModel.ScaledRemainder
