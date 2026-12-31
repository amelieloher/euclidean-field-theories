module

public import YMFlow.M1.Proofs.Analytic.Trig
public import YMFlow.M1.Proofs.Analytic.Sums
public import YMFlow.M1.Proofs.Analytic.Holo
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06

/-!
# Part (a) of Statement 4.11 (helper of Analytic)

note:860 with `w₀ = 1/8`: on `Ω_{w₀}` the terms `t_{j,z}` are at most `ℓ_j⁻² T₀ Π_α(1+|z_α|)^{-2r}`,
`Re D_z ≥ c_D|z|²/(2ℓ_m²)` for centred `z ≠ 0`, and the sums over `z` and `j < m` are bounded.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- `T₀ = 14^{2+8r}`. -/
def T0 (r : ℕ) : ℝ := 14 ^ (2 + 8 * r)

/-- `c_D = 25π²/576`. -/
def cD : ℝ := 25 * Real.pi ^ 2 / 576

/-- `w₀ = 1/8`. -/
def w0 : ℝ := 1 / 8

theorem T0_pos (r : ℕ) : 0 < T0 r := by unfold T0; positivity

theorem cD_ge : 1 / 4 ≤ cD := by
  unfold cD
  have := Real.pi_gt_three
  nlinarith

theorem cD_pos : 0 < cD := lt_of_lt_of_le (by norm_num) cD_ge

theorem mem_Ic_abs {h : ℕ} {a : ℕ} (hh : a = 2 * h + 1) {x : ℤ} (hx : x ∈ Lib.Torus.Ic a) : |x| ≤ h :=
  abs_le.2 ((Lib.Torus.mem_Ic hh).1 hx)

theorem norm_ellC_inv_sq (b j : ℕ) : ‖(ellC b j)⁻¹ ^ 2‖ = (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 := by
  unfold ellC
  rw [norm_pow, norm_inv, Complex.norm_natCast]

/-- `|t_{j,z}(k)| ≤ ℓ_j⁻² T₀ Π_α (1+|z_α|)^{-2r}` for `|Re k_α| ≤ 3π/2`, `|Im k_α| ≤ 1`. -/
theorem mnorm_tjz_le {b : ℕ} (hb : Odd b) (r j : ℕ) {k : Dir → ℂ}
    (hk : ∀ α, |(k α).re| ≤ 3 * Real.pi / 2 ∧ |(k α).im| ≤ 1) {z : Pt ℤ}
    (hz : z ∈ centredCube (b ^ j)) :
    mnorm (tjz b r j z k) ≤ (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 * T0 r * wt r z := by
  obtain ⟨h, hh⟩ := Lib.Torus.odd_half (hb.pow (n := j))
  rw [Lib.Torus.centredCube_eq, Fintype.mem_piFinset] at hz
  have hs : ∀ α, ‖sigmaA (b ^ j) (z α) (k α)‖ ≤ 14 / (1 + |((z α : ℤ) : ℝ)|) := fun α => by
    rw [hh]
    exact sigma_centred h (z α) (by exact_mod_cast mem_Ic_abs hh (hz α)) (k α) (hk α).1 (hk α).2
  have hs14 : ∀ α, ‖sigmaA (b ^ j) (z α) (k α)‖ ≤ 14 := fun α =>
    (hs α).trans (div_le_self (by norm_num) (by linarith [abs_nonneg ((z α : ℤ) : ℝ)]))
  have hB : 0 ≤ (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 * T0 r * wt r z := by
    have := T0_pos r; have := wt_nonneg r z; positivity
  refine Lib.Misc.mnorm_le hB fun i i' => ?_
  unfold tjz
  rw [diagonal_apply]
  by_cases hii : i = i'
  · subst hii
    rw [if_pos rfl, norm_mul, norm_mul, norm_ellC_inv_sq, norm_pow, norm_prod]
    have h1 : ‖sigmaA (b ^ j) (z i) (k i)‖ ^ 2 ≤ 14 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hs14 i) 2
    have h2 : ∏ α, ‖sigmaA (b ^ j) (z α) (k α) ^ (2 * r)‖ ≤ 14 ^ (8 * r) * wt r z := by
      calc ∏ α, ‖sigmaA (b ^ j) (z α) (k α) ^ (2 * r)‖ ≤
            ∏ α, (14 / (1 + |((z α : ℤ) : ℝ)|)) ^ (2 * r) :=
            Finset.prod_le_prod (fun α _ => norm_nonneg _) fun α _ => by
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs α) _
        _ = ∏ α, ((14 : ℝ) ^ (2 * r) * ((1 + |((z α : ℤ) : ℝ)|) ^ (2 * r))⁻¹) :=
            Finset.prod_congr rfl fun α _ => by rw [div_pow, div_eq_mul_inv]
        _ = 14 ^ (8 * r) * wt r z := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
            unfold wt
            congr 1
            rw [← pow_mul]
            congr 1
            simp [Dir]
            ring
    have hl : 0 ≤ (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 := by positivity
    calc (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 * ‖sigmaA (b ^ j) (z i) (k i)‖ ^ 2 *
          ∏ α, ‖sigmaA (b ^ j) (z α) (k α) ^ (2 * r)‖ ≤
          (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 * 14 ^ 2 * (14 ^ (8 * r) * wt r z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hl) h2
            (Finset.prod_nonneg fun α _ => norm_nonneg _) (by positivity)
      _ = (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 * T0 r * wt r z := by unfold T0; ring
  · rw [if_neg hii, norm_zero]; exact hB

theorem omega_bounds {w : ℝ} (hw : w ≤ 1) {k : Dir → ℂ} (hk : k ∈ _root_.YMFlow.OmegaW w) :
    ∀ α, |(k α).re| ≤ 3 * Real.pi / 2 ∧ |(k α).im| ≤ 1 := fun α =>
  ⟨(hk.2 α).le, ((hk.1 α).trans_le hw).le⟩

theorem arg_re_im (x : ℂ) (L : ℝ) (n : ℤ) :
    ((x + 2 * Real.pi * n) / (2 * (L : ℂ))) = ((x + 2 * Real.pi * n) / L) / 2 ∧
      ((x + 2 * Real.pi * n) / L).re = (x.re + 2 * Real.pi * n) / L ∧
      ((x + 2 * Real.pi * n) / L).im = x.im / L := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [Complex.div_ofReal_re]; simp
  · rw [Complex.div_ofReal_im]; simp

/-- `Re D_z ≥ c_D |z|²/(2ℓ_m²)` on `Ω_{w₀}` for centred `z ≠ 0` (note:860). -/
theorem Dz_re_ge {b : ℕ} (hb : Odd b) (m : ℕ) {k : Dir → ℂ} (hk : k ∈ _root_.YMFlow.OmegaW w0)
    {z : Pt ℤ} (hz : z ∈ centredCube (b ^ m)) (hz0 : z ≠ 0) :
    cD * _root_.YMFlow.Analytic.zsq z / (2 * ((b ^ m : ℕ) : ℝ) ^ 2) ≤ (Dz b m z k).re := by
  obtain ⟨h, hh⟩ := Lib.Torus.odd_half (hb.pow (n := m))
  set L : ℝ := ((b ^ m : ℕ) : ℝ) with hLd
  have hL : L = 2 * h + 1 := by rw [hLd, hh]; push_cast; ring
  have hL1 : 1 ≤ L := by rw [hL]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  rw [Lib.Torus.centredCube_eq, Fintype.mem_piFinset] at hz
  have hkb := omega_bounds (by norm_num [w0]) hk
  have hterm : ∀ i, cD * ((z i : ℤ) : ℝ) ^ 2 / L ^ 2 - 2 * (w0 / L) ^ 2 ≤
      (4 * Complex.sin ((k i + 2 * Real.pi * (z i : ℂ)) / (2 * ellC b m)) ^ 2).re := by
    intro i
    have hE : ellC b m = ((L : ℝ) : ℂ) := by rw [hLd]; unfold ellC; push_cast; rfl
    obtain ⟨e1, e2, e3⟩ := arg_re_im (k i) L (z i)
    rw [hE, e1]
    have him : |((k i + 2 * Real.pi * (z i : ℂ)) / L).im| ≤ 1 := by
      rw [e3, abs_div, abs_of_pos (show (0 : ℝ) < L by linarith)]
      rw [div_le_one (by linarith)]; linarith [(hkb i).2]
    refine le_trans ?_ (re_four_sin_sq_ge _ him)
    rw [e2, e3]
    have ha := alias_sin_sq_ge h (z i) (mem_Ic_abs hh (hz i)) (k i).re (hkb i).1
    rw [← hL] at ha
    have hy : ((k i).im / L) ^ 2 ≤ (w0 / L) ^ 2 := by
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hk.1 i).le 2
    unfold cD
    linarith
  unfold Dz
  rw [Complex.re_sum]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  refine le_trans ?_ hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have hz1 := Lib.Misc.one_le_zsq hz0
  have hzs : ∑ i, cD * ((z i : ℤ) : ℝ) ^ 2 / L ^ 2 = cD * _root_.YMFlow.Analytic.zsq z / L ^ 2 := by
    unfold _root_.YMFlow.Analytic.zsq
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hzs]
  have hc := cD_ge
  have hL2 : 0 < L ^ 2 := by positivity
  simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (2 : ℝ) * (w0 / L) ^ 2 = 1 / 32 / L ^ 2 by unfold w0; field_simp; norm_num]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

theorem Dz_ne_zero {b : ℕ} (hb : Odd b) (m : ℕ) {k : Dir → ℂ} (hk : k ∈ _root_.YMFlow.OmegaW w0)
    {z : Pt ℤ} (hz : z ∈ centredCube (b ^ m)) (hz0 : z ≠ 0) : Dz b m z k ≠ 0 := by
  intro h0
  have := Dz_re_ge hb m hk hz hz0
  rw [h0, Complex.zero_re] at this
  have h1 := Lib.Misc.one_le_zsq hz0
  have h2 : 0 < cD * _root_.YMFlow.Analytic.zsq z / (2 * ((b ^ m : ℕ) : ℝ) ^ 2) := by
    have := cD_pos
    have : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) := by
      have : b ≠ 0 := by rintro rfl; simp at hb
      positivity
    positivity
  linarith

/-- The term `t_{m,z}/D_z`, `z ≠ 0`, on `Ω_{w₀}` (note:860). -/
theorem mnorm_term_le {b : ℕ} (hb : Odd b) (r m : ℕ) {k : Dir → ℂ}
    (hk : k ∈ _root_.YMFlow.OmegaW w0) {z : Pt ℤ} (hz : z ∈ centredCube (b ^ m)) (hz0 : z ≠ 0) :
    mnorm ((Dz b m z k)⁻¹ • tjz b r m z k) ≤
      2 * T0 r / cD * (_root_.YMFlow.Analytic.zsq z)⁻¹ * wt r z := by
  have hD := Dz_re_ge hb m hk hz hz0
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  set L : ℝ := ((b ^ m : ℕ) : ℝ)
  have hL : 0 < L := by positivity
  have hz1 := Lib.Misc.one_le_zsq hz0
  have hc := cD_pos
  have hDn : cD * _root_.YMFlow.Analytic.zsq z / (2 * L ^ 2) ≤ ‖Dz b m z k‖ :=
    hD.trans (Complex.re_le_norm _)
  have hDpos : 0 < cD * _root_.YMFlow.Analytic.zsq z / (2 * L ^ 2) := by positivity
  rw [Lib.Misc.mnorm_smul, norm_inv]
  have ht := mnorm_tjz_le hb r m (omega_bounds (by norm_num [w0]) hk) hz
  have hw := wt_nonneg r z
  have hT := T0_pos r
  calc ‖Dz b m z k‖⁻¹ * mnorm (tjz b r m z k) ≤
        (cD * _root_.YMFlow.Analytic.zsq z / (2 * L ^ 2))⁻¹ * ((L⁻¹) ^ 2 * T0 r * wt r z) :=
        mul_le_mul (inv_anti₀ hDpos hDn) ht (Lib.Torus.mnorm_nonneg _) (inv_nonneg.2 hDpos.le)
    _ = 2 * T0 r / cD * (_root_.YMFlow.Analytic.zsq z)⁻¹ * wt r z := by
        field_simp

/-- One scale `j`: `|Σ_z t_{j,z}| ≤ T₀ S⁴ b^{-2j}` on `Ω_1`. -/
theorem mnorm_scale_le {b : ℕ} (hb : Odd b) (r : ℕ) (hr : 1 ≤ r) (j : ℕ) {k : Dir → ℂ}
    (hk : ∀ α, |(k α).re| ≤ 3 * Real.pi / 2 ∧ |(k α).im| ≤ 1) :
    mnorm (∑ z ∈ centredCube (b ^ j), tjz b r j z k) ≤ T0 r * Sz ^ 4 * ((b : ℝ)⁻¹) ^ (2 * j) := by
  refine (Lib.Misc.mnorm_sum_le _ _ _ fun z hz => mnorm_tjz_le hb r j hk hz).trans ?_
  rw [← Finset.mul_sum]
  have hs := sum_wt_le r hr (b ^ j)
  have e : (((b ^ j : ℕ) : ℝ)⁻¹) ^ 2 = ((b : ℝ)⁻¹) ^ (2 * j) := by
    push_cast; rw [inv_pow, inv_pow, ← pow_mul, mul_comm]
  rw [e]
  have h0 : 0 ≤ ((b : ℝ)⁻¹) ^ (2 * j) * T0 r := by have := T0_pos r; positivity
  calc ((b : ℝ)⁻¹) ^ (2 * j) * T0 r * ∑ z ∈ centredCube (b ^ j), wt r z ≤
      ((b : ℝ)⁻¹) ^ (2 * j) * T0 r * Sz ^ 4 := mul_le_mul_of_nonneg_left hs h0
    _ = _ := by ring

/-- `|Ĝ^r_m| ≤ C_A` on `Ω_{w₀}`. -/
theorem mnorm_greg_le {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (r : ℕ) (hr : 1 ≤ r) (m : ℕ)
    {k : Dir → ℂ} (hk : k ∈ _root_.YMFlow.OmegaW w0) :
    mnorm (Greg b r m k) ≤ 2 * T0 r * Sz ^ 4 + 2 * T0 r / cD * Sz ^ 4 := by
  unfold Greg
  have hkb := omega_bounds (by norm_num [w0]) hk
  refine (Lib.Misc.mnorm_add _ _).trans (add_le_add ?_ ?_)
  · refine (Lib.Misc.mnorm_sum_le _ _ _ fun j _ => mnorm_scale_le hb r hr j hkb).trans ?_
    rw [← Finset.mul_sum]
    have := sum_scales_le hb3 m
    have h0 : 0 ≤ T0 r * Sz ^ 4 := by have := T0_pos r; positivity
    nlinarith
  · have hterm : ∀ z ∈ (centredCube (b ^ m)).erase 0,
        mnorm ((Dz b m z k)⁻¹ • tjz b r m z k) ≤ 2 * T0 r / cD * wt r z := by
      intro z hz
      obtain ⟨hz0, hz⟩ := Finset.mem_erase.1 hz
      refine (mnorm_term_le hb r m hk hz hz0).trans ?_
      have hz1 := Lib.Misc.one_le_zsq hz0
      have h0 : 0 ≤ 2 * T0 r / cD := by have := T0_pos r; have := cD_pos; positivity
      have hzi : (_root_.YMFlow.Analytic.zsq z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
      have := wt_nonneg r z
      calc 2 * T0 r / cD * (_root_.YMFlow.Analytic.zsq z)⁻¹ * wt r z ≤ 2 * T0 r / cD * 1 * wt r z := by
            gcongr
        _ = _ := by ring
    refine (Lib.Misc.mnorm_sum_le _ _ _ hterm).trans ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ z ∈ (centredCube (b ^ m)).erase 0, wt r z ≤ ∑ z ∈ centredCube (b ^ m), wt r z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun z _ _ => wt_nonneg r z
    have h2 := sum_wt_le r hr (b ^ m)
    have h0 : 0 ≤ 2 * T0 r / cD := by have := T0_pos r; have := cD_pos; positivity
    exact mul_le_mul_of_nonneg_left (h1.trans h2) h0

/-- `Ĝ^r_m` is holomorphic at every point of `Ω_{w₀}`. -/
theorem holoAt_greg {b : ℕ} (hb : Odd b) (r m : ℕ) {k : Dir → ℂ}
    (hk : k ∈ _root_.YMFlow.OmegaW w0) : HoloAt (Greg b r m) k := by
  unfold Greg
  refine HoloAt.add (HoloAt.sum _ fun j _ => HoloAt.sum _ fun z _ => holoAt_tjz _ _ _ _)
    (HoloAt.sum _ fun z hz => ?_)
  obtain ⟨hz0, hz⟩ := Finset.mem_erase.1 hz
  exact HoloAt.smul (((Lib.Misc.differentiable_Dz b m z) k).inv (Dz_ne_zero hb m hk hz hz0))
    (holoAt_tjz _ _ _ _)

theorem wt_eq_rpow (r : ℕ) (z : Pt ℤ) :
    wt r z = ∏ α, (1 + |((z α : ℤ) : ℝ)|) ^ (-(2 * (r : ℝ))) := by
  unfold wt
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  push_cast; ring_nf

/-- The constant of (a). -/
def CA (r : ℕ) : ℝ := 2 * T0 r * Sz ^ 4 + 2 * T0 r / cD * Sz ^ 4

theorem CA_pos (r : ℕ) : 0 < CA r := by
  have := T0_pos r; have := cD_pos; have : 0 < Sz := lt_of_lt_of_le one_pos one_le_Sz
  unfold CA; positivity

/-- Part (a) of Statement 4.11 at the scale `m`, with any constant `C ≥ C_A`. -/
theorem partA {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (r : ℕ) (hr : 1 ≤ r) (m : ℕ) {C : ℝ}
    (hC : CA r ≤ C) :
    (∀ k ∈ OmegaW w0, InDm b m k ∨ Dz b m 0 k = 0) ∧
    (∀ k ∈ OmegaW w0, ∀ z ∈ centredCube (b ^ m), z ≠ 0 → Dz b m z k ≠ 0) ∧
    _root_.YMFlow.Analytic.HoloOn (Greg b r m) (OmegaW w0) ∧
    (∀ k ∈ OmegaW w0, mnorm (Greg b r m k) ≤ C) ∧
    (∀ k ∈ OmegaW w0, ∀ j < m,
      mnorm (∑ z ∈ centredCube (b ^ j), tjz b r j z k) ≤ C * ((b : ℝ)⁻¹) ^ (2 * j)) ∧
    (∀ k ∈ OmegaW w0, ∀ z ∈ centredCube (b ^ m), z ≠ 0 →
      mnorm ((Dz b m z k)⁻¹ • tjz b r m z k) ≤
        C * (_root_.YMFlow.Analytic.zsq z)⁻¹ * ∏ α, (1 + |((z α : ℤ) : ℝ)|) ^ (-(2 * (r : ℝ)))) := by
  have hT := T0_pos r
  have hc := cD_pos
  have hS : 1 ≤ Sz := one_le_Sz
  have hS4 : 1 ≤ Sz ^ 4 := one_le_pow₀ hS
  have h1 : 2 * T0 r / cD ≤ C := by
    refine le_trans ?_ hC; unfold CA
    have : 0 ≤ 2 * T0 r := by positivity
    have : 0 ≤ 2 * T0 r / cD := by positivity
    nlinarith
  have h2 : T0 r * Sz ^ 4 ≤ C := by
    refine le_trans ?_ hC; unfold CA
    have : 0 ≤ 2 * T0 r / cD * Sz ^ 4 := by positivity
    nlinarith
  refine ⟨fun k hk => ?_, fun k hk z hz hz0 => Dz_ne_zero hb m hk hz hz0,
    holoOn_of_holoAt fun k hk => holoAt_greg hb r m hk,
    fun k hk => (mnorm_greg_le hb hb3 r hr m hk).trans hC, fun k hk j _ => ?_,
    fun k hk z hz hz0 => ?_⟩
  · by_cases h0 : Dz b m 0 k = 0
    · exact Or.inr h0
    · refine Or.inl fun z hz => ?_
      by_cases hz0 : z = 0
      · subst hz0; exact h0
      · exact Dz_ne_zero hb m hk hz hz0
  · refine (mnorm_scale_le hb r hr j (omega_bounds (by norm_num [w0]) hk)).trans ?_
    have : 0 ≤ ((b : ℝ)⁻¹) ^ (2 * j) := by positivity
    nlinarith
  · refine (mnorm_term_le hb r m hk hz hz0).trans ?_
    rw [← wt_eq_rpow]
    have := wt_nonneg r z
    have : 0 ≤ (_root_.YMFlow.Analytic.zsq z)⁻¹ := inv_nonneg.2 ((Lib.Misc.one_le_zsq hz0).trans' zero_le_one)
    gcongr

end YMFlow.M1.Analytic
