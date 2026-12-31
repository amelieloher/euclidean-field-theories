module

public import YMFlow.M1.Proofs.Analytic.PartA
public import YMFlow.M1.Proofs.Analytic.Alg
public import YMFlow.M1.Proofs.Analytic.MatNorm
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06

/-!
# Part (c) of Statement 4.11 (helper of Analytic)

On `Δ_ϱ` with `Q ϱ² ≤ 2⁻¹⁶`, `Q = C_A + C_B + 1`: `|ŵ - 1|`, `|ℓ²t_{m,0} - 1|` and `|M - 1|` are
at most `1/16`, so `M` is invertible with `|M⁻¹| ≤ 2`, `|den - 1| ≤ 1/2` and `|Ǩ^Δ| ≤ 522`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- `Q = C_A + C_B + 1`. -/
def Qc (r : ℕ) : ℝ := CA r + CB r + 1

theorem sigma_ne {b : ℕ} (hb : Odd b) (m : ℕ) {k : Dir → ℂ} (hk : ‖k‖ ≤ 1) (i : Dir) :
    sigmaA (b ^ m) 0 (k i) ≠ 0 := by
  intro h0
  have := (sig_b hb m hk i).2
  rw [h0, zero_sub, norm_neg, norm_one] at this
  have : ‖k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg k]
  linarith

theorem inv_sq_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 16) : w ≠ 0 ∧ ‖(w ^ 2)⁻¹ - 1‖ ≤ 1 / 4 := by
  have h1 : 15 / 16 ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, norm_sub_rev] at this; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  refine ⟨hw0, ?_⟩
  have e : (w ^ 2)⁻¹ - 1 = (1 - w) * (1 + w) / w ^ 2 := by field_simp; ring
  have h2 : ‖1 + w‖ ≤ 33 / 16 := by
    have : 1 + w = (w - 1) + 2 := by ring
    rw [this]; refine (norm_add_le _ _).trans ?_; rw [Complex.norm_two]; linarith
  rw [e, norm_div, norm_mul, norm_pow, norm_sub_rev, div_le_iff₀ (by positivity)]
  have : (15 / 16) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  nlinarith [mul_le_mul hw h2 (norm_nonneg _) (by norm_num), norm_nonneg (w - 1)]

theorem T_facts {b : ℕ} (hb : Odd b) (r m : ℕ) {k : Dir → ℂ} {δ : ℝ}
    (hT : mnorm (ellC b m ^ 2 • tjz b r m 0 k - 1) ≤ δ) (hδ : δ ≤ 1 / 2) :
    (∀ i, tau b r m k i ≠ 0) ∧ IsUnit (ellC b m ^ 2 • tjz b r m 0 k).det ∧
      mnorm (ellC b m ^ 2 • tjz b r m 0 k)⁻¹ ≤ 2 := by
  rw [T_eq hb] at hT ⊢
  have hτ : ∀ i, 1 / 2 ≤ ‖tau b r m k i‖ := fun i => by
    have h1 := Lib.Misc.norm_entry_le_mnorm (diagonal (tau b r m k) - 1) i i
    rw [Matrix.sub_apply, diagonal_apply_eq, Matrix.one_apply_eq] at h1
    have h2 := norm_sub_norm_le (1 : ℂ) (tau b r m k i)
    rw [norm_one, norm_sub_rev] at h2
    linarith
  have hne : ∀ i, tau b r m k i ≠ 0 := fun i h => by
    have := hτ i; rw [h, norm_zero] at this; linarith
  refine ⟨hne, ?_, ?_⟩
  · rw [det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hne i)
  · rw [inv_diag_eq hne]
    refine mnorm_diag_le (by norm_num) fun i => ?_
    rw [norm_inv]
    have := hτ i
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem CB_ge (r : ℕ) : Xt r / 4 ≤ CB r ∧ Xw r / 4 ≤ CB r ∧ 5 ≤ CB r := by
  have := Xt_nonneg r; have := Xw_nonneg r
  unfold CB; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- First half of the pointwise estimates of (c). -/
theorem c_point1 {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    {k : Dir → ℂ} (hk1 : ‖k‖ ≤ 1) (hkΩ : k ∈ OmegaW w0) (hQ : Qc r * ‖k‖ ^ 2 ≤ 1 / 65536) :
    what0 b r m k ≠ 0 ∧ ‖(what0 b r m k ^ 2)⁻¹ - 1‖ ≤ 1 / 4 ∧
    IsUnit (ellC b m ^ 2 • tjz b r m 0 k).det ∧ mnorm (ellC b m ^ 2 • tjz b r m 0 k)⁻¹ ≤ 2 ∧
    IsUnit (Mmat b r m k).det ∧ opNorm (Mmat b r m k)⁻¹ ≤ 2 ∧
    mnorm (Mmat b r m k)⁻¹ ≤ 2 ∧ mnorm (Greg b r m k) ≤ CA r := by
  have he0 : 0 ≤ ‖k‖ ^ 2 := by positivity
  have hCA := CA_pos r
  obtain ⟨c1, c2, c3⟩ := CB_ge r
  have hQd : Qc r = CA r + CB r + 1 := rfl
  have hw1 : ‖what0 b r m k - 1‖ ≤ 1 / 16 := by
    have := what0_b hb r m hk1
    nlinarith
  obtain ⟨hw0, hwi⟩ := inv_sq_sub_one hw1
  have hT1 : mnorm (ellC b m ^ 2 • tjz b r m 0 k - 1) ≤ 1 / 16 := by
    have := tjz_b hb r m hk1; nlinarith
  obtain ⟨-, hTu, hTi⟩ := T_facts hb r m hT1 (by norm_num)
  have hGr : mnorm (Greg b r m k) ≤ CA r := mnorm_greg_le hb hb3 r hr m hkΩ
  have hP := (Pm_b hb m hk1).2
  have hM1 : mnorm (Mmat b r m k - 1) ≤ 1 / 16 := by
    have e : Mmat b r m k - 1 =
        (ellC b m ^ 2 • tjz b r m 0 k - 1) + Pm b m k • Greg b r m k := by unfold Mmat; abel
    rw [e]
    refine (Lib.Misc.mnorm_add _ _).trans ?_
    rw [Lib.Misc.mnorm_smul]
    have h1 := tjz_b hb r m hk1
    have h2 : ‖Pm b m k‖ * mnorm (Greg b r m k) ≤ 5 * ‖k‖ ^ 2 * CA r :=
      mul_le_mul hP hGr (Lib.Torus.mnorm_nonneg _) (by positivity)
    nlinarith
  obtain ⟨hMu, hMi⟩ := inv_facts (M := Mmat b r m k)
    (by have := opNorm_le_mnorm (Mmat b r m k - 1); linarith)
  exact ⟨hw0, hwi, hTu, hTi, hMu, hMi, (mnorm_le_opNorm _).trans hMi, hGr⟩

theorem kdelta_bound {b : ℕ} (hb : Odd b) {r : ℕ} (m : ℕ) {k : Dir → ℂ} (hk1 : ‖k‖ ≤ 1)
    (hMi : mnorm (Mmat b r m k)⁻¹ ≤ 2) (hden : ‖denF b r m k - 1‖ ≤ 1 / 2) :
    mnorm (KDelta b r m k) ≤ 522 := by
  have hh : ∀ i, ‖hcheck k i‖ ≤ 2 := fun i => (norm_hcheck_le hk1 i).trans (by linarith)
  have hP : ‖Pm b m k‖ ≤ 5 := (Pm_b hb m hk1).2.trans (by nlinarith [norm_nonneg k])
  have hd : ‖(denF b r m k)⁻¹‖ ≤ 2 := by
    have h2 := norm_sub_norm_le (1 : ℂ) (denF b r m k)
    rw [norm_one, norm_sub_rev] at h2
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hu : ∀ i, ‖((Mmat b r m k)⁻¹ *ᵥ hcheck k) i‖ ≤ 16 := fun i =>
    (Lib.Misc.norm_mulVec_le _ hh i).trans (by nlinarith)
  have hw : ∀ j, ‖(hcheck k ᵥ* (Mmat b r m k)⁻¹) j‖ ≤ 16 := fun j =>
    (norm_vecMul_le _ hh j).trans (by nlinarith)
  have hv := mnorm_vecMulVec_le hu hw (by norm_num) (by norm_num)
  unfold KDelta
  refine (Lib.Misc.mnorm_sub _ _).trans ?_
  rw [Lib.Misc.mnorm_smul, Lib.Misc.mnorm_smul]
  have a1 : ‖Pm b m k‖ * mnorm (Mmat b r m k)⁻¹ ≤ 5 * 2 :=
    mul_le_mul hP hMi (Lib.Torus.mnorm_nonneg _) (by norm_num)
  have a2 : ‖(denF b r m k)⁻¹‖ *
      mnorm (vecMulVec ((Mmat b r m k)⁻¹ *ᵥ hcheck k) (hcheck k ᵥ* (Mmat b r m k)⁻¹)) ≤ 2 * 256 :=
    mul_le_mul hd (by linarith) (Lib.Torus.mnorm_nonneg _) (by norm_num)
  linarith

/-- Second half of the pointwise estimates of (c). -/
theorem c_point {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    {k : Dir → ℂ} (hk1 : ‖k‖ ≤ 1) (hkΩ : k ∈ OmegaW w0) (hQ : Qc r * ‖k‖ ^ 2 ≤ 1 / 65536) :
    what0 b r m k ≠ 0 ∧ IsUnit (ellC b m ^ 2 • tjz b r m 0 k).det ∧
    IsUnit (Mmat b r m k).det ∧ opNorm (Mmat b r m k)⁻¹ ≤ 2 ∧ ‖denF b r m k - 1‖ ≤ 1 / 2 ∧
    mnorm (KDelta b r m k) ≤ 522 ∧
    hcheck k ⬝ᵥ ((Mmat b r m k)⁻¹ *ᵥ hcheck k) = Pm b m k * denF b r m k := by
  obtain ⟨hw0, hwi, hTu, hTi, hMu, hMi, hMi', hGr⟩ := c_point1 hb hb3 hr m hk1 hkΩ hQ
  have hCA := CA_pos r
  have hQd : Qc r = CA r + CB r + 1 := rfl
  have hCB := (CB_ge r).2.2
  have he0 : 0 ≤ ‖k‖ ^ 2 := by positivity
  have hh : ∀ i, ‖hcheck k i‖ ≤ 2 * ‖k‖ := norm_hcheck_le hk1
  set X := (ellC b m ^ 2 • tjz b r m 0 k)⁻¹ * Greg b r m k * (Mmat b r m k)⁻¹ with hXd
  have hX : mnorm X ≤ 64 * CA r := by
    have a1 := Lib.Misc.mnorm_mul (ellC b m ^ 2 • tjz b r m 0 k)⁻¹ (Greg b r m k)
    have a2 := Lib.Misc.mnorm_mul ((ellC b m ^ 2 • tjz b r m 0 k)⁻¹ * Greg b r m k) (Mmat b r m k)⁻¹
    have a3 : 4 * mnorm (ellC b m ^ 2 • tjz b r m 0 k)⁻¹ * mnorm (Greg b r m k) ≤ 4 * 2 * CA r :=
      mul_le_mul (by linarith) hGr (Lib.Torus.mnorm_nonneg _) (by norm_num)
    have a4 : 4 * mnorm ((ellC b m ^ 2 • tjz b r m 0 k)⁻¹ * Greg b r m k) *
        mnorm (Mmat b r m k)⁻¹ ≤ 4 * (4 * 2 * CA r) * 2 :=
      mul_le_mul (by linarith) hMi' (Lib.Torus.mnorm_nonneg _) (by positivity)
    rw [hXd]; linarith
  have hq := norm_quad_le X hh
  have hq2 : ‖hcheck k ⬝ᵥ (X *ᵥ hcheck k)‖ ≤ 1 / 16 := by
    have e2 : (2 * ‖k‖) ^ 2 = 4 * ‖k‖ ^ 2 := by ring
    rw [e2] at hq
    have : mnorm X * ‖k‖ ^ 2 ≤ 64 * CA r * ‖k‖ ^ 2 := mul_le_mul_of_nonneg_right hX he0
    have : CA r * ‖k‖ ^ 2 ≤ Qc r * ‖k‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) he0
    nlinarith
  have hden : ‖denF b r m k - 1‖ ≤ 1 / 2 := by
    have e : denF b r m k - 1 = ((what0 b r m k ^ 2)⁻¹ - 1) - hcheck k ⬝ᵥ (X *ᵥ hcheck k) := by
      rw [denF]; ring
    rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
  refine ⟨hw0, hTu, hMu, hMi, hden, ?_,
    quad_M hb r m k (sigma_ne hb m hk1) hw0 hMu⟩
  exact kdelta_bound hb m hk1 hMi' hden

/-- `ϱ = 1/(256 Q)`. -/
def rhoC (r : ℕ) : ℝ := 1 / (256 * Qc r)

theorem Qc_ge (r : ℕ) : 1 ≤ Qc r := by
  have := CA_pos r; have := (CB_ge r).2.2; unfold Qc; linarith

theorem rhoC_facts (r : ℕ) : 0 < rhoC r ∧ rhoC r ≤ 1 / 256 ∧ Qc r * rhoC r ^ 2 ≤ 1 / 65536 := by
  have hQ := Qc_ge r
  unfold rhoC
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

theorem deltaR_facts {r : ℕ} {k : Dir → ℂ} (hk : k ∈ DeltaR (rhoC r)) :
    ‖k‖ ≤ 1 ∧ k ∈ OmegaW w0 ∧ Qc r * ‖k‖ ^ 2 ≤ 1 / 65536 := by
  obtain ⟨h0, h1, h2⟩ := rhoC_facts r
  have hk' : ‖k‖ < rhoC r := hk
  have hpi := Real.pi_gt_three
  refine ⟨by linarith, ⟨fun α => ?_, fun α => ?_⟩, ?_⟩
  · have := Complex.abs_im_le_norm (k α); have := norm_le_pi_norm k α
    unfold w0; linarith
  · have := Complex.abs_re_le_norm (k α); have := norm_le_pi_norm k α
    linarith
  · have : ‖k‖ ^ 2 ≤ rhoC r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk'.le 2
    have := Qc_ge r
    nlinarith

theorem holoAt_M {b : ℕ} (hb : Odd b) (r m : ℕ) {k : Dir → ℂ} (hk : k ∈ OmegaW w0) :
    HoloAt (Mmat b r m) k := by
  have : HoloAt (fun k => ellC b m ^ 2 • tjz b r m 0 k + Pm b m k • Greg b r m k) k :=
    HoloAt.add (HoloAt.smul (differentiableAt_const _) (holoAt_tjz _ _ _ _))
      (HoloAt.smul ((Lib.Misc.differentiable_Pm b m) k) (holoAt_greg hb r m hk))
  exact this

theorem holoAt_KDelta {b : ℕ} (hb : Odd b) (r m : ℕ) {k : Dir → ℂ} (hk : k ∈ OmegaW w0)
    (hw : what0 b r m k ≠ 0) (hT : IsUnit (ellC b m ^ 2 • tjz b r m 0 k).det)
    (hM : IsUnit (Mmat b r m k).det) (hd : denF b r m k ≠ 0) : HoloAt (KDelta b r m) k := by
  have hMi : HoloAt (fun k => (Mmat b r m k)⁻¹) k :=
    HoloAt.inv (holoAt_M hb r m hk) hM.ne_zero
  have hTi : HoloAt (fun k => (ellC b m ^ 2 • tjz b r m 0 k)⁻¹) k :=
    HoloAt.inv (f := fun k => ellC b m ^ 2 • tjz b r m 0 k)
      (HoloAt.smul (differentiableAt_const _) (holoAt_tjz _ _ _ _)) hT.ne_zero
  have hX := (hTi.mul (holoAt_greg hb r m hk)).mul hMi
  have hden : DifferentiableAt ℂ (fun k => (what0 b r m k ^ 2)⁻¹ - hcheck k ⬝ᵥ
      (((ellC b m ^ 2 • tjz b r m 0 k)⁻¹ * Greg b r m k * (Mmat b r m k)⁻¹) *ᵥ hcheck k)) k :=
    ((((differentiable_what0 b r m) k).pow 2).inv (pow_ne_zero 2 hw)).sub (diffAt_quad hX)
  have : HoloAt (fun k => Pm b m k • (Mmat b r m k)⁻¹ -
      (denF b r m k)⁻¹ • vecMulVec ((Mmat b r m k)⁻¹ *ᵥ hcheck k)
        (hcheck k ᵥ* (Mmat b r m k)⁻¹)) k :=
    HoloAt.sub (HoloAt.smul ((Lib.Misc.differentiable_Pm b m) k) hMi)
      (HoloAt.smul (DifferentiableAt.inv (h := denF b r m) hden hd) (holoAt_vecMulVec hMi))
  exact this

/-- Part (c) of Statement 4.11 at the scale `m`, with `ϱ = 1/(256Q)` and any `C ≥ 522`. -/
theorem partC {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) {C : ℝ}
    (hC : 522 ≤ C) :
    _root_.YMFlow.Analytic.HoloOn (Mmat b r m) (DeltaR (rhoC r)) ∧
    (∀ k ∈ DeltaR (rhoC r), what0 b r m k ≠ 0 ∧ IsUnit (ellC b m ^ 2 • tjz b r m 0 k).det ∧
      (InDm b m k → hcheck k ⬝ᵥ ((Ghat b r m k)⁻¹ *ᵥ hcheck k) ≠ 0)) ∧
    (∀ k ∈ DeltaR (rhoC r), IsUnit (Mmat b r m k).det ∧ opNorm (Mmat b r m k)⁻¹ ≤ 2 ∧
      ‖denF b r m k - 1‖ ≤ 1 / 2 ∧ mnorm (KDelta b r m k) ≤ C) ∧
    _root_.YMFlow.Analytic.HoloOn (KDelta b r m) (DeltaR (rhoC r)) ∧
    (∀ k ∈ DeltaR (rhoC r), InDm b m k → IsUnit (Ghat b r m k).det →
      KDelta b r m k = kcheckRHS (Ghat b r m k) (hcheck k)) := by
  have pt : ∀ k ∈ DeltaR (rhoC r), _ := fun k hk =>
    let ⟨a, b', c⟩ := deltaR_facts hk; c_point hb hb3 hr m a b' c
  have hb1 : 1 ≤ b ^ m := Nat.one_le_iff_ne_zero.2 (pow_ne_zero m (by rintro rfl; simp at hb))
  have hPne : ∀ k, InDm b m k → Pm b m k ≠ 0 := fun k hD =>
    mul_ne_zero (pow_ne_zero 2 (ellC_ne hb m)) (hD 0 (zero_mem_centredCube hb1))
  have hdne : ∀ k ∈ DeltaR (rhoC r), denF b r m k ≠ 0 := fun k hk h0 => by
    have := (pt k hk).2.2.2.2.1; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
  refine ⟨holoOn_of_holoAt fun k hk => holoAt_M hb r m (deltaR_facts hk).2.1,
    fun k hk => ⟨(pt k hk).1, (pt k hk).2.1, fun hD => ?_⟩,
    fun k hk => ⟨(pt k hk).2.2.1, (pt k hk).2.2.2.1, (pt k hk).2.2.2.2.1,
      (pt k hk).2.2.2.2.2.1.trans hC⟩,
    holoOn_of_holoAt fun k hk => holoAt_KDelta hb r m (deltaR_facts hk).2.1 (pt k hk).1
      (pt k hk).2.1 (pt k hk).2.2.1 (hdne k hk),
    fun k hk hD _ => ?_⟩
  · exact (kcheck_M hb r m k (hPne k hD) (pt k hk).2.2.1 (pt k hk).2.2.2.2.2.2 (hdne k hk)).1
  · exact (kcheck_M hb r m k (hPne k hD) (pt k hk).2.2.1 (pt k hk).2.2.2.2.2.2 (hdne k hk)).2

end YMFlow.M1.Analytic
