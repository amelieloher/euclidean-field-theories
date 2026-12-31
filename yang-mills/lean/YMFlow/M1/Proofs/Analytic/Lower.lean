module

public import YMFlow.M1.Proofs.Analytic.PartE
public import YMFlow.M1.Proofs.Analytic.Away
public import YMFlow.M1.Proofs.Analytic.Holo
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13

/-!
# Lower bounds off the real axis (helper of Analytic)

Step 1: from `Re Ĝ_ii ≥ c/16` at real points of `A_{ρ/4}` (Statement 4.10) and the Schwarz lemma on
discs inside `A_{ρ/8} ∩ S_{ρ/64}` (where `|Ĝ| ≤ C_E(ρ/8)⁻²` by (e)), `Re Ĝ_ii ≥ c/32` on
`A_{ρ/4} ∩ S_{w₂}`. Step 2: likewise `Re Σ_i ȟ_i²/Ĝ_ii ≥ s₀/2` on `A_{ρ/2} ∩ S_{w₃}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- The real-point diagonal bounds of Statement 4.10 at the scale `m`. -/
def RealDiag (b r m : ℕ) (c CK : ℝ) : Prop :=
  ∀ x : Dir → ℝ, hsq x ≠ 0 → ∀ i, (Ghat b r m (realK x) i i).im = 0 ∧
    c / hsq x ≤ (Ghat b r m (realK x) i i).re ∧ (Ghat b r m (realK x) i i).re ≤ CK / hsq x

theorem holoAt_ghat {b : ℕ} (r m : ℕ) {k : Dir → ℂ} (hD : InDm b m k) : HoloAt (Ghat b r m) k := by
  have : HoloAt (fun k => ∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ j), tjz b r j z k +
      ∑ z ∈ centredCube (b ^ m), (Dz b m z k)⁻¹ • tjz b r m z k) k :=
    HoloAt.add (HoloAt.sum _ fun j _ => HoloAt.sum _ fun z _ => holoAt_tjz _ _ _ _)
      (HoloAt.sum _ fun z hz => HoloAt.smul (((Lib.Misc.differentiable_Dz b m z) k).inv (hD z hz))
        (holoAt_tjz _ _ _ _))
  exact this

theorem k_eq_line (k : Dir → ℂ) {s : ℝ} (hs : 0 < s) :
    k = realK (fun α => (k α).re) + (s : ℂ) • lineDir (fun α => (k α).im) s := by
  rw [line_at _ _ hs]; funext α; exact (Complex.re_add_im (k α)).symm

theorem line_mem {a a' R s : ℝ} {k : Dir → ℂ} (hk : k ∈ awayA a) (hs : 0 < s)
    (hy : ∀ α, |(k α).im| ≤ s) {t : ℂ} (ht : ‖t‖ < R) (hR : R ≤ a - a') :
    realK (fun α => (k α).re) + t • lineDir (fun α => (k α).im) s ∈ awayA a' ∩ stripS R := by
  have hb := line_bounds (fun α => (k α).re) (fun α => (k α).im) hs hy t
  obtain ⟨α, hα⟩ := mem_awayA_iff.1 hk
  refine ⟨mem_awayA_iff.2 ⟨α, ?_⟩, fun β => (hb β).2.trans_lt ht⟩
  have h1 := d2_lip (k α).re ((realK (fun α => (k α).re) + t • lineDir (fun α => (k α).im) s) α).re
  have h2 := (hb α).1
  rw [abs_sub_comm] at h2
  linarith

theorem realK_awayA {a : ℝ} {k : Dir → ℂ} (hk : k ∈ awayA a) :
    realK (fun α => (k α).re) ∈ awayA a := by
  obtain ⟨α, hα⟩ := mem_awayA_iff.1 hk
  exact mem_awayA_iff.2 ⟨α, by simpa [realK] using hα⟩

/-- `M₁ = C_E (ρ/8)⁻²`. -/
def M1c (r : ℕ) (ρ : ℝ) : ℝ := CE r * (ρ / 8)⁻¹ ^ 2

/-- `w₂ = min(ρ/128, c(ρ/64)/(64M₁))`. -/
def w2c (r : ℕ) (c ρ : ℝ) : ℝ := min (ρ / 128) (c * (ρ / 64) / (64 * M1c r ρ))

theorem CE_pos (r : ℕ) : 0 < CE r := by have := CA_pos r; have := T0_pos r; unfold CE; positivity

theorem w2c_pos {r : ℕ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : 0 < w2c r c ρ := by
  have := CE_pos r
  unfold w2c M1c; positivity

/-- Step 1: `Re Ĝ_ii ≥ c/32` on `A_{ρ/4} ∩ S_{w₂}`. -/
theorem step1 {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) {c CK ρ : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hG : RealDiag b r m c CK) {k : Dir → ℂ}
    (hk : k ∈ awayA (ρ / 4) ∩ stripS (w2c r c ρ)) (i : Dir) :
    c / 32 ≤ (Ghat b r m k i i).re := by
  set s := w2c r c ρ
  have hs := w2c_pos (r := r) hc hρ
  have hs1 : s ≤ ρ / 128 := min_le_left _ _
  have hs2 : s ≤ c * (ρ / 64) / (64 * M1c r ρ) := min_le_right _ _
  have hM : 0 < M1c r ρ := by have := CE_pos r; unfold M1c; positivity
  have hy : ∀ α, |(k α).im| ≤ s := fun α => (hk.2 α).le
  have hR : (0 : ℝ) < ρ / 64 := by positivity
  have hp : ∀ t : ℂ, ‖t‖ < ρ / 64 → InDm b m (realK (fun α => (k α).re) +
      t • lineDir (fun α => (k α).im) s) ∧ mnorm (Ghat b r m (realK (fun α => (k α).re) +
      t • lineDir (fun α => (k α).im) s)) ≤ M1c r ρ := fun t ht => by
    have hmem := line_mem hk.1 hs hy ht (a' := ρ / 8) (by linarith)
    have := partE hb hb3 hr (a := ρ / 8) (by positivity) (by linarith) m
      (k := realK (fun α => (k α).re) + t • lineDir (fun α => (k α).im) s)
      ⟨hmem.1, fun β => by have := hmem.2 β; linarith⟩
    exact this
  have hlip := lip_line (f := fun k => Ghat b r m k i i) hR
    (fun t ht => holoAt_ghat r m (hp t ht).1 i i)
    (fun t ht => (Lib.Misc.norm_entry_le_mnorm _ i i).trans (hp t ht).2)
    (t := (s : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; linarith)
  rw [← k_eq_line k hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hlip
  have hx : hsq (fun α => (k α).re) ≠ 0 := by
    have h1 := hsq_awayA (by positivity) (realK_awayA hk.1)
    have h0 : 0 < 4 * (ρ / 4) ^ 2 / Real.pi ^ 2 := by have := Real.pi_pos; positivity
    exact ne_of_gt (lt_of_lt_of_le h0 h1)
  obtain ⟨-, hx1, -⟩ := hG _ hx i
  have h16 := Lib.Misc.hsq_le (fun α => (k α).re)
  have hx2 : c / 16 ≤ c / hsq (fun α => (k α).re) :=
    div_le_div_of_nonneg_left hc.le (lt_of_le_of_ne (Lib.Misc.hsq_nonneg _) (Ne.symm hx)) h16
  have h3 : 2 * M1c r ρ / (ρ / 64) * s ≤ c / 32 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    rw [le_div_iff₀ (by positivity)] at hs2
    nlinarith
  have h3' : 2 * M1c r ρ / (ρ / 64) * w2c r c ρ ≤ c / 32 := h3
  have h4 := Complex.re_le_norm (Ghat b r m (realK fun α => (k α).re) i i - Ghat b r m k i i)
  rw [Complex.sub_re, norm_sub_rev] at h4
  linarith

/-- `s(k) = Σ_i ȟ_i(k)²/Ĝ_ii(k)`. -/
def sfun (b r m : ℕ) (k : Dir → ℂ) : ℂ := ∑ i, hcheck k i ^ 2 / Ghat b r m k i i

theorem exp_half_lt : Real.exp (1 / 2) < 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem norm_hcheck_le4 {k : Dir → ℂ} (hk : ∀ α, |(k α).im| ≤ 1) (i : Dir) :
    ‖hcheck k i‖ ≤ 4 := by
  unfold hcheck
  rw [norm_mul, Complex.norm_two]
  have h1 := norm_sin_le_exp (k i / 2)
  have h2 : |(k i / 2).im| ≤ 1 / 2 := by
    rw [Complex.div_ofNat_im, abs_div]; norm_num; linarith [hk i]
  have h3 : Real.exp |(k i / 2).im| ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h2
  linarith [exp_half_lt]

/-- `M₂ = 2048/c`. -/
def M2c (c : ℝ) : ℝ := 2048 / c

theorem w2c_le {r : ℕ} {c ρ : ℝ} : w2c r c ρ ≤ ρ / 128 := min_le_left _ _

/-- Bounds and holomorphy of `s` on `A_{ρ/4} ∩ S_{w₂}`. -/
theorem sfun_facts {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    {c CK ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hG : RealDiag b r m c CK)
    {k : Dir → ℂ} (hk : k ∈ awayA (ρ / 4) ∩ stripS (w2c r c ρ)) :
    InDm b m k ∧ (∀ i, c / 32 ≤ (Ghat b r m k i i).re) ∧ ‖sfun b r m k‖ ≤ M2c c ∧
      DifferentiableAt ℂ (sfun b r m) k := by
  have hw := w2c_le (r := r) (c := c) (ρ := ρ)
  have hD := (partE hb hb3 hr (a := ρ / 4) (by positivity) (by linarith) m
    ⟨hk.1, fun β => by have := hk.2 β; linarith⟩).1
  have h1 := step1 hb hb3 hr m hc hρ hρ1 hG hk
  have hg : ∀ i, c / 32 ≤ ‖Ghat b r m k i i‖ := fun i => (h1 i).trans (Complex.re_le_norm _)
  have hne : ∀ i, Ghat b r m k i i ≠ 0 := fun i h0 => by
    have := hg i; rw [h0, norm_zero] at this; linarith
  refine ⟨hD, h1, ?_, ?_⟩
  · unfold sfun M2c
    refine (norm_sum_le _ _).trans ?_
    have hh : ∀ i, ‖hcheck k i‖ ≤ 4 := norm_hcheck_le4 fun α => by
      have := hk.2 α; linarith
    calc _ ≤ ∑ _i : Dir, 512 / c := Finset.sum_le_sum fun i _ => by
          rw [norm_div, norm_pow, div_le_div_iff₀ (by linarith [hg i]) hc]
          have := hh i; have := hg i
          have h16 : ‖hcheck k i‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (hcheck k i)]
          nlinarith
      _ = 2048 / c := by rw [Finset.sum_const, Lib.Misc.card_dir]; simp; ring
  · have hd : ∀ i ∈ (Finset.univ : Finset Dir),
        DifferentiableAt ℂ (fun k => hcheck k i ^ 2 * (Ghat b r m k i i)⁻¹) k := fun i _ =>
      (((differentiable_hcheck i) k).pow 2).mul
        (DifferentiableAt.inv (h := fun k => Ghat b r m k i i) (holoAt_ghat r m hD i i) (hne i))
    unfold sfun
    simp only [div_eq_mul_inv]
    exact DifferentiableAt.fun_sum hd

/-- `s₀ = (ρ²/π²)²/C`. -/
def s0c (CK ρ : ℝ) : ℝ := (ρ ^ 2 / Real.pi ^ 2) ^ 2 / CK

/-- `s ≥ |h|⁴/C ≥ s₀` at real points of `A_{ρ/2}`. -/
theorem sfun_real {b r m : ℕ} {c CK ρ : ℝ} (hc : 0 < c) (hCK : 0 < CK) (hρ : 0 < ρ)
    (hG : RealDiag b r m c CK) {x : Dir → ℝ} (hx : realK x ∈ awayA (ρ / 2)) :
    s0c CK ρ ≤ (sfun b r m (realK x)).re := by
  have hpi := Real.pi_pos
  have hq := hsq_awayA (by positivity) hx
  have hq0 : 0 < hsq x := lt_of_lt_of_le (by positivity) hq
  have hterm : ∀ i, 4 * Real.sin (x i / 2) ^ 2 * hsq x / CK ≤
      (hcheck (realK x) i ^ 2 / Ghat b r m (realK x) i i).re := by
    intro i
    obtain ⟨him, hlo, hhi⟩ := hG x hq0.ne' i
    set γ := (Ghat b r m (realK x) i i).re
    have hγ : Ghat b r m (realK x) i i = (γ : ℂ) := Complex.ext rfl (by simp [him])
    have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hlo
    have hh : hcheck (realK x) i = ((2 * Real.sin (x i / 2) : ℝ) : ℂ) := by
      simp [hcheck, realK, Complex.ofReal_sin]
    rw [hγ, hh, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [le_div_iff₀ hγ0]
    have : γ * hsq x ≤ CK := by rw [le_div_iff₀ hq0] at hhi; linarith
    have h4 : 0 ≤ 4 * Real.sin (x i / 2) ^ 2 := by positivity
    calc 4 * Real.sin (x i / 2) ^ 2 * hsq x / CK * γ =
          4 * Real.sin (x i / 2) ^ 2 * (γ * hsq x) / CK := by ring
      _ ≤ 4 * Real.sin (x i / 2) ^ 2 * CK / CK := by gcongr
      _ = (2 * Real.sin (x i / 2)) ^ 2 := by field_simp; ring
  unfold sfun
  rw [Complex.re_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => hterm i)
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Lib.Misc.hsq_eq]
  unfold s0c
  have : ρ ^ 2 / Real.pi ^ 2 ≤ hsq x := by
    have e : 4 * (ρ / 2) ^ 2 / Real.pi ^ 2 = ρ ^ 2 / Real.pi ^ 2 := by ring
    linarith
  have h0 : 0 ≤ ρ ^ 2 / Real.pi ^ 2 := by positivity
  rw [sq]
  exact div_le_div_of_nonneg_right (mul_le_mul this this h0 hq0.le) hCK.le

/-- `w₃ = min(w₂/2, s₀w₂/(4M₂))`. -/
def w3c (r : ℕ) (c CK ρ : ℝ) : ℝ := min (w2c r c ρ / 2) (s0c CK ρ * w2c r c ρ / (4 * M2c c))

/-- Step 2: `Re s ≥ s₀/2` on `A_{ρ/2} ∩ S_{w₃}`. -/
theorem step2 {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) {c CK ρ : ℝ}
    (hc : 0 < c) (hCK : 0 < CK) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hG : RealDiag b r m c CK)
    {k : Dir → ℂ} (hk : k ∈ awayA (ρ / 2) ∩ stripS (w3c r c CK ρ)) :
    s0c CK ρ / 2 ≤ (sfun b r m k).re := by
  set s := w3c r c CK ρ
  have hw2 := w2c_pos (r := r) hc hρ
  have hw2le := w2c_le (r := r) (c := c) (ρ := ρ)
  have hs0 : 0 < s0c CK ρ := by have := Real.pi_pos; unfold s0c; positivity
  have hM2 : 0 < M2c c := by unfold M2c; positivity
  have hs : 0 < s := by unfold s w3c; positivity
  have hs1 : s ≤ w2c r c ρ / 2 := min_le_left _ _
  have hs2 : s ≤ s0c CK ρ * w2c r c ρ / (4 * M2c c) := min_le_right _ _
  have hy : ∀ α, |(k α).im| ≤ s := fun α => (hk.2 α).le
  have hp : ∀ t : ℂ, ‖t‖ < w2c r c ρ → _ := fun t ht =>
    sfun_facts hb hb3 hr m hc hρ hρ1 hG (line_mem hk.1 hs hy ht (a' := ρ / 4) (by linarith))
  have hlip := lip_line (f := sfun b r m) hw2 (fun t ht => (hp t ht).2.2.2)
    (fun t ht => (hp t ht).2.2.1)
    (t := (s : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; linarith)
  rw [← k_eq_line k hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hlip
  have hx := sfun_real (b := b) (r := r) (m := m) hc hCK hρ hG (realK_awayA hk.1)
  have h3 : 2 * M2c c / w2c r c ρ * s ≤ s0c CK ρ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hw2]
    rw [le_div_iff₀ (by positivity)] at hs2
    nlinarith
  have h3' : 2 * M2c c / w2c r c ρ * w3c r c CK ρ ≤ s0c CK ρ / 2 := h3
  have h4 := Complex.re_le_norm (sfun b r m (realK fun α => (k α).re) - sfun b r m k)
  rw [Complex.sub_re, norm_sub_rev] at h4
  linarith

end YMFlow.M1.Analytic
