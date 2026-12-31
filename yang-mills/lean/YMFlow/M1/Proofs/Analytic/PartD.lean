module

public import YMFlow.M1.Proofs.Analytic.KA
public import YMFlow.M1.Proofs.Analytic.PartC
import YMFlow.Lib.Misc.Misc11

/-!
# The patched symbol of part (d) (helper of Analytic)

`K_h(k) = K^A_h(k)` on `A_{ϱ/2}`, and `K_h(k) = e^{i(q_i-q_{i'})/2} Ǩ^Δ(q)` with `q = k - 2πn`,
`n = round(Re k/2π)`, elsewhere. Both pieces agree where both are defined (part (c) and (e)), so
`K_h` is holomorphic and bounded on a strip, and it is `2πℤ⁴`-periodic.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- The point of `ℤ⁴` nearest to `Re k/2π`. -/
def nr (k : Dir → ℂ) : Pt ℤ := fun α => round ((k α).re / (2 * Real.pi))

/-- The twisted `Ǩ^Δ`. -/
def KhD (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ := uncheck (KDelta b r m k) k

open Classical in
/-- The patched symbol. -/
def Kpatch (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  if k ∈ awayA (rhoC r / 2) then KhA b r m k else KhD b r m (k - shc (nr k))

theorem shc_re (n : Pt ℤ) (α : Dir) : (shc n α).re = 2 * Real.pi * n α := by simp [shc]

theorem shc_im (n : Pt ℤ) (α : Dir) : (shc n α).im = 0 := by simp [shc]

theorem nr_shift (k : Dir → ℂ) (n : Pt ℤ) : nr (k + shc n) = nr k + n := by
  funext α
  have hpi := Real.pi_pos
  simp only [nr, Pi.add_apply, Complex.add_re, shc_re]
  rw [show ((k α).re + 2 * Real.pi * n α) / (2 * Real.pi) =
    (k α).re / (2 * Real.pi) + ((n α : ℤ) : ℝ) by field_simp, round_add_intCast]

theorem Kpatch_shift {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ) (n : Pt ℤ) :
    Kpatch b r m (k + shc n) = Kpatch b r m k := by
  unfold Kpatch
  rw [nr_shift]
  have e : k + shc n - shc (nr k + n) = k - shc (nr k) := by rw [shc_add]; abel
  by_cases h : k ∈ awayA (rhoC r / 2)
  · rw [if_pos ((awayA_shift k n).2 h), if_pos h, KhA_shift hb]
  · rw [if_neg (fun h' => h ((awayA_shift k n).1 h')), if_neg h, e]

theorem nr_eq {k : Dir → ℂ} {n : Pt ℤ} {ρ : ℝ} (hρ : ρ ≤ Real.pi) (hq : ‖k - shc n‖ < ρ) :
    nr k = n := by
  funext α
  have hpi := Real.pi_pos
  have h1 : |(k α).re - 2 * Real.pi * n α| < Real.pi := by
    have := norm_le_pi_norm (k - shc n) α
    have h2 := Complex.abs_re_le_norm ((k - shc n) α)
    simp only [Pi.sub_apply, Complex.sub_re, shc_re] at h2 this
    linarith
  have h3 : |(k α).re / (2 * Real.pi) - n α| < 1 / 2 := by
    rw [show (k α).re / (2 * Real.pi) - n α = ((k α).re - 2 * Real.pi * n α) / (2 * Real.pi) by
      field_simp, abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity),
      div_lt_iff₀ (by positivity)]
    linarith
  rw [abs_lt] at h3
  unfold nr
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

theorem branch2_mem {k : Dir → ℂ} {ρ W : ℝ} (hρ : 0 < ρ) (hW : W ≤ ρ / 2)
    (h : k ∉ awayA (ρ / 2)) (hk : k ∈ stripS W) : ‖k - shc (nr k)‖ < ρ := by
  rw [pi_norm_lt_iff hρ]
  intro α
  have hd : d2 (k α).re ≤ ρ / 2 := by
    by_contra hc; exact h (mem_awayA_iff.2 ⟨α, lt_of_not_ge hc⟩)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, shc_re, shc_im, sub_zero]
  have : |(k α).re - 2 * Real.pi * (nr k α : ℝ)| = d2 (k α).re := rfl
  rw [this]
  have := hk α
  linarith

theorem KA_eq_KDelta {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    {q : Dir → ℂ} (hq : q ∈ DeltaR (rhoC r)) (hD : InDm b m q) : KA b r m q = KDelta b r m q := by
  obtain ⟨hk1, hΩ, hQ⟩ := deltaR_facts hq
  obtain ⟨-, -, hM, -, hden, -, hquad⟩ := c_point hb hb3 hr m hk1 hΩ hQ
  have hb1 : 1 ≤ b ^ m := Nat.one_le_iff_ne_zero.2 (pow_ne_zero m (by rintro rfl; simp at hb))
  have hP : Pm b m q ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ellC_ne hb m)) (hD 0 (zero_mem_centredCube hb1))
  have hd : denF b r m q ≠ 0 := fun h0 => by
    rw [h0, zero_sub, norm_neg, norm_one] at hden; linarith
  exact (kcheck_M hb r m q hP hM hquad hd).2.symm

theorem KhD_facts {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    {q : Dir → ℂ} (hq : q ∈ DeltaR (rhoC r)) :
    HoloAt (KhD b r m) q ∧ mnorm (KhD b r m q) ≤ 3 * 522 := by
  obtain ⟨hk1, hΩ, hQ⟩ := deltaR_facts hq
  obtain ⟨hw, hT, hM, -, hden, hK, -⟩ := c_point hb hb3 hr m hk1 hΩ hQ
  have hd : denF b r m q ≠ 0 := fun h0 => by
    rw [h0, zero_sub, norm_neg, norm_one] at hden; linarith
  have him : ∀ α, |(q α).im| ≤ 1 := fun α =>
    (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm q α).trans hk1)
  refine ⟨HoloAt.uncheck (F := KDelta b r m) (holoAt_KDelta hb r m hΩ hw hT hM hd), ?_⟩
  exact (mnorm_uncheck_le him _).trans (by linarith)

theorem Kpatch_local {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) {W : ℝ}
    (hW : W ≤ rhoC r / 16) {n : Pt ℤ} {k : Dir → ℂ} (hk : k ∈ stripS W)
    (hq : k - shc n ∈ DeltaR (rhoC r)) : Kpatch b r m k = KhD b r m (k - shc n) := by
  obtain ⟨hρ0, hρ1, -⟩ := rhoC_facts r
  unfold Kpatch
  split_ifs with h
  · have hD : InDm b m k := (partE hb hb3 hr (a := rhoC r / 2) (by positivity) (by linarith) m
      ⟨h, fun β => by have := hk β; linarith⟩).1
    have hD' : InDm b m (k - shc n) := (InDm_shiftC hb m (k - shc n) n).1 (by rwa [sub_add_cancel])
    have e := KhA_shift hb r m (k - shc n) n
    rw [sub_add_cancel] at e
    rw [e]
    unfold KhA KhD
    rw [KA_eq_KDelta hb hb3 hr m hq hD']
  · rw [nr_eq (ρ := rhoC r) (by linarith [Real.pi_gt_three]) hq]

theorem HoloAt.comp_sub {F : (Dir → ℂ) → Matrix Dir Dir ℂ} {k v : Dir → ℂ}
    (hF : HoloAt F (k - v)) : HoloAt (fun k => F (k - v)) k := fun i i' =>
  DifferentiableAt.comp (g := fun k => F k i i') k (hF i i') (differentiableAt_id.sub_const v)

theorem HoloAt.congr {F G : (Dir → ℂ) → Matrix Dir Dir ℂ} {k : Dir → ℂ} (hF : HoloAt F k)
    (h : ∀ᶠ k' in nhds k, G k' = F k') : HoloAt G k := fun i i' =>
  (hF i i').congr_of_eventuallyEq (h.mono fun k' hk' => by show G k' i i' = F k' i i'; rw [hk'])

/-- Holomorphy and the bound of the patched symbol on the strip `S_W`. -/
theorem Kpatch_facts {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) {W B : ℝ}
    (hW : W ≤ rhoC r / 16)
    (hA : ∀ k ∈ awayA (rhoC r / 2) ∩ stripS W, HoloAt (KhA b r m) k ∧ mnorm (KhA b r m k) ≤ B)
    {k : Dir → ℂ} (hk : k ∈ stripS W) :
    HoloAt (Kpatch b r m) k ∧ mnorm (Kpatch b r m k) ≤ max B (3 * 522) := by
  obtain ⟨hρ0, -, -⟩ := rhoC_facts r
  by_cases h : k ∈ awayA (rhoC r / 2)
  · have ev : ∀ᶠ k' in nhds k, Kpatch b r m k' = KhA b r m k' := by
      filter_upwards [(isOpen_awayA _).mem_nhds h] with k' hk'
      unfold Kpatch; rw [if_pos hk']
    refine ⟨HoloAt.congr (hA k ⟨h, hk⟩).1 ev, ?_⟩
    rw [ev.self_of_nhds]; exact (hA k ⟨h, hk⟩).2.trans (le_max_left _ _)
  · set n := nr k
    have hq : k - shc n ∈ DeltaR (rhoC r) := branch2_mem hρ0 (by linarith) h hk
    have hU : IsOpen ({k' : Dir → ℂ | k' - shc n ∈ DeltaR (rhoC r)} ∩ stripS W) :=
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).inter (Lib.Misc.isOpen_stripS W)
    have ev : ∀ᶠ k' in nhds k, Kpatch b r m k' = KhD b r m (k' - shc n) := by
      filter_upwards [hU.mem_nhds ⟨hq, hk⟩] with k' hk'
      exact Kpatch_local hb hb3 hr m hW hk'.2 hk'.1
    obtain ⟨hH, hB⟩ := KhD_facts hb hb3 hr m hq
    refine ⟨HoloAt.congr (HoloAt.comp_sub hH) ev, ?_⟩
    rw [ev.self_of_nhds]; exact hB.trans (le_max_right _ _)

end YMFlow.M1.Analytic
