module

public import YMFlow.M3.Proofs.Generator.Sym
public import YMFlow.Lib.Taylor.Taylor08
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# l.generator, helper: dyadic cutoffs

`ct l` is one on `‖x‖ ≤ 2^l` and zero on `‖x‖ ≥ 2·2^l`; `pct l` is the cutoff of the scale below (zero for `l = 0`)
and `dct l = ct l - pct l` lives on the annulus of the scale `2^l`. For a family of symbols the truncations and the
tails are symbols uniformly in the scale; the annular pieces and the derivatives of negative order of the tails have
the size of the scale at every point (`Sb`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow

/-- The cutoff at the scale `2^l`. -/
def ct (l : ℕ) (x : Dir → ℝ) : ℝ := Lib.Taylor.phi ((2 : ℝ) ^ l)⁻¹ x

/-- The cutoff of the scale below, zero at the first scale. -/
def pct : ℕ → (Dir → ℝ) → ℝ
  | 0 => fun _ => 0
  | l + 1 => ct l

/-- The annular piece. -/
def dct (l : ℕ) (x : Dir → ℝ) : ℝ := ct l x - pct l x

theorem two_pow_pos' (l : ℕ) : (0 : ℝ) < 2 ^ l := by positivity

theorem one_le_two_pow' (l : ℕ) : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)

theorem contDiff_ct (l : ℕ) : ContDiff ℝ ∞ (ct l) := Lib.Taylor.contDiff_phi _

theorem ct_zero {l : ℕ} {x : Dir → ℝ} (h : 2 * 2 ^ l ≤ ‖x‖) : ct l x = 0 :=
  Lib.Taylor.phi_eq_zero (by positivity) (by rwa [div_inv_eq_mul])

theorem ct_one {l : ℕ} {x : Dir → ℝ} (h : ‖x‖ ≤ 2 ^ l) : ct l x = 1 := by
  unfold ct Lib.Taylor.phi
  refine Lib.Taylor.bump_eq_one ?_
  rw [Lib.Taylor.norm_smul_r (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

theorem abs_ct_le (l : ℕ) (x : Dir → ℝ) : |ct l x| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ ct l x from Lib.Taylor.phi_nonneg _ _)]; exact Lib.Taylor.phi_le_one _ _

theorem pct_zero {l : ℕ} {x : Dir → ℝ} (h : 2 * 2 ^ l ≤ ‖x‖) : pct l x = 0 := by
  cases l with
  | zero => rfl
  | succ l => exact ct_zero (by rw [pow_succ] at h; have := two_pow_pos' l; linarith)

/-- The cutoffs are symbols of order zero, uniformly in the scale. -/
theorem sym_ct {ι : Type} (ℓ : ι → ℝ) : Sym (fun p : ι × ℕ => ℓ p.1) 0 0 (fun p => ct p.2) := by
  refine ⟨fun p => contDiff_ct p.2, fun q => max 1 (Lib.Taylor.Mb q * 4 ^ q), fun q => by positivity,
    fun p q x => ?_⟩
  obtain ⟨i, l⟩ := p
  have hl := two_pow_pos' l
  have hx : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg x]
  rw [pow_zero, mul_one, zero_sub]
  dsimp only
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    exact (abs_ct_le l x).trans (le_max_left _ _)
  by_cases h : 2 * 2 ^ l < ‖x‖
  · have : ct l =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact ct_zero (le_of_lt hy)
    rw [(this.iteratedFDeriv ℝ q).eq_of_nhds, iteratedFDeriv_const_of_ne hq.ne', Pi.zero_apply, norm_zero]
    positivity
  · have hM := Lib.Taylor.Mb_nonneg q
    have h1 : 1 + ‖x‖ ≤ 4 * 2 ^ l := by linarith [one_le_two_pow' l, not_lt.mp h]
    calc ‖iteratedFDeriv ℝ q (ct l) x‖ ≤ Lib.Taylor.Mb q * ((2 : ℝ) ^ l)⁻¹ ^ q :=
          Lib.Taylor.norm_iteratedFDeriv_phi_le_Extension (by positivity) q x
      _ ≤ Lib.Taylor.Mb q * (4 ^ q * (1 + ‖x‖) ^ (-(q : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          rw [Real.rpow_neg hx.le, Real.rpow_natCast, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
            inv_mul_le_iff₀ (by positivity), ← mul_pow]
          exact pow_le_pow_left₀ hx.le (by linarith) q
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem sym_pct {ι : Type} (ℓ : ι → ℝ) : Sym (fun p : ι × ℕ => ℓ p.1) 0 0 (fun p => pct p.2) := by
  obtain ⟨K, hK, hb⟩ := (sym_ct ℓ).bound
  refine ⟨fun p => ?_, K, hK, fun p q x => ?_⟩
  · obtain ⟨i, l⟩ := p
    cases l with
    | zero => exact contDiff_const
    | succ l => exact contDiff_ct l
  · obtain ⟨i, l⟩ := p
    have hx : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg x]
    cases l with
    | zero =>
      have : iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x = 0 :=
        congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)) x
      show ‖iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x‖ ≤ _
      rw [this, norm_zero, pow_zero, mul_one]
      exact mul_nonneg (hK q) (by positivity)
    | succ l => exact hb (i, l) q x

theorem sym_dct {ι : Type} (ℓ : ι → ℝ) : Sym (fun p : ι × ℕ => ℓ p.1) 0 0 (fun p => dct p.2) :=
  (sym_ct ℓ).sub (sym_pct ℓ)

variable {ι : Type} {ℓ : ι → ℝ} {e : ℝ} {c : ℕ} {f : ι → (Dir → ℝ) → ℝ}

theorem Sym.cutoff (h : Sym ℓ e c f) {χ : ι × ℕ → (Dir → ℝ) → ℝ} (hχ : Sym (fun p : ι × ℕ => ℓ p.1) 0 0 χ) :
    Sym (fun p : ι × ℕ => ℓ p.1) e c (fun p x => χ p x * f p.1 x) := by
  have := hχ.mul (h.comp (Prod.fst : ι × ℕ → ι))
  simpa only [zero_add] using this

theorem Sym.tail (h : Sym ℓ e c f) : Sym (fun p : ι × ℕ => ℓ p.1) e c (fun p x => f p.1 x - ct p.2 x * f p.1 x) :=
  (h.comp (Prod.fst : ι × ℕ → ι)).sub (h.cutoff (sym_ct ℓ))

/-- The derivatives of the order `q` have the size `2^{ls}` at every point. -/
def Sb (ℓ : ι → ℝ) (s : ℝ) (c q : ℕ) (F : ι × ℕ → (Dir → ℝ) → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i l x, ‖iteratedFDeriv ℝ q (F (i, l)) x‖ ≤ K * ((2 : ℝ) ^ l) ^ s * Lg (ℓ i) (2 ^ l) ^ c

/-- Powers of the logarithm against a power. -/
theorem log_pow_le {δ : ℝ} (hδ : 0 < δ) (c : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, 1 ≤ a → (1 + Real.log a) ^ c ≤ K * a ^ δ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨1, zero_le_one, fun a ha => by rw [pow_zero, one_mul]; exact Real.one_le_rpow ha hδ.le⟩
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hε : 0 < δ / c := by positivity
  refine ⟨(1 + (δ / c)⁻¹) ^ c, by positivity, fun a ha => ?_⟩
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ a) hε
  have h2 : (1 : ℝ) ≤ a ^ (δ / c) := Real.one_le_rpow ha hε.le
  have h3 : 1 + Real.log a ≤ (1 + (δ / c)⁻¹) * a ^ (δ / c) := by
    rw [add_mul, one_mul, inv_mul_eq_div]; linarith
  calc (1 + Real.log a) ^ c ≤ ((1 + (δ / c)⁻¹) * a ^ (δ / c)) ^ c :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg ha]) h3 c
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (a ^ (δ / c)) c, ← Real.rpow_mul (by linarith)]
        congr 2; field_simp

/-- A decaying power with logarithms, beyond the scale `r`. -/
theorem decay_le {s : ℝ} (hs : s < 0) (c : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ r t : ℝ, 1 / 2 ≤ ℓ → 1 ≤ r → r ≤ t →
    (1 + t) ^ s * Lg ℓ t ^ c ≤ K * r ^ s * Lg ℓ r ^ c := by
  obtain ⟨K, hK, h⟩ := log_pow_le (neg_pos.2 hs) c
  refine ⟨K, hK, fun ℓ r t hℓ hr hrt => ?_⟩
  have hr0 : 0 < r := by linarith
  have ha : 1 ≤ t / r := by rwa [le_div_iff₀ hr0, one_mul]
  have h1 := h _ ha
  have h2 := Lg_mul_le hℓ hr0.le ha
  rw [div_mul_cancel₀ _ hr0.ne'] at h2
  have h3 : 1 ≤ Lg ℓ r := one_le_Lg hℓ hr0.le
  have h3' : 1 ≤ Lg ℓ t := one_le_Lg hℓ (by linarith)
  have h4 : (1 + t) ^ s ≤ t ^ s := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hs.le
  have h5 : t ^ s = r ^ s * (t / r) ^ s := by rw [← Real.mul_rpow hr0.le (by positivity), mul_div_cancel₀ _ hr0.ne']
  have h6 : (t / r) ^ s * (t / r) ^ (-s) = 1 := by
    rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
  calc (1 + t) ^ s * Lg ℓ t ^ c ≤ t ^ s * ((1 + Real.log (t / r)) * Lg ℓ r) ^ c := by
        have : (0 : ℝ) ≤ t ^ s := Real.rpow_nonneg (by linarith) s
        gcongr
    _ = r ^ s * (t / r) ^ s * ((1 + Real.log (t / r)) ^ c * Lg ℓ r ^ c) := by rw [h5, mul_pow]
    _ ≤ r ^ s * (t / r) ^ s * (K * (t / r) ^ (-s) * Lg ℓ r ^ c) := by gcongr
    _ = K * r ^ s * Lg ℓ r ^ c * ((t / r) ^ s * (t / r) ^ (-s)) := by ring
    _ = _ := by rw [h6, mul_one]

/-- The derivatives of negative order of the tail have the size of the scale. -/
theorem Sym.sb_tail (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) {q : ℕ} (hq : e - q < 0) :
    Sb ℓ (e - q) c q (fun p x => f p.1 x - ct p.2 x * f p.1 x) := by
  obtain ⟨K, hK, hb⟩ := h.tail.bound
  obtain ⟨K', hK', hd⟩ := decay_le hq c
  refine ⟨K q * K', mul_nonneg (hK q) hK', fun i l x => ?_⟩
  have hl := one_le_two_pow' l
  have h0 := one_le_Lg (hℓ i) (two_pow_pos' l).le
  by_cases hx : ‖x‖ < 2 ^ l
  · have : (fun x => f i x - ct l x * f i x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [ct_one (le_of_lt hy), one_mul, sub_self]
    have e0 : iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x = 0 :=
      congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)) x
    dsimp only
    rw [(this.iteratedFDeriv ℝ q).eq_of_nhds, e0, norm_zero]
    have := hK q
    positivity
  · refine (hb (i, l) q x).trans ?_
    have := hd (ℓ i) (2 ^ l) ‖x‖ (hℓ i) hl (not_lt.mp hx)
    calc _ = K q * ((1 + ‖x‖) ^ (e - q) * Lg (ℓ i) ‖x‖ ^ c) := by ring
      _ ≤ K q * (K' * ((2 : ℝ) ^ l) ^ (e - q) * Lg (ℓ i) (2 ^ l) ^ c) := mul_le_mul_of_nonneg_left this (hK q)
      _ = _ := by ring

/-- Comparable bases have comparable powers (the annulus). -/
theorem ann_rpow (l : ℕ) {t : ℝ} (h1 : 2 ^ l ≤ 2 * t) (h2 : t ≤ 3 * 2 ^ l) (p : ℝ) :
    t ^ p ≤ 3 ^ |p| * ((2 : ℝ) ^ l) ^ p := by
  have hl := two_pow_pos' l
  have ht : 0 < t := by linarith
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← Real.mul_rpow (by norm_num) hl.le]
    exact Real.rpow_le_rpow ht.le h2 hp
  · calc t ^ p ≤ (3⁻¹ * 2 ^ l) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) hl.le, abs_of_nonpos hp, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num)]

/-- All derivatives of the annular piece have the size of the scale. -/
theorem Sym.sb_dct (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) (q : ℕ) :
    Sb ℓ (e - q) c q (fun p x => dct p.2 x * f p.1 x) := by
  obtain ⟨K, hK, hb⟩ := (h.cutoff (sym_dct ℓ)).bound
  have hlog : (0 : ℝ) ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  refine ⟨K q * 3 ^ |e - q| * (1 + Real.log 2) ^ c, by have := hK q; positivity, fun i l x => ?_⟩
  have hl := one_le_two_pow' l
  have h0 := one_le_Lg (hℓ i) (two_pow_pos' l).le
  have hz : ∀ U : Set (Dir → ℝ), IsOpen U → x ∈ U → (∀ y ∈ U, dct l y = 0) →
      ‖iteratedFDeriv ℝ q (fun x => dct l x * f i x) x‖ ≤
        K q * 3 ^ |e - q| * (1 + Real.log 2) ^ c * ((2 : ℝ) ^ l) ^ (e - q) * Lg (ℓ i) (2 ^ l) ^ c := by
    intro U hU hxU hy
    have : (fun x => dct l x * f i x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hxU] with y hyU
      rw [hy y hyU, zero_mul]
    have e0 : iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x = 0 :=
      congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)) x
    rw [(this.iteratedFDeriv ℝ q).eq_of_nhds, e0, norm_zero]
    have := hK q
    positivity
  by_cases h1 : 2 * 2 ^ l < ‖x‖
  · refine hz _ (isOpen_lt continuous_const continuous_norm) h1 fun y hy => ?_
    rw [dct, ct_zero (le_of_lt hy), pct_zero (le_of_lt hy), sub_zero]
  by_cases h2 : 2 ^ l ≤ 2 * (1 + ‖x‖)
  · refine (hb (i, l) q x).trans ?_
    have h3 := ann_rpow l h2 (by linarith [not_lt.mp h1]) (e - q)
    have h4 : Lg (ℓ i) ‖x‖ ≤ (1 + Real.log 2) * Lg (ℓ i) (2 ^ l) :=
      (Lg_mono (norm_nonneg x) (not_lt.mp h1)).trans (Lg_mul_le (hℓ i) (by positivity) one_le_two)
    have h5 := one_le_Lg (hℓ i) (norm_nonneg x)
    have h6 := hK q
    calc K q * (1 + ‖x‖) ^ (e - q) * Lg (ℓ i) ‖x‖ ^ c
        ≤ K q * (3 ^ |e - q| * ((2 : ℝ) ^ l) ^ (e - q)) * ((1 + Real.log 2) * Lg (ℓ i) (2 ^ l)) ^ c := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · cases l with
    | zero => exact absurd (by linarith [norm_nonneg x] : (2 : ℝ) ^ 0 ≤ 2 * (1 + ‖x‖)) h2
    | succ l =>
      have h3 : ‖x‖ < 2 ^ l := by rw [pow_succ] at h2; linarith [not_le.mp h2]
      refine hz _ (isOpen_lt continuous_norm continuous_const) h3 fun y hy => ?_
      have hy' : ‖y‖ < 2 ^ l := hy
      rw [dct, ct_one (by rw [pow_succ]; linarith [two_pow_pos' l]), show pct (l + 1) y = ct l y from rfl,
        ct_one hy'.le, sub_self]

end YMFlow.M3.Proofs.Generator
