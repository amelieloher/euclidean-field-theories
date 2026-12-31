module

public import YMFlow.M3.Proofs.Generator.Dyad
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# l.generator, helper: the sum of a dyadic family of negative order

The sum over the scales of a dyadic family of the order `S < 0` is a family of symbols of the order `S`, and the sum
of the absolute values has the bound of the order `S`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow

/-- The term of the scale `l` seen from the radius `t`. -/
def gt (s : ℝ) (c : ℕ) (ℓ t : ℝ) (l : ℕ) : ℝ :=
  if t ≤ 5 * 2 ^ l then ((2 : ℝ) ^ l) ^ s * Lg ℓ (2 ^ l) ^ c else 0

theorem gt_nonneg {s : ℝ} {c : ℕ} {ℓ t : ℝ} (hℓ : 1 / 2 ≤ ℓ) (l : ℕ) : 0 ≤ gt s c ℓ t l := by
  have := one_le_Lg hℓ (two_pow_pos' l).le
  unfold gt; split_ifs <;> positivity

/-- The geometric sum over the scales `2^l ≥ t/5`. -/
theorem geo_le {s : ℝ} (hs : s < 0) (c : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ t : ℝ, 1 / 2 ≤ ℓ → 1 ≤ t →
    Summable (gt s c ℓ t) ∧ ∑' l, gt s c ℓ t l ≤ K * t ^ s * Lg ℓ t ^ c := by
  obtain ⟨K, hK, hlog⟩ := log_pow_le (show 0 < -s / 2 by linarith) c
  set β : ℝ := 2 ^ (s / 2) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨K * 5 ^ (-s) * (1 - β)⁻¹, by have : 0 < 1 - β := sub_pos.2 hβ1; positivity, fun ℓ t hℓ ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hLt := one_le_Lg hℓ ht0.le
  have hex : ∃ l : ℕ, t ≤ 5 * 2 ^ l := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, by linarith [two_pow_pos' n]⟩
  classical
  set l₀ := Nat.find hex with hl₀
  have hl₀' : t ≤ 5 * 2 ^ l₀ := Nat.find_spec hex
  set M : ℝ := K * 5 ^ (-s) * t ^ s * Lg ℓ t ^ c with hM
  have hM0 : 0 ≤ M := by positivity
  let u : ℕ → ℝ := fun l => if l₀ ≤ l then M * β ^ (l - l₀) else 0
  have hu : HasSum u (M * (1 - β)⁻¹) := by
    refine ((add_left_injective l₀).hasSum_iff (f := u) fun l hl => ?_).1 ?_
    · refine if_neg fun h => hl ⟨l - l₀, ?_⟩
      exact Nat.sub_add_cancel h
    · have : u ∘ (fun k => k + l₀) = fun k => M * β ^ k := by
        funext k; simp [u]
      rw [this]
      exact (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left M
  have hle : ∀ l, gt s c ℓ t l ≤ u l := by
    intro l
    by_cases h : t ≤ 5 * 2 ^ l
    · have hl : l₀ ≤ l := Nat.find_min' hex h
      have h2l := two_pow_pos' l
      simp only [gt, if_pos h, u, if_pos hl]
      set a : ℝ := 5 * 2 ^ l / t with ha
      have ha1 : 1 ≤ a := by rwa [ha, le_div_iff₀ ht0, one_mul]
      have ha0 : 0 < a := by linarith
      have e1 : (2 : ℝ) ^ l = 5⁻¹ * (a * t) := by rw [ha]; field_simp
      have h1 : Lg ℓ (2 ^ l) ≤ (1 + Real.log a) * Lg ℓ t :=
        (Lg_mono h2l.le (show (2 : ℝ) ^ l ≤ a * t by rw [ha, div_mul_cancel₀ _ ht0.ne']; linarith)).trans
          (Lg_mul_le hℓ ht0.le ha1)
      have h2 := hlog a ha1
      have h3 := one_le_Lg hℓ h2l.le
      have e2 : ((2 : ℝ) ^ l) ^ s = 5 ^ (-s) * (a ^ s * t ^ s) := by
        rw [e1, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow ha0.le ht0.le,
          Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      have e3 : a ^ s * a ^ (-s / 2) = a ^ (s / 2) := by rw [← Real.rpow_add ha0]; congr 1; ring
      have h4 : a ^ (s / 2) ≤ β ^ (l - l₀) := by
        have h5 : (2 : ℝ) ^ (l - l₀) ≤ a := by
          rw [ha, le_div_iff₀ ht0]
          have : (2 : ℝ) ^ l = 2 ^ (l - l₀) * 2 ^ l₀ := by rw [← pow_add, Nat.sub_add_cancel hl]
          rw [this]; nlinarith [two_pow_pos' (l - l₀)]
        calc a ^ (s / 2) ≤ ((2 : ℝ) ^ (l - l₀)) ^ (s / 2) :=
              Real.rpow_le_rpow_of_nonpos (two_pow_pos' _) h5 (by linarith)
          _ = _ := by rw [hβ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
      calc ((2 : ℝ) ^ l) ^ s * Lg ℓ (2 ^ l) ^ c ≤ ((2 : ℝ) ^ l) ^ s * ((1 + Real.log a) * Lg ℓ t) ^ c := by gcongr
        _ ≤ ((2 : ℝ) ^ l) ^ s * (K * a ^ (-s / 2) * Lg ℓ t ^ c) := by rw [mul_pow]; gcongr
        _ = M * (a ^ s * a ^ (-s / 2)) := by rw [e2, hM]; ring
        _ ≤ M * β ^ (l - l₀) := by rw [e3]; gcongr
    · simp only [gt, if_neg h, u]
      split_ifs <;> positivity
  have hsum := Summable.of_nonneg_of_le (gt_nonneg hℓ) hle hu.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hle hu.summable).trans (by rw [hu.tsum_eq, hM]; exact le_of_eq (by ring))⟩

theorem Lg_one_add_le {ℓ r : ℝ} (hℓ : 1 / 2 ≤ ℓ) (hr : 0 ≤ r) : Lg ℓ (1 + r) ≤ 2 * Lg ℓ r := by
  have b2 := one_le_Lg hℓ hr
  have b3 : Real.log (2 + (1 + r)) ≤ Real.log 2 + Real.log (2 + r) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have b4 := Real.log_two_lt_d9
  unfold Lg at b2 ⊢; linarith

variable {ι : Type} {ℓ : ι → ℝ} {S : ℝ} {c : ℕ} {P : ι × ℕ → (Dir → ℝ) → ℝ}

/-- The derivatives of a dyadic family, with the support. -/
theorem Dy.le_gt (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Dy ℓ S c P) (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i l x,
    ‖iteratedFDeriv ℝ q (P (i, l)) x‖ ≤ K * gt (S - q) c (ℓ i) (1 + ‖x‖) l := by
  obtain ⟨K, hK, hb⟩ := h.size q
  refine ⟨K, hK, fun i l x => ?_⟩
  by_cases hx : 1 + ‖x‖ ≤ 5 * 2 ^ l
  · rw [gt, if_pos hx, ← mul_assoc]; exact hb i l x
  · have hx' : 4 * 2 ^ l < ‖x‖ := by linarith [one_le_two_pow' l, not_le.mp hx]
    have : P (i, l) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
      exact h.supp i l y (le_of_lt hy)
    have e0 : iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x = 0 :=
      congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)) x
    rw [(this.iteratedFDeriv ℝ q).eq_of_nhds, e0, norm_zero]
    exact mul_nonneg hK (gt_nonneg (hℓ i) l)

/-- **The sum of a dyadic family of negative order.** -/
theorem Dy.sum_neg (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (hS : S < 0) (h : Dy ℓ S c P) :
    Sym ℓ S c (fun i x => ∑' l, P (i, l) x) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, (Summable fun l => |P (i, l) x|) ∧
      ∑' l, |P (i, l) x| ≤ K * (1 + ‖x‖) ^ S * Lg (ℓ i) (1 + ‖x‖) ^ c := by
  choose K hK hb using fun q => h.le_gt hℓ q
  have hSq : ∀ q : ℕ, S - q < 0 := fun q => by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith
  choose G hG hg using fun q => geo_le (hSq q) c
  have h1x : ∀ x : Dir → ℝ, 1 ≤ 1 + ‖x‖ := fun x => by linarith [norm_nonneg x]
  -- the global majorant
  have hglob : ∀ i q l x, ‖iteratedFDeriv ℝ q (P (i, l)) x‖ ≤ K q * gt (S - q) c (ℓ i) 1 l := fun i q l x => by
    refine (hb q i l x).trans (mul_le_mul_of_nonneg_left ?_ (hK q))
    have h5 : (1 : ℝ) ≤ 5 * 2 ^ l := by linarith [one_le_two_pow' l]
    have := one_le_Lg (hℓ i) (two_pow_pos' l).le
    rw [gt, gt, if_pos h5]
    split_ifs
    · exact le_rfl
    · positivity
  have hsm : ∀ i q, Summable fun l => K q * gt (S - q) c (ℓ i) 1 l := fun i q =>
    (hg q (ℓ i) 1 (hℓ i) le_rfl).1.mul_left _
  have hcd : ∀ i, ContDiff ℝ ∞ (fun x => ∑' l, P (i, l) x) := fun i =>
    contDiff_tsum (N := ⊤) (fun l => h.smooth (i, l)) (fun q _ => hsm i q) fun q l x _ => hglob i q l x
  have hd : ∀ i (q : ℕ) x, iteratedFDeriv ℝ q (fun x => ∑' l, P (i, l) x) x =
      ∑' l, iteratedFDeriv ℝ q (P (i, l)) x := fun i q x =>
    iteratedFDeriv_tsum_apply (N := ⊤) (fun l => h.smooth (i, l)) (fun q _ => hsm i q)
      (fun q l x _ => hglob i q l x) (by exact_mod_cast le_top) x
  have hst : ∀ i q x, (Summable fun l => ‖iteratedFDeriv ℝ q (P (i, l)) x‖) ∧
      ∑' l, ‖iteratedFDeriv ℝ q (P (i, l)) x‖ ≤
        K q * G q * (1 + ‖x‖) ^ (S - q) * Lg (ℓ i) (1 + ‖x‖) ^ c := fun i q x => by
    obtain ⟨a1, a2⟩ := hg q (ℓ i) (1 + ‖x‖) (hℓ i) (h1x x)
    have a3 := Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => hb q i l x) (a1.mul_left (K q))
    refine ⟨a3, (a3.tsum_le_tsum (fun l => hb q i l x) (a1.mul_left (K q))).trans ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left a2 (hK q)).trans (le_of_eq (by ring))
  refine ⟨⟨hcd, fun q => K q * G q * 2 ^ c, fun q => by have := hK q; have := hG q; positivity, fun i q x => ?_⟩,
    K 0 * G 0, mul_nonneg (hK 0) (hG 0), fun i x => ?_⟩
  · rw [hd]
    obtain ⟨a1, a2⟩ := hst i q x
    refine (norm_tsum_le_tsum_norm a1).trans (a2.trans ?_)
    have b1 := Lg_one_add_le (hℓ i) (norm_nonneg x)
    have b5 : 0 ≤ Lg (ℓ i) (1 + ‖x‖) := le_trans zero_le_one (one_le_Lg (hℓ i) (by positivity))
    have := hK q; have := hG q
    calc _ ≤ K q * G q * (1 + ‖x‖) ^ (S - q) * (2 * Lg (ℓ i) ‖x‖) ^ c := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · have a := hst i 0 x
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] using a

end YMFlow.M3.Proofs.Generator
