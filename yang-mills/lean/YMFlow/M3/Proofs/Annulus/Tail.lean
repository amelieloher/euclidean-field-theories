module

public import YMFlow.M3.Proofs.Annulus.LatSum
public import YMFlow.Lib.Series.Series02
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# l.annulus, helper: the tails (B:974-975)

Two weights `a(s)`, `a'(s')` with `Σ|a|e^{c d} ≤ A` (the exponential decay of the vertices in the size `d` of the
configuration) and lattice lines `L(s,s',v)` of polynomial growth `K(1 + R + d + d')^m`, vanishing unless the
separation `|v + c(s,s')| ≤ κ(R + d + d')`: the triple sum converges absolutely and is `O(R^{m+4})`; the part where a
weight `w ∈ [0,1]` vanishes unless `R ≤ κ(d + d')` (large offsets) is `O(R⁻¹)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {ι₁ ι₂ : Type}

/-- The sum over the translations at fixed shapes. -/
lemma sum_v_le {L : Pt ℤ → ℝ} {c : Dir → ℝ} {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : ∀ v, |L v| ≤ B)
    (hS : ∀ v, L v ≠ 0 → ‖ptR v + c‖ ≤ ρ) : Summable (fun v => |L v|) ∧ ∑' v, |L v| ≤ (2 * ρ + 1) ^ 4 * B := by
  have hz : ∀ v ∉ box ρ c, |L v| = 0 := fun v hv => by
    by_contra h
    refine hv (mem_box.2 fun k => ?_)
    have := (norm_le_pi_norm (ptR v + c) k).trans (hS v fun h0 => h (by rw [h0, abs_zero]))
    rwa [Real.norm_eq_abs, Pi.add_apply] at this
  have hs : Summable (fun v => |L v|) := summable_of_ne_finset_zero hz
  refine ⟨hs, ?_⟩
  rw [tsum_eq_sum hz]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  calc ∑ v ∈ box ρ c, |L v| ≤ ∑ _v ∈ box ρ c, B := Finset.sum_le_sum fun v _ => hB v
    _ = (box ρ c).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ρ + 1) ^ 4 * B := mul_le_mul_of_nonneg_right (card_box hρ c) hB0

/-- The data of a tail estimate. -/
structure TailData (ι₁ ι₂ : Type) where
  a : ι₁ → ℝ
  a' : ι₂ → ℝ
  d : ι₁ → ℝ
  d' : ι₂ → ℝ
  cv : ι₁ → ι₂ → Dir → ℝ
  hd : ∀ s, 0 ≤ d s
  hd' : ∀ s, 0 ≤ d' s

variable (T : TailData ι₁ ι₂)

/-- **The triple sum**: `Σ|a a' L| ≤ K D A A' (1 + R)^{m+4}`, absolutely convergent. -/
theorem tail_total {c : ℝ} (hc : 0 < c) {A A' : ℝ}
    (ha : Summable fun s => |T.a s| * Real.exp (c * T.d s)) (hA : ∑' s, |T.a s| * Real.exp (c * T.d s) ≤ A)
    (ha' : Summable fun s => |T.a' s| * Real.exp (c * T.d' s)) (hA' : ∑' s, |T.a' s| * Real.exp (c * T.d' s) ≤ A')
    (m : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R K : ℝ), 0 ≤ R → 0 ≤ K → ∀ L : (ι₁ × ι₂) × Pt ℤ → ℝ,
      (∀ p, |L p| ≤ K * (1 + R + T.d p.1.1 + T.d' p.1.2) ^ m) →
      (∀ p, L p ≠ 0 → ‖ptR p.2 + T.cv p.1.1 p.1.2‖ ≤ κ * (R + T.d p.1.1 + T.d' p.1.2)) →
      Summable (fun p => |T.a p.1.1 * T.a' p.1.2 * L p|) ∧
      ∑' p, |T.a p.1.1 * T.a' p.1.2 * L p| ≤ D * K * (1 + R) ^ (m + 4) * A * A' := by
  obtain ⟨D, hD0, hD⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc (m + 4)
  refine ⟨(3 * κ) ^ 4 * D, by positivity, fun R K hR hK L hP hS => ?_⟩
  set f : (ι₁ × ι₂) × Pt ℤ → ℝ := fun p => |T.a p.1.1 * T.a' p.1.2 * L p|
  have hf0 : ∀ p, 0 ≤ f p := fun p => abs_nonneg _
  set g : ι₁ × ι₂ → ℝ := fun ss => (3 * κ) ^ 4 * D * K * (1 + R) ^ (m + 4) *
    (|T.a ss.1| * Real.exp (c * T.d ss.1)) * (|T.a' ss.2| * Real.exp (c * T.d' ss.2))
  have hin : ∀ ss : ι₁ × ι₂, Summable (fun v => f (ss, v)) ∧ ∑' v, f (ss, v) ≤ g ss := by
    intro ss
    set V := T.d ss.1 + T.d' ss.2
    have hV : 0 ≤ V := add_nonneg (T.hd _) (T.hd' _)
    have hρ : 0 ≤ κ * (R + V) := by positivity
    have key := sum_v_le (L := fun v => T.a ss.1 * T.a' ss.2 * L (ss, v)) (c := T.cv ss.1 ss.2)
      (B := |T.a ss.1| * |T.a' ss.2| * (K * (1 + R + V) ^ m)) hρ (fun v => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hP (ss, v)).trans (le_of_eq (by simp only [V]; ring)))
          (by positivity))
      (fun v hv => (hS (ss, v) fun h => hv (by simp [h])).trans (le_of_eq (by simp only [V]; ring)))
    refine ⟨key.1, key.2.trans ?_⟩
    have e1 : 2 * (κ * (R + V)) + 1 ≤ 3 * κ * (1 + R + V) := by nlinarith
    have e2 : (1 + R + V) ≤ (1 + R) * (1 + V) := by nlinarith
    have e3 : (2 * (κ * (R + V)) + 1) ^ 4 * (1 + R + V) ^ m ≤ (3 * κ) ^ 4 * ((1 + R) ^ (m + 4) * (1 + V) ^ (m + 4)) := by
      calc (2 * (κ * (R + V)) + 1) ^ 4 * (1 + R + V) ^ m ≤ (3 * κ * (1 + R + V)) ^ 4 * (1 + R + V) ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e1 4) (by positivity)
        _ = (3 * κ) ^ 4 * (1 + R + V) ^ (m + 4) := by ring
        _ ≤ (3 * κ) ^ 4 * ((1 + R) * (1 + V)) ^ (m + 4) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e2 _) (by positivity)
        _ = (3 * κ) ^ 4 * ((1 + R) ^ (m + 4) * (1 + V) ^ (m + 4)) := by rw [mul_pow (1 + R) (1 + V)]
    have e4 := hD V hV
    have e5 : Real.exp (c * V) = Real.exp (c * T.d ss.1) * Real.exp (c * T.d' ss.2) := by
      rw [← Real.exp_add]; congr 1; simp only [V]; ring
    calc (2 * (κ * (R + V)) + 1) ^ 4 * (|T.a ss.1| * |T.a' ss.2| * (K * (1 + R + V) ^ m))
        = |T.a ss.1| * |T.a' ss.2| * K * ((2 * (κ * (R + V)) + 1) ^ 4 * (1 + R + V) ^ m) := by ring
      _ ≤ |T.a ss.1| * |T.a' ss.2| * K * ((3 * κ) ^ 4 * ((1 + R) ^ (m + 4) * (D * Real.exp (c * V)))) :=
          mul_le_mul_of_nonneg_left (e3.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left e4 (by positivity)) (by positivity))) (by positivity)
      _ = g ss := by simp only [g]; rw [e5]; ring
  have hg : Summable g := by
    have := (summable_mul_of_summable_norm (f := fun s => |T.a s| * Real.exp (c * T.d s))
      (g := fun s => |T.a' s| * Real.exp (c * T.d' s))
      (ha.congr fun s => (Real.norm_of_nonneg (by positivity)).symm)
      (ha'.congr fun s => (Real.norm_of_nonneg (by positivity)).symm))
    exact (this.mul_left ((3 * κ) ^ 4 * D * K * (1 + R) ^ (m + 4))).congr fun ss => by simp only [g]; ring
  have hsum : Summable f := (summable_prod_of_nonneg hf0).2 ⟨fun ss => (hin ss).1,
    hg.of_nonneg_of_le (fun ss => tsum_nonneg fun v => hf0 _) fun ss => (hin ss).2⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' fun ss => (hin ss).1]
  have hin_s : Summable fun ss => ∑' v, f (ss, v) :=
    hg.of_nonneg_of_le (fun ss => tsum_nonneg fun v => hf0 _) fun ss => (hin ss).2
  have hna : Summable fun s => ‖|T.a s| * Real.exp (c * T.d s)‖ :=
    ha.congr fun s => (Real.norm_of_nonneg (by positivity)).symm
  have hna' : Summable fun s => ‖|T.a' s| * Real.exp (c * T.d' s)‖ :=
    ha'.congr fun s => (Real.norm_of_nonneg (by positivity)).symm
  have hprod := tsum_mul_tsum_of_summable_norm hna hna'
  have hA0 : 0 ≤ ∑' s, |T.a s| * Real.exp (c * T.d s) := tsum_nonneg fun s => by positivity
  have hA0' : 0 ≤ ∑' s, |T.a' s| * Real.exp (c * T.d' s) := tsum_nonneg fun s => by positivity
  calc ∑' ss, ∑' v, f (ss, v) ≤ ∑' ss, g ss := Summable.tsum_le_tsum (fun ss => (hin ss).2) hin_s hg
    _ = (3 * κ) ^ 4 * D * K * (1 + R) ^ (m + 4) *
        ((∑' s, |T.a s| * Real.exp (c * T.d s)) * (∑' s, |T.a' s| * Real.exp (c * T.d' s))) := by
        rw [hprod, ← tsum_mul_left]; exact tsum_congr fun ss => by simp only [g]; ring
    _ ≤ (3 * κ) ^ 4 * D * K * (1 + R) ^ (m + 4) * (A * A') :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hA' hA0' (hA0.trans hA)) (by positivity)
    _ = (3 * κ) ^ 4 * D * K * (1 + R) ^ (m + 4) * A * A' := by ring

/-- **The tail of large offsets**: if `wL` vanishes unless `R ≤ κ(d + d')`, `Σ|a a' wL| ≤ D K A A'/R`. -/
theorem tail_large {c : ℝ} (hc : 0 < c) {A A' : ℝ}
    (ha : Summable fun s => |T.a s| * Real.exp (c * T.d s)) (hA : ∑' s, |T.a s| * Real.exp (c * T.d s) ≤ A)
    (ha' : Summable fun s => |T.a' s| * Real.exp (c * T.d' s)) (hA' : ∑' s, |T.a' s| * Real.exp (c * T.d' s) ≤ A')
    (m : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R K : ℝ), 0 < R → 0 ≤ K → ∀ L w : (ι₁ × ι₂) × Pt ℤ → ℝ,
      (∀ p, |L p| ≤ K * (1 + R + T.d p.1.1 + T.d' p.1.2) ^ m) → (∀ p, |w p| ≤ 1) →
      (∀ p, L p ≠ 0 → ‖ptR p.2 + T.cv p.1.1 p.1.2‖ ≤ κ * (R + T.d p.1.1 + T.d' p.1.2)) →
      (∀ p, w p * L p ≠ 0 → R ≤ κ * (T.d p.1.1 + T.d' p.1.2)) →
      Summable (fun p => |T.a p.1.1 * T.a' p.1.2 * (w p * L p)|) ∧
      ∑' p, |T.a p.1.1 * T.a' p.1.2 * (w p * L p)| ≤ D * K * A * A' / R := by
  obtain ⟨D, hD0, hD⟩ := tail_total T hc ha hA ha' hA' (m + 1) (κ := κ * (κ + 1)) (by nlinarith)
  refine ⟨D * (κ * (κ + 1) ^ (m + 1)), by positivity, fun R K hR hK L w hP hw hS hZ => ?_⟩
  set K' : ℝ := K * (κ * (κ + 1) ^ (m + 1)) / R
  have hK' : 0 ≤ K' := by positivity
  have hP' : ∀ p, |w p * L p| ≤ K' * (1 + 0 + T.d p.1.1 + T.d' p.1.2) ^ (m + 1) := by
    intro p
    set V := T.d p.1.1 + T.d' p.1.2
    have hV : 0 ≤ V := add_nonneg (T.hd _) (T.hd' _)
    by_cases h0 : w p * L p = 0
    · rw [h0, abs_zero]
      exact mul_nonneg hK' (pow_nonneg (by linarith [T.hd p.1.1, T.hd' p.1.2]) _)
    have hRV := hZ p h0
    have e1 : |w p * L p| ≤ K * (1 + R + V) ^ m := by
      rw [abs_mul]
      calc |w p| * |L p| ≤ 1 * |L p| := mul_le_mul_of_nonneg_right (hw p) (abs_nonneg _)
        _ ≤ K * (1 + R + V) ^ m := by rw [one_mul]; exact (hP p).trans (le_of_eq (by simp only [V]; ring))
    have e2 : 1 + R + V ≤ (κ + 1) * (1 + V) := by nlinarith
    have e3 : R * (1 + R + V) ^ m ≤ κ * (κ + 1) ^ (m + 1) * (1 + V) ^ (m + 1) := by
      calc R * (1 + R + V) ^ m ≤ (κ * (1 + V)) * ((κ + 1) * (1 + V)) ^ m :=
            mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) e2 m) (by positivity) (by positivity)
        _ ≤ (κ * (1 + V)) * ((κ + 1) * (1 + V)) ^ m * (κ + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = κ * (κ + 1) ^ (m + 1) * (1 + V) ^ (m + 1) := by rw [mul_pow]; ring
    calc |w p * L p| ≤ K * (1 + R + V) ^ m := e1
      _ = K * (R * (1 + R + V) ^ m) / R := by field_simp
      _ ≤ K * (κ * (κ + 1) ^ (m + 1) * (1 + V) ^ (m + 1)) / R := by gcongr
      _ = K' * (1 + 0 + T.d p.1.1 + T.d' p.1.2) ^ (m + 1) := by simp only [K', V]; ring
  have hS' : ∀ p, w p * L p ≠ 0 → ‖ptR p.2 + T.cv p.1.1 p.1.2‖ ≤ κ * (κ + 1) * (0 + T.d p.1.1 + T.d' p.1.2) := by
    intro p h0
    have h1 := hS p (right_ne_zero_of_mul h0)
    have h2 := hZ p h0
    have hV : 0 ≤ T.d p.1.1 + T.d' p.1.2 := add_nonneg (T.hd _) (T.hd' _)
    refine h1.trans ?_
    nlinarith
  obtain ⟨hs, hb⟩ := hD 0 K' le_rfl hK' (fun p => w p * L p) hP' hS'
  refine ⟨hs, hb.trans (le_of_eq ?_)⟩
  simp only [K']; ring

/-- A function on the lattice vanishing outside a ball is summable. -/
lemma summable_of_ball {L : Pt ℤ → ℝ} {c : Dir → ℝ} {ρ : ℝ} (hS : ∀ v, ρ < ‖ptR v + c‖ → L v = 0) :
    Summable L := by
  refine summable_of_ne_finset_zero (s := box ρ c) fun v hv => hS v ?_
  by_contra h
  refine hv (mem_box.2 fun k => ?_)
  have := (norm_le_pi_norm (ptR v + c) k).trans (not_lt.1 h)
  rwa [Real.norm_eq_abs, Pi.add_apply] at this

/-- **Splitting the lattice sum** into a part with a smooth function and a tail. -/
lemma split_sum {a : ι₁ → ℝ} {a' : ι₂ → ℝ} {L G Tl : (ι₁ × ι₂) × Pt ℤ → ℝ} (hL : ∀ p, L p = G p + Tl p)
    (hG : ∀ ss, Summable fun v => G (ss, v)) (hGs : Summable fun ss : ι₁ × ι₂ => a ss.1 * a' ss.2 * ∑' v, G (ss, v))
    (hT : Summable fun p => |a p.1.1 * a' p.1.2 * Tl p|) :
    ∑' ss : ι₁ × ι₂, a ss.1 * a' ss.2 * ∑' v, L (ss, v) =
      ∑' ss : ι₁ × ι₂, a ss.1 * a' ss.2 * ∑' v, G (ss, v) + ∑' p, a p.1.1 * a' p.1.2 * Tl p := by
  have hT' : Summable fun p => a p.1.1 * a' p.1.2 * Tl p := Summable.of_abs hT
  have hTin : ∀ ss : ι₁ × ι₂, Summable fun v => a ss.1 * a' ss.2 * Tl (ss, v) := fun ss =>
    hT'.comp_injective (i := fun v : Pt ℤ => (ss, v)) fun v w h => (Prod.mk.inj h).2
  have hTout : Summable fun ss : ι₁ × ι₂ => ∑' v, a ss.1 * a' ss.2 * Tl (ss, v) :=
    Summable.prod (f := fun p : (ι₁ × ι₂) × Pt ℤ => a p.1.1 * a' p.1.2 * Tl p) hT'
  have e1 : ∑' p, a p.1.1 * a' p.1.2 * Tl p = ∑' ss : ι₁ × ι₂, ∑' v, a ss.1 * a' ss.2 * Tl (ss, v) :=
    hT'.tsum_prod' hTin
  rw [e1, ← hGs.tsum_add hTout]
  refine tsum_congr fun ss => ?_
  rcases eq_or_ne (a ss.1 * a' ss.2) 0 with ha | ha
  · rw [ha, zero_mul, zero_mul, zero_add]
    exact (tsum_congr fun v => zero_mul (Tl (ss, v))).trans tsum_zero |>.symm
  have hTv : Summable fun v => Tl (ss, v) := by
    have := (hTin ss).mul_left (a ss.1 * a' ss.2)⁻¹
    refine this.congr fun v => ?_
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have e2 : ∑' v, L (ss, v) = ∑' v, G (ss, v) + ∑' v, Tl (ss, v) := by
    rw [← (hG ss).tsum_add hTv]; exact tsum_congr fun v => hL (ss, v)
  rw [e2, mul_add, tsum_mul_left]

end YMFlow.M3.Proofs.Annulus
