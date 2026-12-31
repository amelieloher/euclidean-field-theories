module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
import Phi44.Proofs.P1.MobLim.Band
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The maximum of the inverse mobility symbol

The estimates of Theorem 13.5, Lemma 13.9 and (e.alphazero) imply the uniform
bound in Step 2 of Theorem E (paper lines 5042–5048).
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.MobLim

private theorem latticeSymbol_le_euclidNorm_sq (p : Fin 4 → ℝ) :
    latticeSymbol p ≤ euclidNorm p ^ 2 := by
  rw [euclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    latticeSymbol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h := Real.sin_sq_le_sq (x := p k / 2)
  rw [← sq_abs, Real.abs_sin_half, Real.sq_sqrt (by linarith [Real.cos_le_one (p k)])] at h
  nlinarith only [h]

private theorem euclidNorm_pos {p : Fin 4 → ℝ} (hp : p ≠ 0) : 0 < euclidNorm p := by
  obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by
    by_contra! h
    exact hp (funext h)
  apply Real.sqrt_pos.2
  exact (sq_pos_of_ne_zero hk).trans_le
    (Finset.single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg (p j)) (Finset.mem_univ k))

private theorem zero_mem_brillouinZone : (0 : Fin 4 → ℝ) ∈ brillouinZone :=
  ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩

private theorem band_constant_nonneg {b C : ℝ} (hb : 1 < b) : 0 ≤ (b ^ 2 - 1) * C ^ 2 :=
  mul_nonneg (sub_nonneg.mpr (by nlinarith only [hb, sq_nonneg (b - 1)])) (sq_nonneg _)

private theorem band_increment {a : ℝ → ℝ} {w : ℝ → ℝ} {b κ C gi : ℝ} (hb : 1 < b)
    {i : ℕ}
    (hincr : ∀ R R' : ℝ, 0 < R' → R' ≤ R →
      a R - a R' ≤ ((R / R') ^ 2 - 1) * w R' / R' ^ 2)
    (hw : ∀ n : ℕ, w (b ^ (i + n)) ≤ (C * gi * b ^ (-(κ * n / 2)) * b ^ (i + n)) ^ 2)
    (n : ℕ) :
    a (b ^ (i + n + 1)) - a (b ^ (i + n)) ≤ ((b ^ 2 - 1) * C ^ 2 * gi ^ 2) * (b ^ (-κ)) ^ n := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hr : 0 < b ^ (i + n) := pow_pos hb₀ _
  have hratio : b ^ (i + n + 1) / b ^ (i + n) = b := by
    rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ hr.ne']
  have hsq : 0 ≤ b ^ 2 - 1 := sub_nonneg.mpr (by nlinarith only [hb, sq_nonneg (b - 1)])
  calc
    _ ≤ (b ^ 2 - 1) * w (b ^ (i + n)) / (b ^ (i + n)) ^ 2 := by
      simpa only [hratio] using hincr _ _ hr (pow_le_pow_right₀ hb.le (Nat.le_succ _))
    _ ≤ (b ^ 2 - 1) * (C * gi * b ^ (-(κ * n / 2)) * b ^ (i + n)) ^ 2 / (b ^ (i + n)) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw n) hsq) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne'), mul_pow,
        mul_pow, ← Real.rpow_mul_natCast hb₀.le (-(κ * (n : ℝ) / 2)) 2,
        ← Real.rpow_mul_natCast hb₀.le (-κ) n]
      norm_num only [Nat.cast_ofNat]
      rw [show -(κ * (n : ℝ) / 2) * (2 : ℝ) = -κ * n by ring]
      ring

/-- For sufficiently small bare coupling, the limiting zero-mode inverse mobility
bounds the symbol at every length and momentum in the Brillouin zone. -/
public theorem alpha_le_inverseMobility
    (D : TunedSetup) (hb : 1 < D.b) (hκ : 0 < D.kap)
    {Cw Cm c Cg : ℝ} (hCw : 0 < Cw) (hCm : 0 < Cm) (hc : 0 < c) (hCg : 0 < Cg) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g),
      (∀ m : ℕ, c / (g⁻¹ + m) ≤ T.critG m ∧ T.critG m ≤ Cg / (g⁻¹ + m)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : ℝ → Ω → Field),
      let a := alphaSymbol φ P
      let w := responseSqNormZ4 φ P
      let A := dynInverseMobility φ P
      let d := Real.log (4 / 3) / (16 * Real.pi ^ 2)
      (∀ p ∈ brillouinZone, ∀ R R' : ℝ, 0 < R' → R' ≤ R →
        a R' p ≤ a R p ∧
        a R p - a R' p ≤ ((R / R') ^ 2 - 1) * w R' p / R' ^ 2 ∧
        1 ≤ a R p ∧ a R p - 1 ≤ Cw * g ^ 2 * R ^ 2) →
      (∀ p ∈ brillouinZone, p ≠ 0 → ∀ m : ℕ, momentumLevel D.b (euclidNorm p) ≤ m →
        w (D.ell m) p ≤
          (Cw * T.critG (momentumLevel D.b (euclidNorm p)) *
            (D.b : ℝ) ^ (-(D.kap * ((m : ℝ) - momentumLevel D.b (euclidNorm p)) / 2)) * D.ell m) ^ 2) →
      (∀ m : ℕ, ∀ p : Fin 4 → ℝ, latticeSymbol p ≤ (D.ell m ^ 2)⁻¹ →
        |a (D.ell m) p - a (D.ell m) 0| ≤ Cm * T.critG m ^ 2 * (1 + |Real.log (T.critG m)|)) →
      (∀ m : ℕ, d * T.critG m ≤ A - a (D.ell m) 0) →
      Tendsto (fun R => a R 0) atTop (𝓝 A) →
      1 ≤ A ∧ ∀ p ∈ brillouinZone, ∀ R : ℝ, 0 < R → a R p ≤ A := by
  let b : ℝ := D.b
  have hb' : 1 < b := by
    change (1 : ℝ) < (D.b : ℝ)
    exact_mod_cast hb
  have hb₀ : 0 < b := zero_lt_one.trans hb'
  let q := b ^ (-D.kap)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg hb₀.le _
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb' (neg_neg_of_pos hκ)
  let K := (b ^ 2 - 1) * Cw ^ 2 / (1 - q)
  have hK : 0 ≤ K := div_nonneg (band_constant_nonneg hb') (sub_pos.mpr hq).le
  let d := Real.log (4 / 3) / (16 * Real.pi ^ 2)
  have hd : 0 < d := div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_mul_one_add_abs_log_lt (K + Cm) (half_pos hd))
  have hwin : Set.Ioo (0 : ℝ) (min (δ / Cg) ((d / 2) * c / Cw)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (div_pos hδ hCg) (div_pos (mul_pos (half_pos hd) hc) hCw))
  filter_upwards [hwin] with g hg
  intro T hG Ω _ P φ a w A d' hinc hdec hmom hzero hlim
  have hg₀ := hg.1
  have hpos (m : ℕ) : 0 < T.critG m :=
    (div_pos hc (by positivity)).trans_le (hG m).1
  have hle (m : ℕ) : T.critG m ≤ Cg * g := by
    have hden : g⁻¹ ≤ g⁻¹ + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact (hG m).2.trans (by
      rw [← div_inv_eq_mul Cg g]
      exact div_le_div_of_nonneg_left hCg.le (inv_pos.mpr hg₀) hden)
  have hmono (p) (hp : p ∈ brillouinZone) : MonotoneOn (fun R => a R p) (Set.Ioi 0) :=
    fun R hR R' _ hRR' => (hinc p hp R' R hR hRR').1
  constructor
  · apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hinc 0 zero_mem_brillouinZone R 1 zero_lt_one hR).2.2.1
  intro p hp R hR
  by_cases hp₀ : p = 0
  · subst p
    exact ge_of_tendsto hlim ((eventually_ge_atTop R).mono
      fun _ hRR' => (hinc 0 zero_mem_brillouinZone _ R hR hRR').1)
  let i := momentumLevel D.b (euclidNorm p)
  let gi := T.critG i
  have hstep := band_increment hb'
    (fun r r' h₀ h₁ => (hinc p hp r r' h₀ h₁).2.1)
    (i := i) (κ := D.kap) (C := Cw) (gi := gi) (w := fun r => w r p)
    (fun n => by
      have hn := hdec p hp hp₀ (i + n) (Nat.le_add_right i n)
      change w (b ^ (i + n)) p ≤ (Cw * gi * b ^ (-(D.kap * ((↑(i + n) : ℝ) - ↑i) / 2)) * b ^ (i + n)) ^ 2 at hn
      simpa only [Nat.cast_add, add_sub_cancel_left] using hn)
  have htail : a R p ≤ a (D.ell i) p + K * gi ^ 2 := by
    simpa only [K, q, TunedSetup.ell, div_mul_eq_mul_div] using
      band_tail_le hb' (mul_nonneg (band_constant_nonneg hb') (sq_nonneg gi))
        hq₀ hq (hmono p hp) hstep hR
  have hsmall' := hsmall (show gi ∈ Set.Ioo 0 δ from ⟨hpos i, (hle i).trans_lt
    (by simpa only [mul_comm Cg g] using (lt_div_iff₀ hCg).1 (hg.2.trans_le (min_le_left _ _)))⟩)
  have herror : (K + Cm) * gi ^ 2 * (1 + |Real.log gi|) ≤ (d / 2) * gi := by
    convert mul_le_mul_of_nonneg_right hsmall'.le (hpos i).le using 1
    ring
  have hlog : 1 ≤ 1 + |Real.log gi| := le_add_of_nonneg_right (abs_nonneg _)
  have hKsmall : K * gi ^ 2 ≤ (d / 2) * gi :=
    (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCm.le) (sq_nonneg gi))
      (le_mul_of_one_le_right (mul_nonneg (add_nonneg hK hCm.le) (sq_nonneg gi)) hlog)).trans herror
  by_cases hi : i = 0
  · have hbase := (hinc p hp 1 1 zero_lt_one le_rfl).2.2.2
    have hbase₀ := (hinc 0 zero_mem_brillouinZone 1 1 zero_lt_one le_rfl).2.2.1
    have hg₁ : c * g ≤ gi := by simpa [gi, hi, div_eq_mul_inv] using (hG 0).1
    have hg₂ : Cw * g ^ 2 ≤ (d / 2) * gi := by
      have hh := (lt_div_iff₀ hCw).1 (hg.2.trans_le (min_le_right _ _))
      calc
        Cw * g ^ 2 = (g * Cw) * g := by ring
        _ ≤ ((d / 2) * c) * g := mul_le_mul_of_nonneg_right hh.le hg₀.le
        _ ≤ (d / 2) * gi := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hg₁ (half_pos hd).le
    have hz := hzero 0
    simp only [hi, TunedSetup.ell, pow_zero] at htail
    simp only [TunedSetup.ell, pow_zero] at hz
    have hgi : T.critG 0 = gi := by rw [show gi = T.critG i from rfl, hi]
    rw [hgi] at hz
    change d * gi ≤ A - a 1 0 at hz
    linarith only [hbase, hbase₀, hg₂, hKsmall, htail, hz]
  · have hp' : euclidNorm p < b⁻¹ := by
      by_contra! h
      exact hi (momentumLevel_eq_zero D.b h)
    have hmi := momentumLevel_mul_lt_one (show 2 ≤ D.b by omega) (euclidNorm_pos hp₀) hp'
    have hℓ : 0 < D.ell i := pow_pos hb₀ _
    have hlattice : latticeSymbol p ≤ (D.ell i ^ 2)⁻¹ := by
      apply (latticeSymbol_le_euclidNorm_sq p).trans
      rw [← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((lt_div_iff₀ hℓ).2
        (by
          change euclidNorm p * b ^ i < 1
          rwa [mul_comm])).le 2
    have hnear := le_abs_self (a (D.ell i) p - a (D.ell i) 0) |>.trans (hmom i p hlattice)
    have hz := hzero i
    have hcombined : K * gi ^ 2 + Cm * gi ^ 2 * (1 + |Real.log gi|) ≤ (d / 2) * gi := by
      calc
        _ ≤ K * gi ^ 2 * (1 + |Real.log gi|) + Cm * gi ^ 2 * (1 + |Real.log gi|) :=
          add_le_add_left (le_mul_of_one_le_right (mul_nonneg hK (sq_nonneg gi)) hlog) _
        _ = (K + Cm) * gi ^ 2 * (1 + |Real.log gi|) := by ring
        _ ≤ _ := herror
    change d * gi ≤ A - a (D.ell i) 0 at hz
    have hdgi : 0 ≤ d * gi := mul_nonneg hd.le (hpos i).le
    linarith only [htail, hnear, hz, hcombined, hdgi]

end Phi44.Proofs.MobLim
