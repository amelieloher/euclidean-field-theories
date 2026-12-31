module

public import Phi44.Statements.S1314.InfVol
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Small-momentum stiffness in the infinite-volume symbol

The critical covariance estimate and Lemma 13.7 identify the leading
small-momentum term of the continuous symbol, as used in line 4958.
The almost-everywhere bound can be extended after clearing the inverse
spectral density.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

private theorem ou_euclid_coordinate_le (p : Fin 4 → ℝ) (i : Fin 4) :
    |p i| ≤ euclidNorm p := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (p k))]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ _)

private theorem ou_level_large (b : ℕ) (hb : 2 ≤ b) (N : ℕ) {r : ℝ} (hr : 0 < r)
    (hsmall : r < (b : ℝ)⁻¹ / (b : ℝ) ^ N) : N ≤ momentumLevel b r := by
  by_contra! h
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have he := (momentumLevel_spec hb hr).1
  have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb' h.le) hr.le)
  have hl := (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hb') _)).mp hsmall
  linarith only [he, hh, hl]

private theorem ou_continuous_le_of_ae_on_open
    {S : Set (Fin 4 → ℝ)} (hS : IsOpen S) {F G : (Fin 4 → ℝ) → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hAE : ∀ᵐ p ∂volume, p ∈ S → F p ≤ G p) : ∀ p ∈ S, F p ≤ G p := by
  intro p hp
  by_contra! hn
  let W := S ∩ {q | G q < F q}
  have hw : IsOpen W := hS.inter (isOpen_lt hG hF)
  have hwp : p ∈ W := ⟨hp, hn⟩
  have hzero : (volume : Measure (Fin 4 → ℝ)) W = 0 := by
    apply measure_mono_null (t := {q | ¬ (q ∈ S → F q ≤ G q)}) _ hAE
    intro q hq h
    exact (not_le_of_gt hq.2) (h hq.1)
  exact (hw.measure_ne_zero _ ⟨p, hwp⟩) hzero

/-- The uniform small-momentum estimate on the inverse critical covariance
obtained by combining the covariance estimate with the continuous
infinite-volume symbol. -/
public theorem ou_symbol_small_stiffness
    (b : ℕ) (hb : 2 ≤ b) (ν C : ℝ) (hν : 0 < ν)
    (νm gm : ℕ → ℝ) (hνm : Tendsto νm atTop (𝓝 ν)) (hgm : Summable (fun m => gm m ^ 2))
    (A Ghat : (Fin 4 → ℝ) → ℝ) (hA : Continuous A) (hA₀ : A 0 = 0)
    (hInv : ∀ᵐ p ∂volume, p ∈ brillouinZone → 0 < Ghat p ∧ A p = (Ghat p)⁻¹)
    (hCov : ∀ᵐ p ∂volume, p ∈ brillouinZone →
      |latticeSymbol p * Ghat p - (νm (momentumLevel b (euclidNorm p)))⁻¹| ≤
        C * gm (momentumLevel b (euclidNorm p)) ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p, euclidNorm p < δ → |A p - ν * latticeSymbol p| ≤ ε * latticeSymbol p := by
  let τ := min (ν⁻¹ / 2) (ε / (2 * ν ^ 2))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ₁ : τ ≤ ν⁻¹ / 2 := min_le_left _ _
  have hτ₂ : 2 * ν ^ 2 * τ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht : Tendsto (fun m => |(νm m)⁻¹ - ν⁻¹| + C * gm m ^ 2) atTop (𝓝 0) := by
    have hh := (((hνm.inv₀ hν.ne').sub_const ν⁻¹).abs).add (hgm.tendsto_atTop_zero.const_mul C)
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hh
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hτ))
  let δ := min Real.pi ((b : ℝ)⁻¹ / (b : ℝ) ^ N)
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hδ : 0 < δ := lt_min Real.pi_pos (by positivity)
  let S := {p : Fin 4 → ℝ | euclidNorm p < δ}
  have hS : IsOpen S := isOpen_lt (by unfold euclidNorm; fun_prop) continuous_const
  have hSB : S ⊆ brillouinZone := by
    intro p hp
    change euclidNorm p < δ at hp
    constructor <;> intro i
    · exact (abs_le.mp ((ou_euclid_coordinate_le p i).trans (hp.le.trans (min_le_left _ _)))).1
    · exact (abs_le.mp ((ou_euclid_coordinate_le p i).trans (hp.le.trans (min_le_left _ _)))).2
  have hω : Continuous latticeSymbol := by unfold latticeSymbol; fun_prop
  have hNonneg : ∀ p ∈ S, 0 ≤ A p := by
    apply ou_continuous_le_of_ae_on_open hS continuous_const hA
    filter_upwards [hInv] with p hi hp
    obtain ⟨hpos, he⟩ := hi (hSB hp)
    rw [he]
    exact inv_nonneg.mpr hpos.le
  have hBound : ∀ p ∈ S, |latticeSymbol p - ν⁻¹ * A p| ≤ τ * A p := by
    apply ou_continuous_le_of_ae_on_open hS (hω.sub (continuous_const.mul hA)).abs
      (continuous_const.mul hA)
    filter_upwards [hInv, hCov] with p hi hc hp
    by_cases hz : p = 0
    · subst p
      simp [hA₀, latticeSymbol]
    have hpos : 0 < euclidNorm p := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have ha : 0 < |p i| := abs_pos.mpr hi
      exact ha.trans_le (ou_euclid_coordinate_le p i)
    have hlevel : N ≤ momentumLevel b (euclidNorm p) :=
      ou_level_large b hb N hpos ((show euclidNorm p < δ from hp).trans_le (min_le_right _ _))
    let m := momentumLevel b (euclidNorm p)
    obtain ⟨hG, hEq⟩ := hi (hSB hp)
    have hCe := hc (hSB hp)
    have hM : |latticeSymbol p * Ghat p - ν⁻¹| ≤ τ := by
      have hh := abs_sub_le (latticeSymbol p * Ghat p) ((νm m)⁻¹) (ν⁻¹)
      exact (hh.trans (add_le_add_left hCe _)).trans (by
        have hN' : |(νm m)⁻¹ - ν⁻¹| + C * gm m ^ 2 < τ := hN m hlevel
        linarith only [hN'])
    change |latticeSymbol p - ν⁻¹ * A p| ≤ τ * A p
    rw [hEq, show latticeSymbol p - ν⁻¹ * (Ghat p)⁻¹ =
      (latticeSymbol p * Ghat p - ν⁻¹) * (Ghat p)⁻¹ by field_simp [hG.ne'],
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hG.le)]
    exact mul_le_mul_of_nonneg_right hM (inv_nonneg.mpr hG.le)
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hAp := hNonneg p hp
  have hBp := hBound p hp
  have hUpper : A p ≤ 2 * ν * latticeSymbol p := by
    have h₁ := (neg_le_abs (latticeSymbol p - ν⁻¹ * A p)).trans hBp
    have h₂ := mul_le_mul_of_nonneg_right hτ₁ hAp
    have h₃ : (ν⁻¹ / 2) * A p ≤ latticeSymbol p := by linarith only [h₁, h₂]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2 * ν)
    rwa [← mul_assoc, show (2 * ν) * (ν⁻¹ / 2) = 1 by field_simp [hν.ne'], one_mul] at h₄
  have hωp : 0 ≤ latticeSymbol p := by
    unfold latticeSymbol
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      sub_nonneg.mpr (Real.cos_le_one (p i)))
  rw [show A p - ν * latticeSymbol p = -(ν * (latticeSymbol p - ν⁻¹ * A p)) by field_simp [hν.ne']; ring,
    abs_neg, abs_mul, abs_of_pos hν]
  calc
    _ ≤ ν * (τ * A p) := mul_le_mul_of_nonneg_left hBp hν.le
    _ ≤ ν * (τ * (2 * ν * latticeSymbol p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUpper hτ.le) hν.le
    _ = (2 * ν ^ 2 * τ) * latticeSymbol p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hτ₂ hωp

end Phi44.Proofs
