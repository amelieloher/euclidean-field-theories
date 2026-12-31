module

public import Phi44.Proofs.P1.BL.Resolvent
public import Phi44.Proofs.P1.BL.Fourier
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Norm of the slow resolvent followed by the mean gradient

The operator difference quotients converge in norm. Their Fourier symbols
converge pointwise to the squared response of Lemma 13.7.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs.BL

public theorem invSquare_pos {R : ℝ} (hR : 0 < R) : 0 < (R ^ 2)⁻¹ :=
  inv_pos.mpr (sq_pos_of_pos hR)

private theorem norm_limit {μ : Measure Field} [IsProbabilityMeasure μ] {C s : ℝ}
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hs : 0 < s) {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hlt : ∀ n, t n < s)
    (hlim : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => ‖(s - t n)⁻¹ • (MobLim.slowCompression (ht n) hC -
      MobLim.slowCompression hs hC)‖) atTop (𝓝 (‖response hC hs‖ ^ 2)) := by
  let S := response hC hs
  have hS : Tendsto (fun n => response hC (ht n)) atTop (𝓝 S) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz : Tendsto (fun n => (s - t n) / t n * ‖S‖) atTop (𝓝 0) := by
      have hh := (((tendsto_const_nhds (x := s)).sub hlim).div hlim hs.ne').mul
        (tendsto_const_nhds (x := ‖S‖))
      change Tendsto (fun n => (s - t n) / t n * ‖S‖) atTop (𝓝 ((s - s) / s * ‖S‖)) at hh
      simpa only [sub_self, zero_div, zero_mul] using hh
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => response_sub_norm hC hs (ht n) (hlt n).le) hz
  have hcomp : Continuous (fun X : Ell2 →L[ℝ] L2 μ => S.adjoint.comp X) :=
    (ContinuousLinearMap.compL ℝ Ell2 (L2 μ) Ell2 S.adjoint).continuous
  have hnorm := ((hcomp.continuousAt.tendsto).comp hS).norm
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← sq] at hnorm
  apply hnorm.congr
  intro n
  change ‖S.adjoint.comp (response hC (ht n))‖ = _
  rw [compression_sub hC hs (ht n), smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (hlt n).ne'),
    one_smul]

private theorem quotient_limit {α : ℝ → ℝ} {R d : ℝ} (hR : 0 < R)
    (hα : HasDerivAt α d R) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[≠] R)) :
    Tendsto (fun n => ((R ^ 2)⁻¹ - (r n ^ 2)⁻¹)⁻¹ * (α (r n) - α R))
      atTop (𝓝 (R ^ 3 / 2 * d)) := by
  have hd : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * R) / (R ^ 2) ^ 2) R := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * R) R := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] using
        (hasDerivAt_id R).fun_pow 2
    exact hp.inv (pow_ne_zero _ hR.ne')
  have hn : -(-(2 * R) / (R ^ 2) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hR.ne'))
      (pow_ne_zero _ (pow_ne_zero _ hR.ne')))
  have h := (hα.tendsto_slope.comp hr).div ((hd.tendsto_slope.comp hr).neg) hn
  have he : d / -(-(2 * R) / (R ^ 2) ^ 2) = R ^ 3 / 2 * d := by
    field_simp [hR.ne']
  rw [he] at h
  apply h.congr'
  have hne : ∀ᶠ n in atTop, r n ≠ R := hr.eventually self_mem_nhdsWithin
  filter_upwards [hne] with n hn'
  change slope α R (r n) / -(slope (fun x : ℝ => (x ^ 2)⁻¹) R (r n)) = _
  simp only [slope_fun_def_field]
  have hsub : r n - R ≠ 0 := sub_ne_zero.mpr hn'
  rw [← neg_div, neg_sub, div_div_div_cancel_right₀ hsub, inv_mul_eq_div]

/-- The squared norm is the supremum of the squared response over the Brillouin zone.
The last argument gives a uniform bound on the positive difference quotients. -/
public theorem response_norm_eq_sup {μ : Measure Field} [IsProbabilityMeasure μ] {C : ℝ}
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    {α : ℝ → (Fin 4 → ℝ) → ℝ}
    (hmult : ∀ (R : ℝ) (hR : 0 < R), ∃ a : MobLim.FourierL2 (Fin 4),
      (∀ u : MobLim.ComplexEll2,
        MobLim.latticeFourierIso (MobLim.complexify (MobLim.slowCompression (invSquare_pos hR) hC) u) =ᵐ[MobLim.fourierHaar (Fin 4)]
          fun p => a p * MobLim.latticeFourierIso u p) ∧
      ∀ᵐ p ∂volume.restrict brillouinZone, a (covariance_momentumQuotient p) = ((α R p - 1 : ℝ) : ℂ))
    {R : ℝ} (hR : 0 < R) (hcont : ∀ r > 0, Continuous (α r))
    (hder : ∀ p ∈ brillouinZone, DifferentiableAt ℝ (fun r => α r p) R)
    (w : (Fin 4 → ℝ) → ℝ)
    (hw : ∀ p ∈ brillouinZone, w p = R ^ 3 / 2 * deriv (fun r => α r p) R)
    (hinc : ∀ r > R, ∀ p ∈ brillouinZone, 0 ≤ α r p - α R p ∧
      α r p - α R p ≤ ((r / R) ^ 2 - 1) * w p / R ^ 2)
    (hb : BddAbove (w '' brillouinZone)) :
    ‖response hC (invSquare_pos hR)‖ ^ 2 = sSup (w '' brillouinZone) := by
  let s := (R ^ 2)⁻¹
  let r (n : ℕ) := R + (1 : ℝ) / (↑n + 1)
  have hr (n : ℕ) : R < r n := lt_add_of_pos_right _ (by positivity)
  have hr₀ (n : ℕ) : 0 < r n := hR.trans (hr n)
  have hlimr : Tendsto r atTop (𝓝 R) := by
    simpa only [r, add_zero, Nat.cast_add, Nat.cast_one, Function.comp_apply] using
      (tendsto_const_nhds (x := R) (f := atTop)).add
        ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).comp (tendsto_add_atTop_nat 1))
  have hlimr' : Tendsto r atTop (𝓝[≠] R) :=
    tendsto_nhdsWithin_iff.2 ⟨hlimr, .of_forall fun n => (hr n).ne'⟩
  let t (n : ℕ) := (r n ^ 2)⁻¹
  have ht (n : ℕ) : 0 < t n := invSquare_pos (hr₀ n)
  have hlt (n : ℕ) : t n < s := (inv_lt_inv₀ (sq_pos_of_pos (hr₀ n)) (sq_pos_of_pos hR)).2
    (pow_lt_pow_left₀ (hr n) hR.le two_ne_zero)
  have hlim : Tendsto t atTop (𝓝 s) := (hlimr.pow 2).inv₀ (pow_ne_zero _ hR.ne')
  let D (n : ℕ) := (s - t n)⁻¹ • (MobLim.slowCompression (ht n) hC -
    MobLim.slowCompression (invSquare_pos hR) hC)
  let q (n : ℕ) (p : Fin 4 → ℝ) := (s - t n)⁻¹ * (α (r n) p - α R p)
  have hDl : Tendsto (fun n => ‖D n‖) atTop (𝓝 (‖response hC (invSquare_pos hR)‖ ^ 2)) :=
    norm_limit hC (invSquare_pos hR) ht hlt hlim
  have hq (n : ℕ) (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) : 0 ≤ q n p ∧
      q n p ≤ s / t n * w p := by
    obtain ⟨hn, hu⟩ := hinc (r n) (hr n) p hp
    have he : ((r n / R) ^ 2 - 1) * w p / R ^ 2 = (s - t n) * (s / t n * w p) := by
      dsimp only [s, t]
      field_simp [hR.ne', (hr₀ n).ne']
    rw [he] at hu
    refine ⟨mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hlt n).le)) hn, ?_⟩
    change (s - t n)⁻¹ * (α (r n) p - α R p) ≤ _
    rw [inv_mul_eq_div, div_le_iff₀ (sub_pos.mpr (hlt n)), mul_comm _ (s - t n)]
    exact hu
  have hDn (n : ℕ) :
      (∀ p ∈ brillouinZone, q n p ≤ ‖D n‖) ∧
      ∀ L ≥ 0, (∀ p ∈ brillouinZone, q n p ≤ L) → ‖D n‖ ≤ L := by
    obtain ⟨a, ha, haq⟩ := hmult (r n) (hr₀ n)
    obtain ⟨b, hb', hbq⟩ := hmult R hR
    have hcont' : Continuous (fun p => (s - t n)⁻¹ * ((α (r n) p - 1) - (α R p - 1))) :=
      continuous_const.mul (((hcont _ (hr₀ n)).sub continuous_const).sub
        ((hcont _ hR).sub continuous_const))
    obtain ⟨hl, hu⟩ := difference_norm_bounds _ _ a b ha hb' haq hbq _ hcont'
    have hnorm (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :
        |(s - t n)⁻¹ * ((α (r n) p - 1) - (α R p - 1))| = q n p := by
      rw [sub_sub_sub_cancel_right]
      exact abs_of_nonneg (hq n p hp).1
    exact ⟨fun p hp => hnorm p hp ▸ hl p hp, fun L hL hLq =>
      hu L hL (fun p hp => (hnorm p hp).trans_le (hLq p hp))⟩
  have hwle (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :
      w p ≤ ‖response hC (invSquare_pos hR)‖ ^ 2 := by
    have hh := quotient_limit hR (hder p hp).hasDerivAt hlimr'
    rw [← hw p hp] at hh
    exact le_of_tendsto_of_tendsto' hh hDl (fun n => (hDn n).1 p hp)
  have hzero : (0 : Fin 4 → ℝ) ∈ brillouinZone :=
    ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩
  have hL : 0 ≤ sSup (w '' brillouinZone) := by
    have hh := quotient_limit hR (hder 0 hzero).hasDerivAt hlimr'
    rw [← hw 0 hzero] at hh
    exact (ge_of_tendsto hh (.of_forall fun n => (hq n 0 hzero).1)).trans
      (le_csSup hb ⟨0, hzero, rfl⟩)
  apply le_antisymm
  · have hLl : Tendsto (fun n => s / t n * sSup (w '' brillouinZone)) atTop
        (𝓝 (sSup (w '' brillouinZone))) := by
      have hh := ((tendsto_const_nhds (x := s)).div hlim (invSquare_pos hR).ne').mul
        (tendsto_const_nhds (x := sSup (w '' brillouinZone)))
      change Tendsto (fun n => s / t n * sSup (w '' brillouinZone)) atTop
        (𝓝 (s / s * sSup (w '' brillouinZone))) at hh
      have hs : s ≠ 0 := (invSquare_pos hR).ne'
      rwa [div_self hs, one_mul] at hh
    apply le_of_tendsto_of_tendsto' hDl hLl
    intro n
    have hpos : 0 ≤ s / t n := div_nonneg (invSquare_pos hR).le (ht n).le
    exact (hDn n).2 _ (mul_nonneg hpos hL) fun p hp =>
      (hq n p hp).2.trans (mul_le_mul_of_nonneg_left (le_csSup hb ⟨p, hp, rfl⟩) hpos)
  · exact csSup_le ⟨w 0, 0, hzero, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hwle p hp)

end Phi44.Proofs.BL
