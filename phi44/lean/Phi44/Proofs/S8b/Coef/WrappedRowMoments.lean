module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S8b.Coef.MomentTransport
import Phi44.Proofs.S8b.Coef.PeriodizedSandwich
import Phi44.Proofs.S8b.Coef.ShortMassDrop
import Phi44.Proofs.S8b.Coef.TwoRowMoments
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the wrapped coarse moment of two rows

The massive torus rows are periodizations. After unfolding them, the
shortest coarse displacement changes the quadratic weight only when its
length is at least half the coarse period. A third absolute moment bounds
that error, and changing the row mass costs √t (paper lines 2150–2160).
-/

open Matrix Real

namespace Phi44.Proofs

private theorem coef_wrapped_weight_le_abs {N : ℕ} [NeZero N] (z : Site) :
    firstCoordSq (coef_reduce N z) ≤ |(z 0 : ℝ)| ^ 2 := by
  let k := (coef_reduce N z 0).valMinAbs
  have hn : k.natAbs ≤ (z 0).natAbs :=
    ZMod.natAbs_min_of_le_div_two N _ _ (by rw [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  have he : |(k : ℝ)| ≤ |(z 0 : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast hn
  change (k : ℝ) ^ 2 ≤ |(z 0 : ℝ)| ^ 2
  rw [← sq_abs (k : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

private theorem coef_wrapped_weight_error {N : ℕ} [NeZero N] (z : Site) :
    |firstCoordSq (coef_reduce N z) - (z 0 : ℝ) ^ 2| ≤ 2 * (N : ℝ)⁻¹ * |(z 0 : ℝ)| ^ 3 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hW : firstCoordSq (coef_reduce N z) ≤ (z 0 : ℝ) ^ 2 := by
    simpa only [sq_abs] using coef_wrapped_weight_le_abs (N := N) z
  by_cases h : |(z 0 : ℝ)| < (N : ℝ) / 2
  · have hh : (2 : ℤ) * |z 0| < N := by
      exact_mod_cast (show (2 : ℝ) * |(z 0 : ℝ)| < N by linarith)
    have he : (coef_reduce N z 0).valMinAbs = z 0 := by
      refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
      constructor <;> linarith [neg_abs_le (z 0), le_abs_self (z 0)]
    rw [firstCoordSq, he, sub_self, abs_zero]
    positivity
  · rw [abs_of_nonpos (sub_nonpos.mpr hW), neg_sub]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    have h₁ : 1 ≤ 2 * (N : ℝ)⁻¹ * |(z 0 : ℝ)| := by
      rw [mul_right_comm, ← div_eq_mul_inv]
      exact (le_div_iff₀ hN).mpr (by linarith only [le_of_not_gt h])
    rw [← sq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg _) h₁).trans_eq (by ring)

private theorem coef_reduce_sub (N : ℕ) (u v : Site) :
    coef_reduce N (u - v) = coef_reduce N u - coef_reduce N v := by
  funext i
  exact Int.cast_sub _ _

/-- At fixed fine sites, the torus two-row second moment is the massless
transport formula up to a polynomial displacement factor and a small error
from the mass and the wrap. -/
public theorem coef_condMean_torus_transport_secondMoment
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (hd : ReferenceKernels.massDerivative.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ C > (0 : ℝ), ∀ (m N : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : Site,
        let L := (b : ℝ) ^ m
        let H := condMean b 0 m N ν t
        let S := b ^ (m - 0) * N
        |(∑ u, ∑ v, H (coef_reduce S x) u * H (coef_reduce S y) v * firstCoordSq (v - u)) -
          L⁻¹ ^ 2 * ((((y 0 : ℝ) - (x 0 : ℝ)) / L) ^ 2 + secondMomentZ4 (refInvDerivTZ4 b m ν 0))| ≤
          C * L⁻¹ ^ 2 * (√t + (N : ℝ)⁻¹) * (1 + siteNorm (x - y) / L) ^ 3 := by
  obtain ⟨a, ha, B, hB, henv⟩ := coef_short_row_envelope hd hg b hb ho
  obtain ⟨U, hU, h₂⟩ := coef_two_row_weight_bound ha 2
  obtain ⟨V, hV, h₃⟩ := coef_two_row_weight_bound ha 3
  refine ⟨2 * B ^ 2 * (U + V), by positivity, ?_⟩
  intro m N _ hN ν hν t ht x y L H S
  let l := b ^ m
  have hl : (l : ℝ) = L := Nat.cast_pow b m
  let J τ := condMeanZ4 b 0 m ν τ
  let d := siteNorm (x - y) / L
  let W (uv : Site × Site) := firstCoordSq (coef_reduce N (uv.2 - uv.1))
  let P (uv : Site × Site) := ((uv.2 0 : ℝ) - (uv.1 0 : ℝ)) ^ 2
  let R (uv : Site × Site) := ((N : ℝ) / 2) * (W uv - P uv)
  have hL : 0 < L := by dsimp [L]; positivity
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hW uv : |W uv| ≤ |((uv.2 0 : ℤ) : ℝ) - (uv.1 0 : ℝ)| ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [W, Pi.sub_apply, Int.cast_sub] using coef_wrapped_weight_le_abs (N := N) (uv.2 - uv.1)
  have hR uv : |R uv| ≤ |((uv.2 0 : ℤ) : ℝ) - (uv.1 0 : ℝ)| ^ 3 := by
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hh := coef_wrapped_weight_error (N := N) (uv.2 - uv.1)
    simp only [W, Pi.sub_apply, Int.cast_sub] at *
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ (N : ℝ) / 2 by positivity)).trans_eq ?_
    field_simp
  have hzc : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have htc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  let B₀ := B * L⁻¹
  have hb₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hJ τ (hτ : τ ∈ Set.Icc (0 : ℝ) 1) z u :
      |J τ z u| ≤ B₀ * exp (-a * (siteNorm (z - (l : ℤ) • u) / l)) := by
    rw [hl]
    exact (henv m ν hν τ hτ z u).1
  have hJ' z u : |J t z u - J 0 z u| ≤ (B₀ * √t) * exp (-a * (siteNorm (z - (l : ℤ) • u) / l)) := by
    rw [hl]
    exact (henv m ν hν t htc z u).2.1
  have hjS τ (hτ : τ ∈ Set.Icc (0 : ℝ) 1) z : Summable (J τ z) := by
    have H := hg
    obtain ⟨_, _, _, _, h⟩ := H
    exact ((h b hb ho m ν hν τ hτ).2.2.2.2.2.2.2.2.1 z).summable
  have htorus := coef_periodized_sandwich (J t x) (J t y)
    (H (coef_reduce S x)) (H (coef_reduce S y)) (Matrix.of fun u v => firstCoordSq (v - u))
    (hjS t htc x) (hjS t htc y)
    (coef_condMean_row_periodize_lift hv hb ho hN 0 m (Nat.zero_le _) hν ht x)
    (coef_condMean_row_periodize_lift hv hb ho hN 0 m (Nat.zero_le _) hν ht y)
  let f (uv : Site × Site) := J t x uv.1 * J t y uv.2 * W uv
  have htorus' : HasSum f (∑ u, ∑ v, H (coef_reduce S x) u * H (coef_reduce S y) v * firstCoordSq (v - u)) := by
    have hs (u : TorusSite N) : (∑ v, H (coef_reduce S x) u * (Matrix.of fun u v => firstCoordSq (v - u)) u v *
        H (coef_reduce S y) v) = ∑ v, H (coef_reduce S x) u * H (coef_reduce S y) v * firstCoordSq (v - u) := by
      exact Finset.sum_congr rfl fun v _ => by simp only [Matrix.of_apply]; ring
    simp only [hs] at htorus
    refine htorus.congr_fun fun uv => ?_
    simp only [f, W, coef_reduce_sub, Matrix.of_apply]
    ring
  have hlat := coef_condMean_massless_transport_secondMoment hs hv hg htotal hfourier b hb ho m hν x y
  let g (uv : Site × Site) := J 0 x uv.1 * J 0 y uv.2 * P uv
  change HasSum g _ at hlat
  let f₁ (uv : Site × Site) := (J t x uv.1 - J 0 x uv.1) * J t y uv.2 * W uv
  let f₂ (uv : Site × Site) := J 0 x uv.1 * (J t y uv.2 - J 0 y uv.2) * W uv
  let f₃ (uv : Site × Site) := J 0 x uv.1 * J 0 y uv.2 * R uv
  have hs₁ := h₂ l x y (fun u => J t x u - J 0 x u) (J t y) W
      (mul_nonneg hb₀ (sqrt_nonneg _)) hb₀ (hJ' x) (hJ t htc y) hW
  have hs₂ := h₂ l x y (J 0 x) (fun u => J t y u - J 0 y u) W
      hb₀ (mul_nonneg hb₀ (sqrt_nonneg _)) (hJ 0 hzc x) (hJ' y) hW
  have hs₃ := h₃ l x y (J 0 x) (J 0 y) R hb₀ hb₀ (hJ 0 hzc x) (hJ 0 hzc y) hR
  let r := 2 * (N : ℝ)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h₁s : Summable f₁ := hs₁.1
  have h₂s : Summable f₂ := hs₂.1
  have h₃s : Summable f₃ := hs₃.1
  have hde (uv : Site × Site) : f uv - g uv = f₁ uv + f₂ uv + r * f₃ uv := by
    dsimp only [f, g, f₁, f₂, f₃, R, r]
    have he : 2 * (N : ℝ)⁻¹ * ((N : ℝ) / 2) = 1 := by field_simp
    linear_combination -(J 0 x uv.1 * J 0 y uv.2 * (W uv - P uv)) * he
  rw [← htorus'.tsum_eq, ← hlat.tsum_eq, ← htorus'.summable.tsum_sub hlat.summable]
  simp_rw [hde]
  rw [(h₁s.add h₂s).tsum_add (h₃s.mul_left r), h₁s.tsum_add h₂s, tsum_mul_left]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul, abs_of_nonneg hr]
  have hn (F : Site × Site → ℝ) (hF : Summable F) : |∑' uv, F uv| ≤ ∑' uv, |F uv| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hF.norm
  refine (add_le_add (add_le_add ((hn f₁ h₁s).trans hs₁.2) ((hn f₂ h₂s).trans hs₂.2))
    (mul_le_mul_of_nonneg_left ((hn f₃ h₃s).trans hs₃.2) hr)).trans ?_
  rw [hl]
  have hδ : 0 ≤ d := div_nonneg (sqrt_nonneg _) hL.le
  have hp : (1 + d) ^ 2 ≤ (1 + d) ^ 3 := pow_le_pow_right₀ (le_add_of_nonneg_right hδ) (by omega)
  change U * (B₀ * √t) * B₀ * (1 + d) ^ 2 + U * B₀ * (B₀ * √t) * (1 + d) ^ 2 +
    r * (V * B₀ * B₀ * (1 + d) ^ 3) ≤ _
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul_of_nonneg_left hp (by positivity))) le_rfl).trans ?_
  have hpos₁ : 0 ≤ 2 * B ^ 2 * U * L⁻¹ ^ 2 * (N : ℝ)⁻¹ * (1 + d) ^ 3 := by positivity
  have hpos₂ : 0 ≤ 2 * B ^ 2 * V * L⁻¹ ^ 2 * √t * (1 + d) ^ 3 := by positivity
  change _ ≤ 2 * B ^ 2 * (U + V) * L⁻¹ ^ 2 * (√t + (N : ℝ)⁻¹) * (1 + d) ^ 3
  dsimp only [r, B₀]
  nlinarith only [hpos₁, hpos₂]

end Phi44.Proofs
