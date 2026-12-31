module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S8a.StepKernels
import Phi44.Proofs.S8b.Coef.MassProjectionComparison
import Phi44.Proofs.S8b.Coef.PeriodizedSandwich
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S8b.Coef.TorusExpMoments
import Phi44.Proofs.S8b.Coef.TorusProjectedMoment
import Phi44.Proofs.S8b.Coef.TorusTranslation
import Phi44.Proofs.S8b.Coef.WrappedRowMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the projected cubic moment with the fine moment

The massive torus second moment of the two conditional means is close to
its massless value. The reference correction cancels the centered
quadratic part, and the remaining fine displacement is the torus moment
from paper lines 2148–2160.
-/

open Filter Matrix Finset Real
open scoped Topology

namespace Phi44.Proofs

private theorem coef_torusDist_add_lift {N : ℕ} [NeZero N] (x z : TorusSite N) :
    torusDist x (x + z) = siteNorm (torusLift z) := by
  have hc (z : ZMod N) : cdist 0 z = z.valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, cdist, sub_zero, zero_sub, min_comm, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  unfold torusDist siteNorm
  congr 1
  apply sum_congr rfl
  intro i _
  have hx : cdist (x i) ((x + z) i) = cdist 0 (z i) := by
    simp only [cdist, Pi.add_apply, add_sub_cancel_left, sub_add_eq_sub_sub, sub_self, zero_sub, sub_zero]
  rw [hx, hc]
  simp only [torusLift, Nat.cast_natAbs, Int.cast_abs, sq_abs]

private theorem coef_cubic_pair_bounds
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (hgt : GaussianReference.Stmt) (htotal : ReferenceTotals.onZ4.Stmt)
    (hfourier : ReferenceKernels.fourierSeries.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ C > (0 : ℝ), ∀ (m N : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      let L := (b : ℝ) ^ m
      let S := b ^ (m - 0) * N
      let H := condMean b 0 m N ν t
      let M := secondMoment (refInvDerivT b m N ν t)
      ∀ (x z : TorusSite S),
        let W := (∑ u, ∑ v, H x u * H (x + z) v * firstCoordSq (v - u)) - L⁻¹ ^ 2 * M
        |W - L⁻¹ ^ 4 * firstCoordSq z| ≤
          C * L⁻¹ ^ 2 * (√t + (N : ℝ)⁻¹) * (1 + siteNorm (torusLift z) / L) ^ 3 := by
  obtain ⟨A, hA, hrow⟩ := coef_condMean_torus_transport_secondMoment hs hv hg htotal hfourier hd b hb ho
  obtain ⟨B, hB, hproj⟩ := coef_torus_massProjection_approx hs hv hg hgt htotal hfourier hd b hb ho
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro m N _ hN ν hν t ht L S H M x z W
  let M₀ := secondMomentZ4 (refInvDerivTZ4 b m ν 0)
  let d := siteNorm (torusLift z) / L
  have hL : 0 < L := by dsimp [L]; positivity
  have hd₀ : 0 ≤ d := div_nonneg (sqrt_nonneg _) hL.le
  have hx : coef_reduce S (torusLift x) = x := by
    simpa only [smul_zero, add_zero] using coef_reduce_lift_period x (0 : Site)
  have hy : coef_reduce S (torusLift x + torusLift z) = x + z := by
    funext j
    simp only [coef_reduce, Pi.add_apply, Int.cast_add, torusLift, ZMod.coe_valMinAbs]
  have h₀ := hrow m N hN ν hν t ht (torusLift x) (torusLift x + torusLift z)
  dsimp only at h₀
  rw [hx, hy] at h₀
  have hnorm : siteNorm (torusLift x - (torusLift x + torusLift z)) = siteNorm (torusLift z) := by
    rw [sub_add_cancel_left, refZ4_siteNorm_neg]
  simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left, hnorm] at h₀
  have h₁ := hproj m N hN ν hν t ht
  change |M - M₀| ≤ _ at h₁
  have hpol : L⁻¹ ^ 2 * ((((torusLift z) 0 : ℝ) / L) ^ 2 + M₀) =
      L⁻¹ ^ 4 * firstCoordSq z + L⁻¹ ^ 2 * M₀ := by
    simp only [torusLift, firstCoordSq, div_eq_mul_inv]
    ring
  rw [hpol] at h₀
  have he : W - L⁻¹ ^ 4 * firstCoordSq z =
      ((∑ u, ∑ v, H x u * H (x + z) v * firstCoordSq (v - u)) -
        (L⁻¹ ^ 4 * firstCoordSq z + L⁻¹ ^ 2 * M₀)) + L⁻¹ ^ 2 * (M₀ - M) := by
    dsimp only [W]
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_sub_comm M₀ M, abs_of_nonneg (show 0 ≤ L⁻¹ ^ 2 from sq_nonneg _)]
  refine (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))).trans ?_
  have hh : 1 ≤ (1 + d) ^ 3 := one_le_pow₀ (le_add_of_nonneg_right hd₀)
  have hnonneg : 0 ≤ L⁻¹ ^ 2 * (B * (√t + (N : ℝ)⁻¹)) := by positivity
  have h₁' := le_mul_of_one_le_right hnonneg hh
  change A * L⁻¹ ^ 2 * (√t + (N : ℝ)⁻¹) * (1 + d) ^ 3 +
      L⁻¹ ^ 2 * (B * (√t + (N : ℝ)⁻¹)) ≤
    (A + B) * L⁻¹ ^ 2 * (√t + (N : ℝ)⁻¹) * (1 + d) ^ 3
  nlinarith only [h₁']

/-- The torus cubic shape defect is close to the normalized weighted
fine drop. The error is controlled by the coarse mass and volume. -/
public theorem coef_torus_cubic_projected_moment
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (hgt : GaussianReference.Stmt) (hpart : ReferenceTotals.partRef.Stmt) (htotal : ReferenceTotals.onZ4.Stmt)
    (hfourier : ReferenceKernels.fourierSeries.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (hk : StepKernels.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∃ C > (0 : ℝ), ∀ (N m : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹,
      1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 →
      let S := b ^ (m + 1 - 0) * N
      let t' := (b : ℝ) ^ 2 * t
      |shapeDefect b (m + 1) N ν t' (stepS b m N ν t) -
        (S : ℝ)⁻¹ ^ 4 * ∑ x : TorusSite S, ∑ z : TorusSite S,
          firstCoordSq z * stepDecrease b m N ν t 3 (x + z) x| ≤
        C * (√t' + (N : ℝ)⁻¹) := by
  filter_upwards [hk] with ρ hK
  intro b _ hb ho
  obtain ⟨a, ha, A, hA, hK⟩ := hK b hb ho
  obtain ⟨B, hB, hW⟩ := coef_cubic_pair_bounds hs hv hg hgt htotal hfourier hd b hb ho
  obtain ⟨U, hU, hUrow⟩ := coef_torus_exp_moment ha 3
  obtain ⟨_, _, _, _, hgt⟩ := hgt
  obtain ⟨_, _, _, _, hpart⟩ := hpart
  refine ⟨A * B * U * (b : ℝ) ^ 6, by positivity, ?_⟩
  intro N m _ hN ν hν t ht hsize S t'
  let H := condMean b 0 (m + 1) N ν t'
  let D := stepDecrease b m N ν t 3
  let L := (b : ℝ) ^ (m + 1)
  let l := (b : ℝ) ^ m
  let d := (1 + t' * tau b (m + 1))⁻¹
  let M := secondMoment (refInvDerivT b (m + 1) N ν t')
  let W (x y : TorusSite S) := (∑ u, ∑ v, H x u * H y v * firstCoordSq (v - u)) - L⁻¹ ^ 2 * M
  have hL : 0 < L := by dsimp [L]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hL₁ : 1 ≤ L := one_le_pow₀ hb₁
  have ht₀' : t' ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨mul_pos (by positivity) ht.1, (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans_eq
      (mul_inv_cancel₀ (by positivity))⟩
  have hs' : 1 ≤ t' * (N : ℝ) ^ 2 := by
    dsimp only [t']
    push_cast at hsize
    nlinarith only [hsize]
  have hτ : 0 ≤ tau b (m + 1) := by unfold tau; positivity
  have hden : 0 < d := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht₀'.1.le hτ))
  have hQ : matrixTotal (refInvDerivT b (m + 1) N ν t') = d ^ 2 :=
    (hpart b hb ho N hN (m + 1) ν hν t' ht₀' hs').2.2.2.2.1
  have hH (x : TorusSite S) : ∑ u, H x u = L⁻¹ * d := by
    have hh := congrFun ((hgt b hb ho).1 N hN (m + 1) ν hν t' ht₀').2.2.2.2.2.2.2.2.1 x
    simpa only [Matrix.mulVec, dotProduct, mul_one, H, L, d, mul_comm (tau b (m + 1)) t'] using hh
  have hS : MatrixTranslationInvariant (Hᵀ * D * H) := coef_stepS_torus_translation hv hb ho hN m hν ht
  have he : shapeDefect b (m + 1) N ν t' (stepS b m N ν t) =
       (N : ℝ)⁻¹ ^ 4 * ∑ x, ∑ z, D x (x + z) * W x (x + z) := by
    change secondMoment (Hᵀ * D * H) - matrixTotal (Hᵀ * D * H) * M /
      matrixTotal (refInvDerivT b (m + 1) N ν t') = _
    rw [hQ]
    exact coef_torus_projected_moment H D hS M L⁻¹ d hden.ne' hH
  have hDist (x z : TorusSite S) : |D x (x + z)| ≤
      A * (l ^ 6)⁻¹ * exp (-a * (siteNorm (torusLift z) / L)) := by
    have h := (hK N hN m ν hν t ht hsize).2.2.2.2.1 3 (by simp) x (x + z)
    rw [coef_torusDist_add_lift, mul_div_assoc] at h
    exact h
  have hW' := hW (m + 1) N hN ν hν t' ht₀'
  have hcard : (Fintype.card (TorusSite S) : ℝ) = (S : ℝ) ^ 4 := by
    simp [TorusSite, Fintype.card_pi, ZMod.card]
  have hSN : (S : ℝ) = L * (N : ℝ) := by simp [S, L]
  have hweight (x z : TorusSite S) :
      |D x (x + z) * (W x (x + z) - L⁻¹ ^ 4 * firstCoordSq z)| ≤
        A * (l ^ 6)⁻¹ * (B * L⁻¹ ^ 2 * (√t' + (N : ℝ)⁻¹)) *
          ((1 + siteNorm (torusLift z) / L) ^ 3 * exp (-a * (siteNorm (torusLift z) / L))) := by
    rw [abs_mul]
    exact (mul_le_mul (hDist x z) (hW' x z) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have Hscale : (S : ℝ)⁻¹ ^ 4 = (N : ℝ)⁻¹ ^ 4 * L⁻¹ ^ 4 := by
    rw [hSN, mul_inv, mul_comm, mul_pow]
  have covSymm {N₀ : ℕ} [NeZero N₀] (m₀ : ℕ) (t₀ : ℝ)
      (hp : (refCov b m₀ N₀ ν t₀).PosDef) :
      (levelZeroCov b m₀ N₀ ν t₀).IsSymm := by
    have hh := Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
    unfold Matrix.IsSymm levelZeroCov
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hh]
    exact (Matrix.mul_assoc _ _ _).symm
  have hk₀ := hK N hN m ν hν t ht hsize
  have hDsymm (x y : TorusSite S) : D x y = D y x := by
    have h₀ := covSymm m t hk₀.1
    have h₁ := covSymm (m + 1) t' hk₀.2.1
    let e := (siteCast (levelZero_side_eq b m N)).symm
    change levelZeroCov b m (b * N) ν t (e x) (e y) ^ 3 -
      levelZeroCov b (m + 1) N ν t' x y ^ 3 =
        levelZeroCov b m (b * N) ν t (e y) (e x) ^ 3 -
          levelZeroCov b (m + 1) N ν t' y x ^ 3
    rw [h₀.apply (e x) (e y), h₁.apply x y]
  have hres :
      L⁻¹ ^ 4 * (∑ x : TorusSite S, ∑ z : TorusSite S, firstCoordSq z * D (x + z) x) =
        ∑ x, ∑ z, D x (x + z) * (L⁻¹ ^ 4 * firstCoordSq z) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro z _
    rw [hDsymm (x + z) x]
    ring
  change |shapeDefect b (m + 1) N ν t' (stepS b m N ν t) -
    (S : ℝ)⁻¹ ^ 4 * (∑ x, ∑ z, firstCoordSq z * D (x + z) x)| ≤ _
  rw [he, Hscale, mul_assoc, hres, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  let K := A * (l ^ 6)⁻¹ * (B * L⁻¹ ^ 2 * (√t' + (N : ℝ)⁻¹))
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hsum (x : TorusSite S) :
      ∑ z, |D x (x + z) * (W x (x + z) - L⁻¹ ^ 4 * firstCoordSq z)| ≤ K * (U * L ^ 4) := by
    refine (sum_le_sum fun z _ => hweight x z).trans ?_
    change (∑ z : TorusSite S, K * ((1 + siteNorm (torusLift z) / L) ^ 3 *
      exp (-a * (siteNorm (torusLift z) / L)))) ≤ _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hUrow S L hL₁) hK₀
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (hsum x))) (by positivity)).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ, hcard, K]
  rw [hSN, show L = l * b from pow_succ _ _]
  field_simp

end Phi44.Proofs
