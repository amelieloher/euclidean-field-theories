module

public import Phi44.Proofs.S1011.Block.TorusBlock
public import Phi44.Proofs.S1011.Block.Quadrature
public import Phi44.Defs.S1011.TwoTori
import Phi44.Proofs.S1011.Block.Geometry
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The fourth-power sum of the reference covariance column

The pointwise limit from line 3787 passes to a lattice sum by the
summable fourth power of the bound `e.column` from line 3597.
-/

noncomputable section

open Set Filter Matrix
open scoped Matrix Topology

namespace Phi44.Proofs.BlockCells

private theorem refColumn_eq_sum {b N : ℕ} [NeZero b] [NeZero N]
    (m : ℕ) (ν t : ℝ) (h : (refCov b m N ν t).PosDef) (x : TorusSite (b ^ m * N)) :
    (condMean b 0 m N ν t * refCov b m N ν t) x 0 =
      ((b : ℝ) ^ m)⁻¹ ^ 3 * ∑ z ∈ centredBlock (b ^ m),
        refCov b 0 (b ^ m * N) ν (t / ((b : ℝ) ^ m) ^ 2) x (blockReduce (b ^ m * N) z) := by
  rw [BlockGeometry.blockReference_column m ν t h]
  have hr := blockRow_zero_sum (s := b ^ m) (N := N)
    (fun z => refCov b 0 (b ^ m * N) ν (t / ((b : ℝ) ^ m) ^ 2) x z)
  have he : refCov b 0 (b ^ m * N) ν (t / ((b : ℝ) ^ m) ^ 2) = (refEnergy b m N ν t)⁻¹ := by
    rw [block_refCov_zero_eq, refEnergy]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [mul_comm ((refEnergy b m N ν t)⁻¹ x _)]
  rw [← he]
  simpa only [Matrix.mulVec, dotProduct, Nat.cast_pow] using hr

private theorem reference_fine_dom {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ)
    {ν t : ℝ} (h : Even N ∧ ν ∈ Icc (1 / 2 : ℝ) 2 ∧ t ∈ Ioc (0 : ℝ) 1 ∧ 1 ≤ t * (N : ℝ) ^ 2) :
    Even (b ^ m * N) ∧ ν ∈ Icc (1 / 2 : ℝ) 2 ∧
      t / ((b : ℝ) ^ m) ^ 2 ∈ Ioc (0 : ℝ) 1 ∧
        1 ≤ (t / ((b : ℝ) ^ m) ^ 2) * ((b ^ m * N : ℕ) : ℝ) ^ 2 := by
  obtain ⟨he, hn, ht, hmass⟩ := h
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hp : (1 : ℝ) ≤ (b : ℝ) ^ m := one_le_pow₀ hb
  have hp₂ : (1 : ℝ) ≤ ((b : ℝ) ^ m) ^ 2 := one_le_pow₀ hp
  refine ⟨he.mul_left _, hn, ⟨by positivity [ht.1], (div_le_self ht.1.le hp₂).trans ht.2⟩, ?_⟩
  convert hmass using 1
  push_cast
  field_simp

private theorem centered_sum {N : ℕ} [NeZero N] (F : TorusSite N → ℝ) :
    (∑' x : Site, if blockLift (blockReduce N x) = x then F (blockReduce N x) else 0) = ∑ x, F x := by
  classical
  let S := (Finset.univ : Finset (TorusSite N)).image blockLift
  have hmem (x : Site) : x ∈ S ↔ blockLift (blockReduce N x) = x := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      rw [blockReduce_lift]
    · intro hx
      exact ⟨blockReduce N x, hx⟩
  have hi : Function.Injective (blockLift (N := N)) := fun x y h => by
    simpa only [blockReduce_lift] using congrArg (blockReduce N) h
  rw [tsum_eq_sum (s := S) (fun x hx => ite_eq_right (fun h => hx ((hmem x).mpr h))),
    Finset.sum_image (fun x _ y _ h => hi h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [blockReduce_lift, ite_true]

/-- At fixed block level the reference fourth-power sum tends to the infinite-lattice sum. -/
public theorem blockReferenceSum_tendsto
    (hRef : GaussianReference.Stmt) (_hG : LatticeGreen.asymptotics.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {ν t : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hν : Tendsto ν atTop (𝓝 a))
    (ht : Tendsto t atTop (𝓝 0))
    (hdom : ∀ᶠ n in atTop, Even (N n) ∧ ν n ∈ Icc (1 / 2 : ℝ) 2 ∧
      t n ∈ Ioc (0 : ℝ) 1 ∧ 1 ≤ t n * (N n : ℝ) ^ 2) :
    Tendsto (fun n => latticeBlockIntegral b m (N n) (ν n) (t n)) atTop
      (𝓝 (a⁻¹ ^ 4 * ∑' x, blockGreenProfile (b ^ m) x ^ 4)) := by
  classical
  let s := b ^ m
  have hs : 0 < s := NeZero.pos _
  have hsodd : Odd s := ho.pow
  let L (n : ℕ) := s * N n
  let u (n : ℕ) := t n / ((b : ℝ) ^ m) ^ 2
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hN.eventually (eventually_ge_atTop k)] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left _ hs)
  have hU : Tendsto u atTop (𝓝 0) := by simpa only [zero_div] using ht.div_const (((b : ℝ) ^ m) ^ 2)
  have hdom' : ∀ᶠ n in atTop, Even (L n) ∧ ν n ∈ Icc (1 / 2 : ℝ) 2 ∧
      u n ∈ Ioc (0 : ℝ) 1 ∧ 1 ≤ u n * (L n : ℝ) ^ 2 :=
    hdom.mono fun n hn => reference_fine_dom (b := b) (N := N n) m hn
  let E (n : ℕ) (x : TorusSite (L n)) := (condMean b 0 m (N n) (ν n) (t n) *
    refCov b m (N n) (ν n) (t n)) x 0
  let F (n : ℕ) (x : Site) :=
    if blockLift (blockReduce (L n) x) = x then E n (blockReduce (L n) x) ^ 4 else 0
  have hRef' := hRef
  obtain ⟨c, _, C, hC, hmain⟩ := hRef'
  have hCpos : ∀ᶠ n in atTop, (refCov b m (N n) (ν n) (t n)).PosDef := by
    filter_upwards [hdom] with n hn
    exact ((hmain b hb ho).1 (N n) hn.1 m (ν n) hn.2.1 (t n) hn.2.2.1).1
  have hfCov : ∀ᶠ n in atTop, ∀ x y, |refCov b 0 (L n) (ν n) (u n) x y| ≤
      C / (1 + torusDist x y) ^ 2 := by
    filter_upwards [hdom'] with n hn
    exact ((hmain b hb ho).1 (L n) hn.1 0 (ν n) hn.2.1 (u n) hn.2.2.1).2.2.2.2.2.2.2.1 hn.2.2.2
  have hpw (x : Site) : Tendsto (fun n => F n x) atTop
      (𝓝 (a⁻¹ ^ 4 * blockGreenProfile s x ^ 4)) := by
    have hc (z : Site) := blockReferenceFine_tendsto hRef hb ho hL ha hν hU hdom' x z
    have hsum : Tendsto (fun n => (s : ℝ)⁻¹ ^ 3 * ∑ z ∈ centredBlock s,
        refCov b 0 (L n) (ν n) (u n) (blockReduce (L n) x) (blockReduce (L n) z))
        atTop (𝓝 (a⁻¹ * blockGreenProfile s x)) := by
      have hh := (tendsto_finsetSum (centredBlock s) (fun z _ => hc z)).const_mul ((s : ℝ)⁻¹ ^ 3)
      convert hh using 1
      rw [blockGreenProfile, ← Finset.mul_sum]
      ring_nf
    have ht4 := hsum.pow 4
    rw [mul_pow] at ht4
    refine ht4.congr' ?_
    filter_upwards [hCpos, blockLift_reduce_eventually hL x] with n hn hx
    dsimp only [F]
    rw [ite_eq_left hx]
    dsimp only [E]
    rw [refColumn_eq_sum m (ν n) (t n) hn]
    simp only [s, Nat.cast_pow, L, u]
  let K := ((b : ℝ) ^ m)⁻¹ ^ 3 * (centredBlock s).card * (C * (2 + 2 * (s : ℝ)) ^ 2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hbound : ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ K ^ 4 * ((1 + siteNorm x) ^ 8)⁻¹ := by
    filter_upwards [hCpos, hfCov] with n hn hcov
    intro x
    by_cases hx : blockLift (blockReduce (L n) x) = x
    · let y := blockReduce (L n) x
      have hentry (z : Site) (hz : z ∈ centredBlock s) :
          |refCov b 0 (L n) (ν n) (u n) y (blockReduce (L n) z)| ≤
            C * (2 + 2 * (s : ℝ)) ^ 2 / (1 + siteNorm x) ^ 2 := by
        have hdist := blockLift_dist_le y hz
        change 1 + siteNorm (blockLift y) ≤ _ at hdist
        rw [show blockLift y = x from hx] at hdist
        have ht0 : 0 ≤ torusDist y (blockReduce (L n) z) := Real.sqrt_nonneg _
        have hx0 : 0 ≤ siteNorm x := Real.sqrt_nonneg _
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + siteNorm x) hdist 2
        apply (hcov y (blockReduce (L n) z)).trans
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_pow] at hsq
        exact (mul_le_mul_of_nonneg_left hsq hC.le).trans_eq (by ring)
      have hE : |E n y| ≤ K * ((1 + siteNorm x) ^ 2)⁻¹ := by
        dsimp only [E]
        rw [refColumn_eq_sum m (ν n) (t n) hn, abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hentry)) (by positivity)).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        unfold K
        ring
      dsimp only [F]
      rw [ite_eq_left hx, Real.norm_eq_abs, abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) hE 4).trans_eq ?_
      rw [mul_pow, inv_pow, ← pow_mul]
    · dsimp only [F]
      rw [ite_eq_right hx, norm_zero]
      positivity
  have hsumm := block_summable_decay.mul_left (K ^ 4)
  have hlim := tendsto_tsum_of_dominated_convergence hsumm hpw hbound
  rw [tsum_mul_left] at hlim
  refine hlim.congr fun n => ?_
  exact centered_sum (fun x => E n x ^ 4)

end Phi44.Proofs.BlockCells
