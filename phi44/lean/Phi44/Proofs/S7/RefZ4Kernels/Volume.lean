module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Phi44.Proofs.S7.RefZ4Limit.LevelsKernels
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Volume limits and lattice sums

Periodized kernels converge at the residues of fixed sites as the side
increases. The same periodizations identify the volume limit of the two-factor
contraction in paper lines 635 and 652.
-/

open Filter MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs.RefZ4Volume

public abbrev side (n : ℕ) : ℕ := 2 * (n + 1)

public theorem side_tendsto : Tendsto side atTop atTop :=
  (refZ4_tendsto_side 1).congr fun n => one_mul (side n)

public theorem cov (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : Site) :
    Tendsto (fun n => refCov b m (side n) ν t (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop
      (𝓝 (refCovKernelZ4 b m ν t (x - y))) :=
  refZ4_tendsto_diffKernel _ side side_tendsto (fun n => refCov b m (side n) ν t)
    (fun n => ((h b hb ho m ν hν).2.1 _ (refZ4_side_even n) t ht).1) x y

public theorem inv (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : Site) :
    Tendsto (fun n => (refCov b m (side n) ν t)⁻¹ (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop
      (𝓝 (refInvZ4 b m ν t (x - y))) :=
  refZ4_tendsto_diffKernel _ side side_tendsto (fun n x y => (refCov b m (side n) ν t)⁻¹ x y)
    (fun n => ((h b hb ho m ν hν).2.1 _ (refZ4_side_even n) t ht).2.1) x y

public theorem mean (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (i m : ℕ) (hi : i ≤ m) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x y : Site) :
    Tendsto (fun n => condMean b i m (side n) ν t (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop
      (𝓝 (condMeanZ4 b i m ν t x y)) :=
  refZ4_tendsto_pairKernel _ (fun n => b ^ (m - i) * side n) side
    (refZ4_tendsto_side _) side_tendsto (fun n => condMean b i m (side n) ν t)
    (fun n => ((h b hb ho m ν hν).2.1 _ (refZ4_side_even n) t ht).2.2.2.2 i hi) x y

public theorem gamma (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : Site) :
    Tendsto (fun n => refGamma b m (side n) ν t (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop
      (𝓝 (refGammaZ4 b m ν t x y)) :=
  refZ4_tendsto_pairKernel _ (fun n => b * side n) (fun n => b * side n)
    (refZ4_tendsto_side _) (refZ4_tendsto_side _) (fun n => refGamma b m (side n) ν t)
    (fun n => ((h b hb ho m ν hν).2.1 _ (refZ4_side_even n) t ht).2.2.1) x y

public theorem link (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : Site) :
    Tendsto (fun n => refJ b m (side n) ν t (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop
      (𝓝 (refJZ4 b m ν t x y)) :=
  refZ4_tendsto_pairKernel _ (fun n => b * side n) side
    (refZ4_tendsto_side _) side_tendsto (fun n => refJ b m (side n) ν t)
    (fun n => ((h b hb ho m ν hν).2.1 _ (refZ4_side_even n) t ht).2.2.2.1) x y

public theorem dist_eventually (s : ℕ) [NeZero s] (x y : Site) :
    ∀ᶠ n in atTop, torusDist (refZ4Reduce (s * side n) x) (refZ4Reduce _ y) =
      siteNorm (x - y) := by
  filter_upwards [refZ4_eventually_coord (x - y) (refZ4_tendsto_side s)] with n h
  exact refZ4_torusDist_reduce x y h

public theorem dist_eventually_base (x y : Site) :
    ∀ᶠ n in atTop, torusDist (refZ4Reduce (side n) x) (refZ4Reduce _ y) =
      siteNorm (x - y) := by
  filter_upwards [refZ4_eventually_coord (x - y) side_tendsto] with n h
  exact refZ4_torusDist_reduce x y h

public theorem scale_dist_eventually (s : ℕ) [NeZero s] (x y : Site) :
    ∀ᶠ n in atTop, torusDist (refZ4Reduce (s * side n) x) (scaleSite s (refZ4Reduce (side n) y)) =
      siteNorm (x - (s : ℤ) • y) := by
  filter_upwards [dist_eventually s x ((s : ℤ) • y)] with n h
  rw [refZ4_scaleSite_reduce, h]

private theorem mean_shift {b : ℕ} [NeZero b] (i m : ℕ) (ν t : ℝ) (x y u : Site) :
    condMeanZ4 b i m ν t (x + ((b ^ (m - i) : ℕ) : ℤ) • u) (y + u) =
      condMeanZ4 b i m ν t x y := by
  unfold condMeanZ4
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro q
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

private theorem meanRow_periodize (h : ReferenceZ4.limit.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N) :
    HasSum (fun v : Site => condMeanZ4 b i m ν t (torusLift x) (torusLift y + (N : ℤ) • v))
      (condMean b i m N ν t x y) := by
  have H := ((h b hb ho m ν hν).2.1 N hN t ht).2.2.2.2 i hi x y
  refine ((Equiv.neg Site).hasSum_iff.mpr H).congr_fun fun v => ?_
  symm
  change condMeanZ4 b i m ν t (torusLift x + ((b ^ (m - i) * N : ℕ) : ℤ) • (-v)) (torusLift y) = _
  rw [Nat.cast_mul, ← smul_smul, smul_neg,
    show torusLift y = (torusLift y + (N : ℤ) • v) + -((N : ℤ) • v) by abel,
    mean_shift]
  congr 1
  abel

/-- Passing the constant mode to the lattice uses the tiling in the coarse variable. -/
public theorem mean_row_total_pos (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b]
    (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t B : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (H : ∀ (N : ℕ) [NeZero N], Even N → ∀ x : TorusSite (b ^ m * N),
      ∑ y, condMean b 0 m N ν t x y = B) (x : Site) :
    HasSum (fun y => condMeanZ4 b 0 m ν t x y) B := by
  obtain ⟨n, hn⟩ := (refZ4_eventually_coord x (refZ4_tendsto_side (b ^ m))).exists
  have hx : torusLift (refZ4Reduce (b ^ m * side n) x) = x := refZ4_torusLift_reduce x hn
  have hrow (y : TorusSite (side n)) :
      HasSum (fun v : Site => condMeanZ4 b 0 m ν t x (torusLift y + (side n : ℤ) • v))
        (condMean b 0 m (side n) ν t (refZ4Reduce _ x) y) := by
    simpa only [Nat.sub_zero, hx] using
      meanRow_periodize h hb ho (refZ4_side_even n) 0 m (Nat.zero_le _) hν ht (refZ4Reduce _ x) y
  have hs := refZ4_summable_of_cosets (M := side n) (condMeanZ4 b 0 m ν t x) (fun a => (hrow a).summable)
  convert hs.hasSum using 1
  rw [← refZ4_tsum_tile (M := side n) _ hs]
  rw [← H (side n) (refZ4_side_even n) (refZ4Reduce _ x)]
  exact Finset.sum_congr rfl fun y _ => (hrow y).tsum_eq.symm

/-- Two periodized columns contract to the scalar product of the lattice columns. -/
public theorem tendsto_periodized_pair (f g : Site → ℝ) (hf : Summable f) (hg : Summable g)
    (M : ℕ → ℕ) [hMz : ∀ n, NeZero (M n)] (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => ∑ a : TorusSite (M n), (∑' v, f (torusLift a + (M n : ℤ) • v)) *
      ∑' v, g (torusLift a + (M n : ℤ) • v)) atTop (𝓝 (∑' z, f z * g z)) := by
  let G := ∑' z, |g z|
  let per (N : ℕ) (z : Site) := ∑' v, g (z + (N : ℤ) • v)
  have hper (N : ℕ) [NeZero N] (z : Site) : |per N z| ≤ G := by
    have hg' := hg.abs.comp_injective (refZ4_period_injective N z)
    exact (norm_tsum_le_tsum_norm (f := fun v : Site => g (z + (N : ℤ) • v)) (by
      simpa only [Real.norm_eq_abs, Function.comp_def] using hg')).trans
      (tsum_comp_le_tsum_of_inj hg.abs (fun _ => abs_nonneg _) (refZ4_period_injective N z))
  have hb (n : ℕ) (z : Site) : ‖f z * per (M n) z‖ ≤ |f z| * G := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hper _ _) (abs_nonneg _)
  have hsum (n : ℕ) : Summable (fun z => f z * per (M n) z) :=
    (hf.abs.mul_right G).of_norm_bounded (hb n)
  have hshift (N : ℕ) (z w : Site) : per N (z + (N : ℤ) • w) = per N z := by
    unfold per
    rw [← (Equiv.addLeft w).tsum_eq (fun v : Site => g (z + (N : ℤ) • v))]
    simp only [Equiv.coe_addLeft, smul_add, add_assoc]
  have he (n : ℕ) :
      ∑ a : TorusSite (M n), (∑' v, f (torusLift a + (M n : ℤ) • v)) *
        ∑' v, g (torusLift a + (M n : ℤ) • v) = ∑' z, f z * per (M n) z := by
    rw [← refZ4_tsum_tile (M := M n) _ (hsum n)]
    exact Finset.sum_congr rfl fun a _ => by simp only [hshift, tsum_mul_right, per]
  simp only [he]
  refine tendsto_tsum_of_dominated_convergence (hf.abs.mul_right G) (fun z => ?_)
    (Eventually.of_forall hb)
  exact ((refZ4_tendsto_periodize g hg z).comp hM).const_mul _

end Phi44.Proofs.RefZ4Volume
