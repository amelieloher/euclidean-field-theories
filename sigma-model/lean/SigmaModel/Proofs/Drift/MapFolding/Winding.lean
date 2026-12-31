module

public import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Length of a winding in `DriftMapFolding`

L2238–L2240 and L2435–L2438. A closed walk on the square quotient whose
displacements do not close on the plane has length at least the side.
-/

public section

namespace SigmaModel.DriftMapFold

theorem square_long (s : ℕ) [NeZero s] : (Periods.square s s).Long s := by
  intro z hn hz
  have hcoord : ∃ a : Fin 2, z a ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨a, ha⟩ := hcoord
  have hc : ((z a : ℤ) : ZMod s) = 0 := by
    fin_cases a
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (z a) s).mp hc
  have hle : s ≤ (z a).natAbs := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr hd)
    simpa only [Int.natAbs_natCast] using h
  have hr : (s : ℝ) ≤ |(z a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hle
  exact hr.trans (ObsTorus.coord_abs_le z a)

theorem winding_sum_bound {ι : Type*} {f g length : ι → ℝ} {c D s : ℝ}
    (hc : 0 ≤ c) (hg : Summable g) (hg₀ : ∀ z, 0 ≤ g z)
    (hw : ∀ z, f z ≠ 0 → s ≤ length z ∧ D ≤ length z)
    (hb : ∀ z, |f z| ≤ g z * Real.exp (-(2 * c) * length z)) :
    Summable (fun z => |f z|) ∧
    Real.exp (c * D) * |∑' z, f z| ≤ Real.exp (-c * s) * ∑' z, g z := by
  have hle (z : ι) : Real.exp (c * D) * |f z| ≤ Real.exp (-c * s) * g z := by
    by_cases hz : f z = 0
    · simpa [hz] using mul_nonneg (Real.exp_pos (-c * s)).le (hg₀ z)
    obtain ⟨hs, hD⟩ := hw z hz
    calc
      Real.exp (c * D) * |f z|
          ≤ Real.exp (c * D) * (g z * Real.exp (-(2 * c) * length z)) :=
        mul_le_mul_of_nonneg_left (hb z) (Real.exp_pos _).le
      _ = g z * Real.exp (c * D - 2 * c * length z) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
      _ ≤ g z * Real.exp (-c * s) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hg₀ z)
        nlinarith [mul_le_mul_of_nonneg_left hs hc, mul_le_mul_of_nonneg_left hD hc]
      _ = _ := mul_comm _ _
  have hsum := (hg.mul_left (Real.exp (-c * s))).of_nonneg_of_le
    (fun z => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hle
  have hf : Summable (fun z => |f z|) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
      using hsum.mul_left (Real.exp (c * D))⁻¹
  refine ⟨hf, ?_⟩
  have ht : |∑' z, f z| ≤ ∑' z, |f z| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)
  calc
    Real.exp (c * D) * |∑' z, f z| ≤ Real.exp (c * D) * ∑' z, |f z| :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ ≤ _ := by
      simpa only [tsum_mul_left] using hsum.tsum_le_tsum hle (hg.mul_left (Real.exp (-c * s)))

/-- Compare closing cycles on the square quotient and on the plane, once the
tree displacements have been lifted. The summable majorant is unweighted. -/
theorem cycle_closure_sum_bound (s : ℕ) [NeZero s] {ι J : Type*}
    (δ : ι → J → Lattice) {f g length : ι → ℝ} {c D : ℝ}
    (hc : 0 ≤ c) (hg : Summable g) (hg₀ : ∀ z, 0 ≤ g z)
    (hℓ : ∀ z, 0 ≤ length z) (hD : ∀ z, D ≤ length z)
    (hcycle : ∀ z j, euclNorm (δ z j) ≤ length z)
    (hb : ∀ z, |f z| ≤ g z * Real.exp (-(2 * c) * length z)) :
    open Classical in
    let torus z := if ∀ j, (Periods.square s s).proj (δ z j) = 0 then f z else 0
    let plane z := if ∀ j, δ z j = 0 then f z else 0
    Real.exp (c * D) * |(∑' z, torus z) - ∑' z, plane z| ≤
      Real.exp (-c * s) * ∑' z, g z := by
  classical
  intro torus plane
  have hb' (z : ι) : |f z| ≤ g z := by
    calc
      |f z| ≤ g z * Real.exp (-(2 * c) * length z) := hb z
      _ ≤ g z * 1 := by
        have h : -(2 * c) * length z ≤ 0 := by nlinarith [mul_nonneg hc (hℓ z)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr h) (hg₀ z)
      _ = g z := mul_one _
  have htorus : Summable torus := by
    apply Summable.of_norm
    refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    dsimp only [torus]
    split <;> simp [Real.norm_eq_abs, hb', hg₀]
  have hplane : Summable plane := by
    apply Summable.of_norm
    refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    dsimp only [plane]
    split <;> simp [Real.norm_eq_abs, hb', hg₀]
  have hcompat (z : ι) (h : ∀ j, δ z j = 0) :
      ∀ j, (Periods.square s s).proj (δ z j) = 0 := fun j => by simp [h j]
  have hw (z : ι) (hz : torus z - plane z ≠ 0) : (s : ℝ) ≤ length z ∧ D ≤ length z := by
    have hp : ¬ ∀ j, δ z j = 0 := fun h => hz (by simp [torus, plane, h])
    have ht : ∀ j, (Periods.square s s).proj (δ z j) = 0 := by
      by_contra ht
      exact hz (by simp [torus, plane, ht, hp])
    obtain ⟨j, hj⟩ := not_forall.mp hp
    exact ⟨(square_long s _ hj (ht j)).trans (hcycle z j), hD z⟩
  have hdiff (z : ι) : |torus z - plane z| ≤ g z * Real.exp (-(2 * c) * length z) := by
    have hnonneg : 0 ≤ g z * Real.exp (-(2 * c) * length z) :=
      mul_nonneg (hg₀ z) (Real.exp_pos _).le
    by_cases hp : ∀ j, δ z j = 0
    · simpa [torus, plane, hp, hcompat z hp] using hnonneg
    by_cases ht : ∀ j, (Periods.square s s).proj (δ z j) = 0
    · simpa [torus, plane, hp, ht] using hb z
    · simpa [torus, plane, hp, ht] using hnonneg
  rw [← htorus.tsum_sub hplane]
  exact (winding_sum_bound hc hg hg₀ hw hdiff).2

open Filter in
open scoped Topology in
theorem tendsto_cycle_closure {ι J : Type*} [Finite J] (δ : ι → J → Lattice)
    {f : ι → ℝ} (hf : Summable (fun z => |f z|)) :
    open Classical in
    Tendsto (fun s : ℕ => ∑' z, if
      ∀ j, (Periods.square (s + 3) (s + 3)).proj (δ z j) = 0 then f z else 0) atTop
      (𝓝 (∑' z, if ∀ j, δ z j = 0 then f z else 0)) := by
  classical
  have h (z : ι) (j : J) : ∀ᶠ s : ℕ in atTop,
      (Periods.square (s + 3) (s + 3)).proj (δ z j) = 0 ↔ δ z j = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (euclNorm (δ z j))
    filter_upwards [eventually_ge_atTop N] with s hs
    refine ⟨fun hp => ?_, fun hz => by simp [hz]⟩
    by_contra hz
    have hb := square_long (s + 3) _ hz hp
    have hle : (N : ℝ) ≤ (↑(s + 3) : ℝ) := by exact_mod_cast hs.trans (Nat.le_add_right _ _)
    exact (not_lt_of_ge (hle.trans hb)) hN
  apply tendsto_tsum_of_dominated_convergence hf
  · intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr (h z)] with s hs
    simp only [hs]
  · exact Eventually.of_forall fun s z => by split <;> simp [Real.norm_eq_abs]

end SigmaModel.DriftMapFold
