module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Chords, exponential sums and energy bounds for P2:L1156–1164. -/

public section

namespace SigmaModel.CompactMargins
open Compact Bg Bg.PathGeometry

theorem chord_path {n R : ℕ} (q : Config (Site R R) n) {u : ℝ}
    (h : ∀ e, chord q e ≤ u) (x y : Site R R) :
    ‖(q x : Amb n) - q y‖ ≤ siteDist x y * u := by
  have hs := norm_sum_le Finset.univ (pathIncrement (fun x => (q x : Amb n)) x y)
  rw [sum_pathIncrement] at hs
  rw [norm_sub_rev]
  refine hs.trans ?_
  calc
    _ ≤ ∑ j, u := by
      apply Finset.sum_le_sum
      intro j _
      unfold pathIncrement
      dsimp only
      split
      · exact (norm_sub_rev _ _).le.trans (h (pathBond x y j))
      · rw [norm_neg]
        exact (norm_sub_rev _ _).le.trans (h (pathBond x y j))
    _ = _ := by simp [path_length]

theorem energy_le_Ecut {n R : ℕ} [NeZero R] (q : Config (Site R R) n)
    (rate : ℝ) (x : Site R R) : weightedEnergy rate q x ≤ Ecut rate q :=
  le_ciSup (Finite.bddAbove_range _) x

theorem chord_pow_le_Ecut {n R : ℕ} [NeZero R] (q : Config (Site R R) n)
    (rate : ℝ) (e : Bond R) : chord q e ^ p ≤ Ecut rate q := by
  refine le_trans ?_ (energy_le_Ecut q rate e.1)
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun f : Bond R => Real.exp (-rate * bondDistance e.1 f) *
      chord q f ^ p)
    (fun f _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.mem_univ e)
  simpa [bondDistance, siteDist, weightedEnergy] using h

theorem chord_le_of_Ecut {n R : ℕ} [NeZero R] (q : Config (Site R R) n)
    (rate : ℝ) {B : ℝ} (h : Ecut rate q ≤ B) (e : Bond R) :
    chord q e ≤ B ^ (1 / p) := by
  have hp : 0 < p := by norm_num [p]
  have he := Real.rpow_le_rpow (Real.rpow_nonneg (show 0 ≤ chord q e from norm_nonneg _) p)
    ((chord_pow_le_Ecut q rate e).trans h) (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (show 0 ≤ chord q e from norm_nonneg _),
    mul_one_div_cancel hp.ne', Real.rpow_one] at he
  exact he

/-- A rate-dependent upper bound uniform over the torus side. -/
noncomputable def expMass (a : ℝ) : ℝ := 16 * (min a 1)⁻¹ ^ 2

theorem expMass_pos {a : ℝ} (ha : 0 < a) : 0 < expMass a := by
  unfold expMass
  have : 0 < min a 1 := lt_min ha zero_lt_one
  positivity

theorem expMass_of_le_one {a : ℝ} (ha : a ≤ 1) :
    expMass a = 16 * a⁻¹ ^ 2 := by rw [expMass, min_eq_left ha]

private theorem series_bound {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * Real.exp (-a * k)) ∧
      (∑' k : ℕ, ((k : ℝ) + 1) * Real.exp (-a * k)) ≤ 4 * a⁻¹ ^ 2 := by
  let r := Real.exp (-a)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr.le]
  have hex (k : ℕ) : Real.exp (-a * k) = r ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hex, add_mul, one_mul]
  have hs₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hs₂ := summable_geometric_of_lt_one hr.le hr1
  refine ⟨hs₁.add hs₂, ?_⟩
  rw [hs₁.tsum_add hs₂, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
    tsum_geometric_of_lt_one hr.le hr1]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hlow : a / 2 ≤ 1 - r := by
    have h : 1 + a ≤ Real.exp a := Real.add_one_le_exp a |>.trans_eq' (by ring)
    have h' : (1 + a) * r ≤ 1 := by
      calc
        _ ≤ Real.exp a * r := mul_le_mul_of_nonneg_right h hr.le
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hr1.le)]
  have he : r / (1 - r) ^ 2 + (1 - r)⁻¹ = (1 - r)⁻¹ ^ 2 := by
    field_simp
    ring
  rw [he]
  have hinv : (1 - r)⁻¹ ≤ 2 * a⁻¹ := by
    rw [show 2 * a⁻¹ = (a / 2)⁻¹ by field_simp]
    exact (inv_le_inv₀ hden (by positivity)).mpr hlow
  nlinarith [sq_nonneg ((1 - r)⁻¹), mul_nonneg
    (sub_nonneg.mpr hinv) (show 0 ≤ 2 * a⁻¹ + (1 - r)⁻¹ by positivity)]

/-- Exponential site mass on any square torus. -/
theorem site_exp_sum {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ y, Real.exp (-a * siteDist x y) ≤ expMass a := by
  let b := min a 1
  have hb : 0 < b := lt_min ha zero_lt_one
  have hba : b ≤ a := min_le_left _ _
  have h := series_bound hb (min_le_right a 1)
  have hs := TorusShellSum.proof R R x
    (fun k => Real.exp (-b * k)) (fun _ => Real.exp_nonneg _) h.1
  calc
    _ ≤ ∑ y : Site R R, Real.exp (-b * siteDist x y) := by
      gcongr
    _ ≤ 4 * ∑' k : ℕ, ((k : ℝ) + 1) * Real.exp (-b * k) := by
      simpa only [tsum_fintype] using hs.2
    _ ≤ expMass a := by unfold expMass; dsimp [b] at h; linarith [h.2]

theorem bond_exp_sum {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ e : Bond R, Real.exp (-a * bondDistance x e) ≤ 4 * expMass a := by
  classical
  have h (e : Bond R) : Real.exp (-a * bondDistance x e) ≤
      Real.exp (-a * siteDist x e.1) + Real.exp (-a * siteDist x e.tip) := by
    unfold bondDistance
    rcases le_total (siteDist x e.1) (siteDist x e.tip) with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hshift (μ : Fin 2) :
      ∑ y : Site R R, Real.exp (-a * siteDist x (y + step R R μ)) =
        ∑ y : Site R R, Real.exp (-a * siteDist x y) :=
    Equiv.sum_comp (Equiv.addRight (step R R μ)) (fun y => Real.exp (-a * siteDist x y))
  calc
    _ ≤ ∑ e : Bond R, (Real.exp (-a * siteDist x e.1) +
        Real.exp (-a * siteDist x e.tip)) := Finset.sum_le_sum fun e _ => h e
    _ = 4 * ∑ y : Site R R, Real.exp (-a * siteDist x y) := by
      change (∑ e : Site R R × Fin 2, (Real.exp (-a * siteDist x e.1) +
        Real.exp (-a * siteDist x (e.1 + step R R e.2)))) = _
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib, hshift]
      ring
    _ ≤ _ := by gcongr; exact site_exp_sum ha x

theorem bondDistance_triangle {R : ℕ} (x y : Site R R) (e : Bond R) :
    bondDistance x e ≤ siteDist x y + bondDistance y e := by
  unfold bondDistance
  rcases le_total (siteDist y e.1) (siteDist y e.tip) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (dist_triangle _ _ _)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (dist_triangle _ _ _)

theorem site_dist_tip {R : ℕ} (x : Site R R) (e : Bond R) :
    siteDist x e.1 ≤ bondDistance x e + 1 := by
  unfold bondDistance
  rcases le_total (siteDist x e.1) (siteDist x e.tip) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]
    have h₁ := dist_triangle x e.tip e.1
    have h₂ : siteDist e.tip e.1 ≤ 1 := by
      rw [PathGeometry.dist_comm]; exact dist_step_le e
    omega

end SigmaModel.CompactMargins
