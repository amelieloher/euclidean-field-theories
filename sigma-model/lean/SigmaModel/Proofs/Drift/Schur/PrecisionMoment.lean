module

public import SigmaModel.Proofs.Drift.Schur.Grid
public import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Weighted second moments of the ordinary-grid precision

At the fine decay rate `1/L`, both terms of the precision have the
uniform second moment required in L2336.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem euclNorm_neg (x : Lattice) : euclNorm (-x) = euclNorm x := by
  simp [euclNorm]

private theorem ordinary_diameter {φ : ℝ → ℝ} {L : ℕ}
    (hg : (ordinaryGrid φ L).IsLawful) {x y : Lattice}
    (hxy : (ordinaryGrid φ L).index x = (ordinaryGrid φ L).index y) :
    euclNorm (x - y) ≤ 2 * (L : ℝ) := by
  let e := ordinarySites φ hg
  obtain ⟨⟨X, k⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨Y, l⟩, rfl⟩ := e.surjective y
  have hXY : X = Y := by simpa only [e, ordinarySites_index] using hxy
  subst Y
  have hcoord (i : Fin 2) : |(((e (X, k) - e (X, l)) i : ℤ) : ℝ)| ≤ L := by
    have h₁ : (k i : ℝ) < L := by exact_mod_cast (k i).isLt
    have h₂ : (l i : ℝ) < L := by exact_mod_cast (l i).isLt
    have h₃ : (0 : ℝ) ≤ k i := by positivity
    have h₄ : (0 : ℝ) ≤ l i := by positivity
    simp only [e, Pi.sub_apply, ordinarySites_apply]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [euclNorm, Real.sqrt_le_iff]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
  rw [sq_abs] at h₀ h₁
  exact ⟨by positivity, by nlinarith [sq_nonneg (L : ℝ)]⟩

private theorem avg_row_data {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (Y : Lattice) :
    (∀ x, 0 ≤ g.avg Y x ∧ g.avg Y x ≤ A 0 / (g.side : ℝ) ^ 2) ∧
      Summable (g.avg Y) ∧ (∑' x, g.avg Y x) = 1 := by
  have hweight (x : Lattice) : 0 ≤ g.weight x := by
    unfold StepGrid.weight StepGrid.rawWeight
    apply div_nonneg _ hg.mass_pos.le
    split_ifs
    · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
    · exact le_rfl
  have hwz (x : Lattice) (hx : x ∉ g.block) : g.weight x = 0 := by
    have hi : g.index x ≠ 0 := fun h => hx ((ObsGrid.mem_block_iff_index hg.lawful x).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  let e := Equiv.subRight (g.mat *ᵥ Y)
  refine ⟨fun x => ⟨hweight _, hg.weight_le _⟩,
    e.summable_iff.mpr (summable_of_ne_finset_zero hwz), ?_⟩
  change (∑' x, g.weight (e x)) = 1
  rw [e.tsum_eq, tsum_eq_sum hwz]
  unfold StepGrid.weight
  rw [← Finset.sum_div, div_self hg.mass_pos.ne']

private theorem observation_moment {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hA : 0 ≤ A 0) (x : Lattice) (s : Finset Lattice) :
    let g := ordinaryGrid φ L
    let q := fun y => if g.index x = g.index y then g.avg (g.index x) x * g.avg (g.index x) y else 0
    (∑ y ∈ s, euclNorm (x - y) ^ 2 * Real.exp ((L : ℝ)⁻¹ * euclNorm (x - y)) * q y) ≤
      4 * A 0 * Real.exp 2 := by
  intro g q
  let Y := g.index x
  obtain ⟨hw, hs, ht⟩ := avg_row_data hg Y
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have hle (y : Lattice) : euclNorm (x - y) ^ 2 *
      Real.exp ((L : ℝ)⁻¹ * euclNorm (x - y)) * q y ≤
      (4 * A 0 * Real.exp 2) * g.avg Y y := by
    by_cases he : Y = g.index y
    · have hdist := ordinary_diameter hg.lawful he
      have htilt : (L : ℝ)⁻¹ * euclNorm (x - y) ≤ 2 := by
        rw [inv_mul_eq_div, div_le_iff₀ hL]
        exact hdist
      have hdist₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
      have hq : q y = g.avg Y x * g.avg Y y := ite_eq_left he
      rw [hq, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hw y).1
      have hx : g.avg Y x ≤ A 0 / (L : ℝ) ^ 2 := (hw x).2
      calc
        _ ≤ (((2 * (L : ℝ)) ^ 2) * Real.exp 2) * (A 0 / (L : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul hdist₂ (Real.exp_le_exp.mpr htilt) (Real.exp_pos _).le
            (by positivity)) hx (hw x).1 (by positivity)
        _ = _ := by field_simp; ring
    · rw [show q y = 0 from ite_eq_right he, mul_zero]
      exact mul_nonneg (by positivity) (hw y).1
  calc
    _ ≤ ∑ y ∈ s, (4 * A 0 * Real.exp 2) * g.avg Y y := Finset.sum_le_sum fun y _ => hle y
    _ = (4 * A 0 * Real.exp 2) * ∑ y ∈ s, g.avg Y y := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * A 0 * Real.exp 2) * ∑' y, g.avg Y y :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum s fun y _ => (hw y).1) (by positivity)
    _ = _ := by rw [ht, mul_one]

theorem ordinaryPrecisionMoment {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hA : 0 ≤ A 0) {r M : ℝ}
    (hr : (L : ℝ)⁻¹ ≤ r)
    (hκ : Summable (fun z => |κ z| * (latticeSize z ^ 2 * Real.exp (r * latticeSize z))))
    (hM : (∑' z, |κ z| * (latticeSize z ^ 2 * Real.exp (r * latticeSize z))) ≤ M) :
    ∀ x (s : Finset Lattice),
      (∑ y ∈ s, euclNorm (x - y) ^ 2 * Real.exp ((L : ℝ)⁻¹ * euclNorm (x - y)) *
        |(ordinaryGrid φ L).precision κ x y|) ≤ M + 4 * A 0 * Real.exp 2 := by
  intro x s
  let g := ordinaryGrid φ L
  let q y := if g.index x = g.index y then g.avg (g.index x) x * g.avg (g.index x) y else 0
  let w y := euclNorm (x - y) ^ 2 * Real.exp ((L : ℝ)⁻¹ * euclNorm (x - y))
  have hq (y : Lattice) : 0 ≤ q y := by
    unfold q
    split_ifs
    · exact mul_nonneg ((avg_row_data hg _).1 _).1 ((avg_row_data hg _).1 _).1
    · exact le_rfl
  have hp (y : Lattice) : |g.precision κ x y| ≤ |κ (y - x)| + q y := by
    change |κ (y - x) + q y| ≤ _
    simpa only [abs_of_nonneg (hq y)] using abs_add_le (κ (y - x)) (q y)
  have hk (y : Lattice) : w y * |κ (y - x)| ≤
      |κ (y - x)| * (latticeSize (y - x) ^ 2 * Real.exp (r * latticeSize (y - x))) := by
    have hd : euclNorm (x - y) ≤ latticeSize (y - x) := by
      rw [show x - y = -(y - x) by abel, euclNorm_neg]
      exact euclNorm_le_latticeSize _
    rw [mul_comm (w y)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold w
    refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (mul_le_mul_of_nonneg_right hr ((Real.sqrt_nonneg _).trans hd))
  let f z := |κ z| * (latticeSize z ^ 2 * Real.exp (r * latticeSize z))
  let e := Equiv.subRight x
  have hf : Summable (fun y => f (y - x)) := e.summable_iff.mpr hκ
  have hfk : (∑ y ∈ s, w y * |κ (y - x)|) ≤ M := by
    refine (Finset.sum_le_sum fun y _ => hk y).trans
      ((hf.sum_le_tsum s (fun _ _ => by positivity)).trans ?_)
    exact (e.tsum_eq f).le.trans hM
  calc
    _ ≤ ∑ y ∈ s, w y * (|κ (y - x)| + q y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hp y) (by dsimp [w]; positivity)
    _ = (∑ y ∈ s, w y * |κ (y - x)|) + ∑ y ∈ s, w y * q y := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hfk (observation_moment hg hA x s)

theorem ordinaryPrecisionSummable {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : Summable (fun z => |κ z|)) :
    ∀ x, Summable (fun y => |(ordinaryGrid φ L).precision κ x y|) := by
  intro x
  let g := ordinaryGrid φ L
  let Y := g.index x
  have ha := avg_row_data hg Y
  have hk : Summable (fun y => |κ (y - x)|) := (Equiv.subRight x).summable_iff.mpr hκ
  refine (hk.add (ha.2.1.mul_left (g.avg Y x))).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
  have hq : 0 ≤ g.avg Y x * g.avg Y y := mul_nonneg (ha.1 x).1 (ha.1 y).1
  change |κ (y - x) + (if g.index x = g.index y then g.avg Y x * g.avg Y y else 0)| ≤
    |κ (y - x)| + g.avg Y x * g.avg Y y
  by_cases h : g.index x = g.index y
  · rw [ite_eq_left h]
    exact (abs_add_le (κ (y - x)) (g.avg Y x * g.avg Y y)).trans_eq
      (congrArg (|κ (y - x)| + ·) (abs_of_nonneg hq))
  · rw [ite_eq_right h, add_zero]
    exact le_add_of_nonneg_right hq

end SigmaModel.DriftSchur
