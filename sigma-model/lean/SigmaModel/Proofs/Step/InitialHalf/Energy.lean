module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# InitialDensityHalf: removed energy

The level-zero diagonal root (L1096) gives the deleted squares, and the surrogate
loss on every assigned long bond satisfies L1099–L1100.
-/

@[expose] public section

namespace SigmaModel.InitialHalf

open scoped Classical

variable {G : Type} [AddCommGroup G] (T : Periods G) {n : ℕ}

theorem base_apply (S : StepGeometry)
    (hS : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0)
    (g : Bond 0 → Amb n) (e : Bond 0) :
    S.apply 0 g e = √(1 - S.c₀) • g e := by
  unfold StepGeometry.apply
  rw [tsum_eq_single (0 : Site 0 0)]
  · simp [hS, ite_smul]
  · intro y hy
    simp [hS, hy]

theorem base_square (S : StepGeometry)
    (hS : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0)
    (hc : S.c₀ ≤ 1) (q : Config G n) (e : EdgeOf G) :
    ‖S.apply 0 (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 =
      (1 - S.c₀) * ‖T.diff q e‖ ^ 2 := by
  rw [base_apply S hS, DriftFiniteSide.extended_bondDiff]
  simp only [Periods.liftBond, LocSiteSums.toLattice_toPlane, T.proj_lift]
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hc)]

/-- The first-square loss on one long bond. -/
noncomputable def firstLoss (S : StepGeometry) (u r : ℝ) : ℝ :=
  S.c₀ * r ^ 2 / 2 - S.dStar * u * r

theorem firstLoss_lower (S : StepGeometry) (hd : 0 < S.dStar)
    (hsmall : S.dStar < S.c₀ / 16) {u r : ℝ} (hu : 0 ≤ u) (hr : u ≤ r) :
    S.c₀ * r ^ 2 / 4 ≤ firstLoss S u r := by
  have hr0 := hu.trans hr
  have hc : 0 ≤ S.c₀ := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hr (mul_nonneg hd.le hr0)
  have h₂ := mul_le_mul_of_nonneg_right (show S.dStar ≤ S.c₀ / 4 by linarith)
    (sq_nonneg r)
  unfold firstLoss
  nlinarith only [h₁, h₂]

theorem loss_lower (S : StepGeometry) (hd : 0 < S.dStar)
    (hsmall : S.dStar < S.c₀ / 16) {β p u r : ℝ} (hβ : 0 ≤ β)
    (hu : 0 ≤ u) (hr : u ≤ r) (hcost : p ^ 2 / 2 ≤ β * u ^ 2) :
    S.c₀ / 8 * p ^ 2 ≤ β * firstLoss S u r := by
  have hc : 0 ≤ S.c₀ := by linarith
  calc
    _ ≤ S.c₀ / 4 * (β * u ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hcost (show 0 ≤ S.c₀ / 4 by positivity)]
    _ ≤ β * (S.c₀ * r ^ 2 / 4) := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hr 2)
        (mul_nonneg hβ (show 0 ≤ S.c₀ / 4 by positivity))
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstLoss_lower S hd hsmall hu hr) hβ

/-- Midpoint distance at a given lifted displacement. -/
noncomputable def midDist (μ ν : Fin 2) (z : Lattice) : ℝ :=
  bondDist (0, μ) (toPlane z, ν)

theorem midDist_formula (μ ν : Fin 2) (z : Lattice) :
    midDist μ ν z =
      |-(z 0 : ℝ) + ((if μ = 0 then 1 else 0) - if ν = 0 then 1 else 0) / 2| +
      |-(z 1 : ℝ) + ((if μ = 1 then 1 else 0) - if ν = 1 then 1 else 0) / 2| := by
  change |((0 - z 0 : ℤ) : ℝ) +
    ((if μ = 0 then 1 else 0) - if ν = 0 then 1 else 0) / 2| +
    |((0 - z 1 : ℤ) : ℝ) +
    ((if μ = 1 then 1 else 0) - if ν = 1 then 1 else 0) / 2| = _
  simp

theorem midDist_shift (e f : EdgeOf Lattice) :
    bondDist (toPlane e.1, e.2) (toPlane f.1, f.2) =
      midDist e.2 f.2 (f.1 - e.1) := by
  rw [midDist_formula]
  change |((e.1 0 - f.1 0 : ℤ) : ℝ) +
    ((if e.2 = 0 then 1 else 0) - if f.2 = 0 then 1 else 0) / 2| +
    |((e.1 1 - f.1 1 : ℤ) : ℝ) +
    ((if e.2 = 1 then 1 else 0) - if f.2 = 1 then 1 else 0) / 2| = _
  simp only [Pi.sub_apply, Int.cast_sub, neg_sub]

theorem midDist_nonneg (μ ν : Fin 2) (z : Lattice) : 0 ≤ midDist μ ν z := by
  rw [midDist_formula]
  positivity

theorem midDist_norm (μ ν : Fin 2) (z : Lattice) :
    (stepNorm z : ℝ) ≤ midDist μ ν z + 1 := by
  rw [midDist_formula]
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  have h (a b : ℝ) : |a| ≤ |-a + b| + |b| := by
    calc
      _ = |(-a + b) - b| := by rw [add_sub_cancel_right, abs_neg]
      _ ≤ _ := abs_sub _ _
  have h₀ := h (z 0) (((if μ = 0 then 1 else 0) - if ν = 0 then 1 else 0) / 2)
  have h₁ := h (z 1) (((if μ = 1 then 1 else 0) - if ν = 1 then 1 else 0) / 2)
  fin_cases μ <;> fin_cases ν <;> norm_num at h₀ h₁ ⊢ <;> linarith

theorem diff_le_two (q : Config G n) (e : EdgeOf G) : ‖T.diff q e‖ ≤ 2 := by
  unfold Periods.diff
  exact (norm_sub_le _ _).trans (by norm_num)

/-- A long bond witnesses deletion of the square at the first bond. -/
def hit (R u : ℝ) (q : Config G n) (e f : EdgeOf G) : Prop :=
  ∃ z : Lattice, T.proj z = f.1 - e.1 ∧
    u * Real.exp (midDist e.2 f.2 z / R) < ‖T.diff q f‖

theorem hit_long {R u : ℝ} (hR : 0 < R) (hu : 0 ≤ u)
    {q : Config G n} {e f : EdgeOf G} (h : hit T R u q e f) :
    u < ‖T.diff q f‖ := by
  obtain ⟨z, _, hz⟩ := h
  exact (le_mul_of_one_le_right hu
    (Real.one_le_exp (div_nonneg (midDist_nonneg _ _ _) hR.le))).trans_lt hz

theorem hit_dist {R u : ℝ} (hR : 0 < R) (hu : 0 < u)
    {q : Config G n} {e f : EdgeOf G} {z : Lattice}
    (hz : u * Real.exp (midDist e.2 f.2 z / R) < ‖T.diff q f‖) :
    (stepNorm z : ℝ) < R * Real.log (2 / u) + 1 := by
  have h := hz.trans_le (diff_le_two T q f)
  have hh : midDist e.2 f.2 z / R < Real.log (2 / u) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log (by positivity)]
    exact (lt_div_iff₀ hu).mpr (by rwa [mul_comm])
  have hh' := (div_lt_iff₀ hR).mp hh
  linarith [midDist_norm e.2 f.2 z]

theorem mask_iff_hit (R u : ℝ) (q : Config G n) (e : EdgeOf G) :
    T.mask R u q e = if ∃ f : EdgeOf G, hit T R u q e f then 0 else 1 := by
  classical
  unfold Periods.mask
  have he : (¬ ∀ f : Bond 0, ‖bondDiff (T.extend q) f‖ ≤
      u * Real.exp (bondDist (T.liftBond e) f / R)) ↔
      ∃ f : EdgeOf G, hit T R u q e f := by
    push Not
    constructor
    · rintro ⟨f, hf⟩
      let f' : EdgeOf Lattice := (toLattice f.1, f.2)
      have hfp : toPlane f'.1 = f.1 := by
        rcases f with ⟨⟨a, b⟩, ν⟩
        rfl
      refine ⟨T.projEdge f', f'.1 - T.lift e.1, by simp [Periods.projEdge, T.proj_lift], ?_⟩
      have hm := midDist_shift (T.lift e.1, e.2) f'
      rw [hfp] at hm
      change u * Real.exp (midDist e.2 f'.2 (f'.1 - T.lift e.1) / R) <
        ‖T.diff q (T.projEdge f')‖
      change bondDist (T.liftBond e) f = midDist e.2 f'.2 (f'.1 - T.lift e.1) at hm
      rw [← hm]
      change u * Real.exp (bondDist (T.liftBond e) f / R) <
        ‖T.diff q (T.proj (toLattice f.1), f.2)‖
      rw [DriftFiniteSide.extended_bondDiff] at hf
      exact hf
    · rintro ⟨f, z, hz, hf⟩
      let f' : EdgeOf Lattice := (T.lift e.1 + z, f.2)
      refine ⟨(toPlane f'.1, f'.2), ?_⟩
      have hm := midDist_shift (T.lift e.1, e.2) f'
      rw [show f'.1 - (T.lift e.1, e.2).1 = z by dsimp [f']; abel] at hm
      rw [show T.liftBond e = (toPlane (T.lift e.1), e.2) from rfl, hm,
        DriftFiniteSide.extended_bondDiff, LocSiteSums.toLattice_toPlane]
      have hproj : T.proj f'.1 = f.1 := by dsimp [f']; rw [map_add, T.proj_lift, hz]; abel
      rw [hproj]
      exact hf
  by_cases h : ∀ f : Bond 0, ‖bondDiff (T.extend q) f‖ ≤
      u * Real.exp (bondDist (T.liftBond e) f / R)
  · simp [h, show ¬ ∃ f : EdgeOf G, hit T R u q e f from fun hf => (he.mpr hf) h]
  · rw [ite_eq_right h, ite_eq_left (he.mp h)]

end SigmaModel.InitialHalf
