module

public import SigmaModel.Statements.Pred.Forms
import SigmaModel.Proofs.Compact.GridFacts.Lift
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Compact.Covariance.Coercivity

/-! Block-average estimates for CutForms, P2:L2398–2408. -/

public section

namespace SigmaModel.Pred.Forms

open Compact
open scoped Matrix

private theorem liftAxis_diameter (g : Grid) (hg : g.Legal) (x y : ℤ)
    (hxy : g.liftAxis x = g.liftAxis y) :
    (x - y).natAbs ≤ g.L + 1 := by
  have hf : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
  have hres (z : ℤ) : (z % (g.fine : ℤ)).toNat < g.fine := by
    have h₁ := Int.emod_nonneg z hf.ne'
    have h₂ := Int.emod_lt_of_pos z hf
    omega
  have hidx (z : ℤ) :
      (axisIndex g.L g.remainder (z % (g.fine : ℤ)).toNat : ℤ) < g.coarse := by
    exact_mod_cast CompactGridFacts.axisIndex_lt hg (hres z)
  have hdiv (z : ℤ) : g.liftAxis z / (g.coarse : ℤ) = z / (g.fine : ℤ) := by
    have hz : (axisIndex g.L g.remainder (z % (g.fine : ℤ)).toNat : ℤ) /
        (g.coarse : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by positivity) (hidx z)
    rw [Grid.liftAxis, mul_comm (z / (g.fine : ℤ)), Int.mul_add_ediv_left _ _ hc.ne',
      hz, add_zero]
  have hq : x / (g.fine : ℤ) = y / (g.fine : ℤ) := by rw [← hdiv, hxy, hdiv]
  unfold Grid.liftAxis at hxy
  rw [hq, add_right_inj] at hxy
  have hi : axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat =
      axisIndex g.L g.remainder (y % (g.fine : ℤ)).toNat := by exact_mod_cast hxy
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hx := CompactGridFacts.axisIndex_interval (r := g.remainder)
    (x := (x % (g.fine : ℤ)).toNat) hL
  have hy := CompactGridFacts.axisIndex_interval (r := g.remainder)
    (x := (y % (g.fine : ℤ)).toNat) hL
  rw [hi] at hx
  rw [CompactGridFacts.start_succ g] at hx hy
  have hw : g.width (axisIndex g.L g.remainder (y % (g.fine : ℤ)).toNat) ≤ g.L + 1 := by
    unfold Grid.width
    split <;> omega
  have hdiff : x - y = x % (g.fine : ℤ) - y % (g.fine : ℤ) := by
    have hx := Int.ediv_mul_add_emod x (g.fine : ℤ)
    have hy := Int.ediv_mul_add_emod y (g.fine : ℤ)
    rw [hq] at hx
    omega
  rw [hdiff]
  have := Int.emod_nonneg x hf.ne'
  have := Int.emod_nonneg y hf.ne'
  omega

private theorem liftIndex_diameter (g : Grid) (hg : g.Legal) (x y : Lattice)
    (h : g.liftIndex x = g.liftIndex y) : stepNorm (x-y) ≤ 2 * (g.L + 1) := by
  have h0 := liftAxis_diameter g hg (x 0) (y 0) (congrFun h 0)
  have h1 := liftAxis_diameter g hg (x 1) (y 1) (congrFun h 1)
  simp only [stepNorm, Pi.sub_apply]
  omega

/-- The block-average contribution to the plane precision. -/
noncomputable def blockGram (g : Grid) (φ : ℝ → ℝ) (x y : Lattice) : ℝ :=
  if g.liftIndex x = g.liftIndex y then
    g.liftQ φ (g.liftIndex x) x * g.liftQ φ (g.liftIndex y) y
  else 0

theorem liftA_eq (g : Grid) (φ : ℝ → ℝ) (K : Lattice → Lattice → ℝ) :
    g.liftA φ K = K + blockGram g φ := by
  funext x y
  rfl

private theorem blockGram_row (g : Grid) (φ : ℝ → ℝ) (x y : Lattice) :
    blockGram g φ x y =
      g.liftQ φ (g.liftIndex x) x * g.liftQ φ (g.liftIndex x) y := by
  by_cases he : g.liftIndex x = g.liftIndex y
  · rw [blockGram, ite_eq_left he, ← he]
  · have hz : g.liftQ φ (g.liftIndex x) y = 0 := by
      rw [Grid.liftQ, ite_eq_right (Ne.symm he)]
    rw [blockGram, ite_eq_right he, hz, mul_zero]

/-- Row mass and the second moment of the block Gram kernel at rate a/L. -/
theorem blockGram_bounds {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ Y x, g.Q φ Y x ≤ M / (g.L : ℝ)^2) {a : ℝ} (ha : a ≤ 1) :
    (∀ x, Summable (fun y => |blockGram g φ x y|) ∧
      (∑' y, |blockGram g φ x y|) ≤ M) ∧
    momentBound (blockGram g φ) (a / g.L) (16 * Real.exp 4 * M) := by
  obtain ⟨_, hrows, hnonneg⟩ := CompactLiftGrid.proof φ hφ g hg hL
  have hLr : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
  have hmass (x : Lattice) :
      HasSum (fun y => |blockGram g φ x y|) (g.liftQ φ (g.liftIndex x) x) := by
    have hs := ((hrows (g.liftIndex x)).2.mul_left (g.liftQ φ (g.liftIndex x) x))
    simp only [mul_one] at hs
    convert hs using 1
    funext y
    rw [blockGram_row, abs_of_nonneg (mul_nonneg (hnonneg _ _) (hnonneg _ _))]
  have hwt (x : Lattice) : g.liftQ φ (g.liftIndex x) x ≤ M / (g.L : ℝ)^2 := by
    rw [Grid.liftQ, ite_eq_left rfl]
    exact hQ _ _
  constructor
  · intro x
    refine ⟨(hmass x).summable, (hmass x).tsum_eq.le.trans ((hwt x).trans ?_)⟩
    exact div_le_self hM (by nlinarith)
  · intro x
    have hb (y : Lattice) : |blockGram g φ x y| * (stepNorm (x-y) : ℝ)^2 *
        Real.exp (a / g.L * stepNorm (x-y)) ≤
          (16 * (g.L : ℝ)^2 * Real.exp 4) * |blockGram g φ x y| := by
      by_cases he : g.liftIndex x = g.liftIndex y
      · have hd : (stepNorm (x-y) : ℝ) ≤ 4 * g.L := by
          have := liftIndex_diameter g hg x y he
          exact_mod_cast (show stepNorm (x-y) ≤ 4 * g.L by omega)
        have hp : Real.exp (a / g.L * stepNorm (x-y)) ≤ Real.exp 4 := by
          apply Real.exp_le_exp.mpr
          calc
            _ ≤ 1 / (g.L : ℝ) * stepNorm (x-y) := by gcongr
            _ ≤ 1 / (g.L : ℝ) * (4 * g.L) := by gcongr
            _ = _ := by field_simp
        calc
          _ ≤ |blockGram g φ x y| * (4 * (g.L : ℝ))^2 * Real.exp 4 := by gcongr
          _ = _ := by ring
      · simp [blockGram, he]
    have hs := (hmass x).summable.mul_left (16 * (g.L : ℝ)^2 * Real.exp 4)
    have hsm := hs.of_nonneg_of_le (fun y => by positivity) hb
    refine ⟨hsm, (hsm.tsum_le_tsum hb hs).trans ?_⟩
    rw [tsum_mul_left, (hmass x).tsum_eq]
    calc
      _ ≤ (16 * (g.L : ℝ)^2 * Real.exp 4) * (M / (g.L : ℝ)^2) := by gcongr; exact hwt x
      _ = _ := by field_simp

theorem blockGram_symm (g : Grid) (φ : ℝ → ℝ) (x y : Lattice) :
    blockGram g φ x y = blockGram g φ y x := by
  by_cases he : g.liftIndex x = g.liftIndex y
  · rw [blockGram, ite_eq_left he, blockGram, ite_eq_left he.symm, mul_comm]
  · rw [blockGram, ite_eq_right he, blockGram, ite_eq_right (Ne.symm he)]

theorem blockGram_periodic {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) : PlanePeriodic g (blockGram g φ) := by
  have hp := (CompactLiftGrid.proof φ hφ g hg hL).1
  have hq (x z : Lattice) :
      g.liftQ φ (g.liftIndex (x + g.fine • z)) (x + g.fine • z) =
        g.liftQ φ (g.liftIndex x) x := by
    rw [Grid.liftQ, ite_eq_left rfl, Grid.liftQ, ite_eq_left rfl, hp]
    have hcast (R : ℕ) (u v : Lattice) (j : Fin 2) :
        ((u + R • v) j : ZMod R) = (u j : ZMod R) := by
      change ((u j + (R : ℤ) * v j : ℤ) : ZMod R) = _
      simp
    rw [hcast, hcast, hcast, hcast]
  intro x y z
  unfold blockGram
  rw [hq, hq]
  simp only [hp, add_left_inj]

private theorem planeQuadratic_finset (K : Lattice → Lattice → ℝ)
    (f : Lattice → ℝ) (s : Finset Lattice) (hs : ∀ x ∉ s, f x = 0) :
    planeQuadratic K f = ∑ x ∈ s, ∑ y ∈ s, f x * K x y * f y := by
  unfold planeQuadratic
  rw [tsum_eq_sum (s := s) (fun x hx => by rw [hs x hx, zero_mul])]
  apply Finset.sum_congr rfl
  intro x _
  rw [tsum_eq_sum (s := s) (fun y hy => by rw [hs y hy, mul_zero]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Plane quadratic form addition on finitely supported functions. -/
theorem planeQuadratic_add (K J : Lattice → Lattice → ℝ)
    (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
    planeQuadratic (K + J) f = planeQuadratic K f + planeQuadratic J f := by
  classical
  let s := hf.toFinset
  have hs (x : Lattice) (hx : x ∉ s) : f x = 0 := by
    simpa [s, Function.mem_support] using hx
  rw [planeQuadratic_finset _ _ s hs, planeQuadratic_finset _ _ s hs,
    planeQuadratic_finset _ _ s hs]
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem planeQuadratic_blockGram (g : Grid) (φ : ℝ → ℝ)
    (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
    planeQuadratic (blockGram g φ) f = ∑' Y, (∑' x, g.liftQ φ Y x * f x)^2 := by
  classical
  let s := hf.toFinset
  let t := s.image g.liftIndex
  have hs (x : Lattice) (hx : x ∉ s) : f x = 0 := by
    simpa [s, Function.mem_support] using hx
  have hmean (Y : Lattice) : (∑' x, g.liftQ φ Y x * f x) =
      ∑ x ∈ s, g.liftQ φ Y x * f x :=
    tsum_eq_sum (fun x hx => by rw [hs x hx, mul_zero])
  have hzero (Y : Lattice) (hY : Y ∉ t) : (∑' x, g.liftQ φ Y x * f x)^2 = 0 := by
    rw [hmean, Finset.sum_eq_zero]
    · simp
    · intro x hx
      have he : g.liftIndex x ≠ Y := fun he => hY (Finset.mem_image.mpr ⟨x,hx,he⟩)
      rw [Grid.liftQ, ite_eq_right he, zero_mul]
  have hgram (x : Lattice) (hx : x ∈ s) (y : Lattice) :
      blockGram g φ x y = ∑ Y ∈ t, g.liftQ φ Y x * g.liftQ φ Y y := by
    rw [Finset.sum_eq_single (g.liftIndex x)]
    · exact blockGram_row g φ x y
    · intro Y _ hY
      rw [Grid.liftQ, ite_eq_right (Ne.symm hY), zero_mul]
    · intro hn
      exact False.elim (hn (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  rw [planeQuadratic_finset _ _ s hs, tsum_eq_sum hzero]
  simp_rw [hmean]
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, ∑ Y ∈ t, f x * (g.liftQ φ Y x * g.liftQ φ Y y) * f y := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y _
      rw [hgram x hx y, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x ∈ s, ∑ Y ∈ t, ∑ y ∈ s, f x * (g.liftQ φ Y x * g.liftQ φ Y y) * f y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ Y ∈ t, ∑ x ∈ s, ∑ y ∈ s, f x * (g.liftQ φ Y x * g.liftQ φ Y y) * f y :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Y _
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring

end SigmaModel.Pred.Forms
