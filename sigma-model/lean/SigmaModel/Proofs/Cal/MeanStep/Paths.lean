module

public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Site differences and edge averages in sitewise Lp
General tools for CalMeanStep and CalRatioBound, P2:L5000–5009 and L4840–4846.
A bound for every bond in Lp controls differences of sites by the torus distance, and the
edge averages of a random field by a constant which does not depend on the side.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalMeanStep

open Bg Compact Grad

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] {μ : Measure Ω} {p : ℝ≥0}

/-- A finite sum of Lp functions, in `euclidLp`. -/
theorem lp_sum {I : Type*} (s : Finset I) (hp : 1 ≤ p) (f : I → Ω → F)
    (hm : ∀ i ∈ s, MemLp (f i) (p : ℝ≥0∞) μ) :
    MemLp (fun z => ∑ i ∈ s, f i z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, euclidLp μ p (f i) := by
  refine ⟨memLp_finsetSum s hm, ?_⟩
  have h : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z
    rw [Finset.sum_apply]
  rw [h]
  simp only [euclidLp, toReal_eLpNorm]
  exact lpNorm_sum_le hm (by exact_mod_cast hp)

/-- Domination by a real Lp function. -/
theorem lp_mono {E : Type*} [NormedAddCommGroup E] {f : Ω → E} {g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g (p : ℝ≥0∞) μ)
    (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ g z) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ euclidLp μ p g := by
  have h' : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖g z‖ :=
    h.mono fun z hz => hz.trans (le_abs_self _)
  exact ⟨hg.mono hf h', ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf h')⟩

theorem lp_const_mul (c : ℝ) (hc : 0 ≤ c) (f : Ω → ℝ) :
    euclidLp μ p (fun z => c * f z) = c * euclidLp μ p f := by
  have h : (fun z => c * f z) = c • f := rfl
  rw [h]
  simp only [euclidLp, toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg hc]

theorem lp_add (hp : 1 ≤ p) {f g : Ω → F} (hf : MemLp f (p : ℝ≥0∞) μ) :
    euclidLp μ p (fun z => f z + g z) ≤ euclidLp μ p f + euclidLp μ p g := by
  simp only [euclidLp, toReal_eLpNorm]
  exact lpNorm_add_le hf (by exact_mod_cast hp)

theorem lp_norm {f : Ω → F} (hf : AEStronglyMeasurable f μ) :
    euclidLp μ p (fun z => ‖f z‖) = euclidLp μ p f := by
  simp only [euclidLp, toReal_eLpNorm, lpNorm_norm hf]

theorem lp_const [IsProbabilityMeasure μ] (hp : p ≠ 0) (c : ℝ) :
    euclidLp μ p (fun _ => c) = |c| := by
  rw [euclidLp, eLpNorm_const c (by simpa using hp) (IsProbabilityMeasure.ne_zero μ)]
  simp [Real.enorm_eq_ofReal_abs]

/-- The square of a function in Lp is the square of its norm at twice the order. -/
theorem lp_sq {f : Ω → ℝ} (hf : MemLp f ((2 * p : ℝ≥0) : ℝ≥0∞) μ) (hp : p ≠ 0) :
    MemLp (fun z => f z ^ 2) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f z ^ 2) = euclidLp μ (2 * p) f ^ 2 := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by simpa using hp
  have h2 : ((2 * p : ℝ≥0) : ℝ≥0∞) = 2 * (p : ℝ≥0∞) := by push_cast; rfl
  rw [h2] at hf
  have he : (fun z => f z ^ 2) = fun z => ‖f z‖ ^ (2 : ℝ) := by
    funext z
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  have hmul : (p : ℝ≥0∞) * ENNReal.ofReal 2 = 2 * (p : ℝ≥0∞) := by
    rw [mul_comm]
    congr 1
    norm_num
  have hn : eLpNorm (fun z => f z ^ 2) (p : ℝ≥0∞) μ =
      eLpNorm f (2 * (p : ℝ≥0∞)) μ ^ (2 : ℝ) := by
    rw [he, eLpNorm_norm_rpow f hf.aestronglyMeasurable two_pos, hmul]
  refine ⟨?_, ?_⟩
  · rw [memLp_iff, hn]
    exact ENNReal.rpow_lt_top_of_nonneg two_pos.le hf.eLpNorm_ne_top
  · rw [euclidLp, euclidLp, hn, h2, ← ENNReal.toReal_rpow]
    norm_num

/-- The Lp cost of a site difference is at most the bond bound times the torus distance. -/
theorem lp_sub_le {R : ℕ} (hp : 1 ≤ p) (f : Ω → Site R R → F) {B : ℝ}
    (hm : ∀ (x : Site R R) (j : Fin 2),
      MemLp (fun z => f z x - f z (x + step R R j)) (p : ℝ≥0∞) μ)
    (hb : ∀ (x : Site R R) (j : Fin 2),
      euclidLp μ p (fun z => f z x - f z (x + step R R j)) ≤ B)
    (x y : Site R R) :
    MemLp (fun z => f z y - f z x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f z y - f z x) ≤ (siteDist x y : ℝ) * B := by
  let I := Fin (coordinatePath (centeredSite (y - x))).length
  have hterm (j : I) : MemLp (fun z => pathIncrement (f z) x y j) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => pathIncrement (f z) x y j) ≤ B := by
    let e := pathBond x y j
    let G (z : Ω) := f z e.1 - f z (e.1 + step R R e.2)
    have hG : MemLp G (p : ℝ≥0∞) μ := hm e.1 e.2
    have hB : euclidLp μ p G ≤ B := hb e.1 e.2
    by_cases hj : ((coordinatePath (centeredSite (y - x))).get j).2 = true
    · have he : (fun z => pathIncrement (f z) x y j) = -G := by
        funext z
        unfold pathIncrement
        rw [ite_eq_left hj]
        change _ = -(f z e.1 - f z (e.1 + step R R e.2))
        rw [neg_sub]
      rw [he]
      exact ⟨hG.neg, by simpa only [euclidLp, toReal_eLpNorm, lpNorm_neg] using hB⟩
    · have he : (fun z => pathIncrement (f z) x y j) = G := by
        funext z
        unfold pathIncrement
        rw [ite_eq_right hj]
        exact neg_sub _ _
      rw [he]
      exact ⟨hG, hB⟩
  have hsum : (fun z => f z y - f z x) = fun z => ∑ j, pathIncrement (f z) x y j := by
    funext z
    exact (PathGeometry.sum_pathIncrement (f z) x y).symm
  rw [hsum]
  have h := lp_sum (μ := μ) Finset.univ hp (fun j z => pathIncrement (f z) x y j)
    fun j _ => (hterm j).1
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∑ _j : I, B := Finset.sum_le_sum fun j _ => (hterm j).2
    _ = _ := by simp [I, PathGeometry.path_length, nsmul_eq_mul]

/-- The edge averages of a random field with bond bound `B` in Lp are at most `C * B`,
uniformly in the side. -/
theorem exists_lp_edgeAverage {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
      (μ : Measure Ω) (p : ℝ≥0), 1 ≤ p → ∀ (R : ℕ) [NeZero R] (f : Ω → Site R R → F) (B : ℝ),
      0 ≤ B →
      (∀ x y, MemLp (fun z => f z y - f z x) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => f z y - f z x) ≤ (siteDist x y : ℝ) * B) →
      ∀ x, MemLp (fun z => edgeAverage α (f z) x) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => edgeAverage α (f z) x) ≤ C * B := by
  obtain ⟨S1, hS1, h1⟩ := CompactLocalCentres.exp_siteDist_sum (a := 1) one_pos
  obtain ⟨Sα, hSα, h2⟩ := CompactLocalCentres.exp_siteDist_sum hα
  have hS10 : 0 < S1 := zero_lt_one.trans_le hS1
  have hSα0 : 0 < Sα := zero_lt_one.trans_le hSα
  refine ⟨Sα * (Real.exp 1 * S1), by positivity, ?_⟩
  intro Ω _ F _ μ p hp R _ f B hB hf x
  -- one edge variation
  have hed (y : Site R R) :
      -- the edge variation at one site
      MemLp (fun z => edgeVariation (f z) y) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => edgeVariation (f z) y) ≤ Real.exp 1 * S1 * B := by
    let g (y' : Site R R) (z : Ω) : ℝ :=
      if siteDist y y' = 1 then ‖f z y' - f z y‖ else 0
    have hg (y' : Site R R) : MemLp (g y') (p : ℝ≥0∞) μ ∧
        euclidLp μ p (g y') ≤ Real.exp 1 * Real.exp (-1 * siteDist y y') * B := by
      by_cases h : siteDist y y' = 1
      · have he : g y' = fun z => ‖f z y' - f z y‖ := by
          funext z
          exact ite_eq_left h
        rw [he]
        refine ⟨(hf y y').1.norm, ?_⟩
        rw [lp_norm (hf y y').1.aestronglyMeasurable]
        refine (hf y y').2.trans (le_of_eq ?_)
        rw [h, ← Real.exp_add]
        norm_num
      · have he : g y' = fun _ => (0 : ℝ) := by
          funext z
          exact ite_eq_right h
        rw [he]
        refine ⟨MemLp.zero', ?_⟩
        have h0 : euclidLp μ p (fun _ => (0 : ℝ)) = 0 := by
          simp [euclidLp]
        rw [h0]
        positivity
    have hsum := lp_sum (μ := μ) Finset.univ hp g fun y' _ => (hg y').1
    have hmeas : AEStronglyMeasurable (fun z => edgeVariation (f z) y) μ := by
      unfold edgeVariation
      refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun y' _ => ?_
      by_cases h : siteDist y y' = 1
      · simp only [ite_eq_left h]
        exact (hf y y').1.aestronglyMeasurable.norm.pow 2
      · simp only [ite_eq_right h]
        exact aestronglyMeasurable_const
    have hle : ∀ᵐ z ∂μ, ‖edgeVariation (f z) y‖ ≤ ∑ y', g y' z := by
      refine ae_of_all _ fun z => ?_
      have hg0 (y' : Site R R) : 0 ≤ g y' z := by
        dsimp only [g]
        split
        · exact norm_nonneg _
        · exact le_rfl
      rw [Real.norm_of_nonneg (show 0 ≤ edgeVariation (f z) y from Real.sqrt_nonneg _)]
      unfold edgeVariation
      rw [Real.sqrt_le_left (Finset.sum_nonneg fun y' _ => hg0 y')]
      have he : (∑ y' : Site R R, if siteDist y y' = 1 then ‖f z y' - f z y‖ ^ 2 else 0) =
          ∑ y', g y' z ^ 2 := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        dsimp only [g]
        split
        · rfl
        · simp
      rw [he]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun y' _ => hg0 y'
    have h := lp_mono hmeas hsum.1 hle
    refine ⟨h.1, h.2.trans (hsum.2.trans ?_)⟩
    calc
      _ ≤ ∑ y', Real.exp 1 * Real.exp (-1 * siteDist y y') * B :=
          Finset.sum_le_sum fun y' _ => (hg y').2
      _ = Real.exp 1 * (∑ y', Real.exp (-1 * siteDist y y')) * B := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
          gcongr
          exact h1 R y
  -- the average
  have hterm (y : Site R R) :
      MemLp (fun z => Real.exp (-α * siteDist x y) * edgeVariation (f z) y) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => Real.exp (-α * siteDist x y) * edgeVariation (f z) y) ≤
          Real.exp (-α * siteDist x y) * (Real.exp 1 * S1 * B) := by
    refine ⟨(hed y).1.const_mul _, ?_⟩
    rw [lp_const_mul _ (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hed y).2 (Real.exp_nonneg _)
  have h := lp_sum (μ := μ) Finset.univ hp
    (fun y z => Real.exp (-α * siteDist x y) * edgeVariation (f z) y) fun y _ => (hterm y).1
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∑ y, Real.exp (-α * siteDist x y) * (Real.exp 1 * S1 * B) :=
        Finset.sum_le_sum fun y _ => (hterm y).2
    _ = (∑ y, Real.exp (-α * siteDist x y)) * (Real.exp 1 * S1 * B) := by
        rw [Finset.sum_mul]
    _ ≤ Sα * (Real.exp 1 * S1 * B) := by
        gcongr
        exact h2 R x
    _ = _ := by ring

end SigmaModel.CalMeanStep
