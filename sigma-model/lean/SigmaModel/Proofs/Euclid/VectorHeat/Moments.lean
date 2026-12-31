module

public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Flow.Contraction
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform moments along the one-sided flow
For EuclidResponseRepresentation, P2:L2581–2586, L2635.
Stationarity and synchronous contraction give uniform polynomial moment bounds.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

variable {I : Type*} [Fintype I]

/-- A smooth polynomial dominating the ordinary coordinate norm. -/
def growth (z : I → ℝ) : ℝ := 1 + ∑ i, z i ^ 2

theorem growth_one_le (z : I → ℝ) : 1 ≤ growth z := by
  unfold growth
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem growth_jets (k : ℕ) : Bg.HasPolynomialJets (fun z : I → ℝ => growth z ^ k) := by
  open Bg.Homotopy in
  have h : Bg.HasPolynomialJets (growth : (I → ℝ) → ℝ) := by
    have hs : Bg.HasPolynomialJets (∑ i : I, (fun z : I → ℝ => z i * z i)) :=
      jets_sum univ (fun i _ => jets_mul (jets_proj i) (jets_proj i))
    convert jets_add (jets_const 1) hs using 1
    ext z
    simp [growth, Pi.add_apply, Finset.sum_apply, pow_two]
  induction k with
  | zero => simpa using Bg.Homotopy.jets_const (ι := I) 1
  | succ k ih =>
    rw [show (fun z : I → ℝ => growth z ^ (k + 1)) =
      (fun z => growth z ^ k) * growth by funext z; exact pow_succ _ _]
    exact Bg.Homotopy.jets_mul ih h

theorem norm_le_growth (z : I → ℝ) : 1 + ‖z‖ ≤ 2 * growth z := by
  have hn : ‖z‖ ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℝ I)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      PiLp.norm_apply_le (WithLp.toLp 2 z : EuclideanSpace ℝ I) i
  have hsq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ I)‖ ^ 2 = growth z - 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [growth, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 z : EuclideanSpace ℝ I)‖ - 1), hn]

theorem growth_compare {x y z w : I → ℝ}
    (h : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ I)‖ ≤
      ‖(WithLp.toLp 2 (z - w) : EuclideanSpace ℝ I)‖) :
    growth x ≤ 3 * (growth y + growth z + growth w) := by
  let L := fun u : I → ℝ => (WithLp.toLp 2 u : EuclideanSpace ℝ I)
  have h₁ : ‖L x‖ ≤ ‖L y‖ + ‖L z‖ + ‖L w‖ := by
    have hxy : L x = L y + L (x - y) := by
      dsimp [L]
      abel
    have hzw : ‖L (z - w)‖ ≤ ‖L z‖ + ‖L w‖ := by
      dsimp [L]
      exact norm_sub_le _ _
    calc
      _ ≤ ‖L y‖ + ‖L (x - y)‖ := hxy ▸ norm_add_le _ _
      _ ≤ ‖L y‖ + (‖L z‖ + ‖L w‖) := add_le_add_right (h.trans hzw) _
      _ = _ := by ring
  have hs (u : I → ℝ) : ‖L u‖ ^ 2 = growth u - 1 := by
    dsimp [L]
    rw [EuclideanSpace.norm_sq_eq]
    simp [growth, Real.norm_eq_abs, sq_abs]
  have h₂ := pow_le_pow_left₀ (norm_nonneg (L x)) h₁ 2
  nlinarith [hs x, hs y, hs z, hs w, sq_nonneg (‖L y‖ - ‖L z‖),
    sq_nonneg (‖L y‖ - ‖L w‖), sq_nonneg (‖L z‖ - ‖L w‖)]

theorem growth_compare_pow {x y z w : I → ℝ} (k : ℕ)
    (h : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ I)‖ ≤
      ‖(WithLp.toLp 2 (z - w) : EuclideanSpace ℝ I)‖) :
    growth x ^ k ≤ 9 ^ k * (growth y ^ k + growth z ^ k + growth w ^ k) := by
  let m := max (growth y) (max (growth z) (growth w))
  have hm₁ : growth y ≤ m := le_max_left _ _
  have hm₂ : growth z ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm₃ : growth w ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm : 0 ≤ m := (zero_le_one.trans (growth_one_le y)).trans hm₁
  have hxm : growth x ≤ 9 * m := by
    linarith only [growth_compare h, hm₁, hm₂, hm₃]
  have hpow : m ^ k ≤ growth y ^ k + growth z ^ k + growth w ^ k := by
    have hy : 0 ≤ growth y ^ k := pow_nonneg (zero_le_one.trans (growth_one_le y)) _
    have hz : 0 ≤ growth z ^ k := pow_nonneg (zero_le_one.trans (growth_one_le z)) _
    have hw : 0 ≤ growth w ^ k := pow_nonneg (zero_le_one.trans (growth_one_le w)) _
    dsimp [m]
    simp only [max_def]
    split <;> (try split) <;> linarith
  calc
    _ ≤ (9 * m) ^ k := pow_le_pow_left₀ (zero_le_one.trans (growth_one_le x)) hxm _
    _ = 9 ^ k * m ^ k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- A Gibbs-stationary contractive flow has polynomial moments uniformly in time,
with explicit polynomial dependence on the initial condition. -/
theorem uniform_flow_moments
    (hi : EuclidFlowInvariant.Stmt)
    {γ b : ℝ} {W : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (k : ℕ) :
    letI := N.space
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z t, 0 ≤ t →
      Integrable (fun ξ => growth (X ξ z t) ^ k) N.law ∧
      (∫ ξ, growth (X ξ z t) ^ k ∂N.law) ≤ C * growth z ^ k := by
  let _ := N.space
  let μ := euclidLaw b W
  have hn' := EuclidNormalize.proof d γ b W hb hW
  let _ : IsProbabilityMeasure μ := hn'.2.2.1
  let _ : IsProbabilityMeasure N.law := hN.1
  have hq : Integrable (fun y : EuclidCoords ι d => growth y ^ k) μ :=
    (hn'.2.2.2 _ (growth_jets k) 1).integrable (by norm_num)
  let M := ∫ y : EuclidCoords ι d, growth y ^ k ∂μ
  have hM : 0 ≤ M := integral_nonneg fun y =>
    pow_nonneg (zero_le_one.trans (growth_one_le y)) _
  refine ⟨9 ^ k * (2 * M + 1), by positivity, fun z t ht => ?_⟩
  let Y : EuclidCoords ι d × N.Ω → EuclidCoords ι d := fun p => X p.2 p.1 t
  have hY : Measurable Y :=
    hX.1.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
  have hstat : (μ.prod N.law).map Y = μ := hi d γ b W N X hb hN hW hX t ht
  have hqi : Integrable (fun p => growth (Y p) ^ k) (μ.prod N.law) := by
    have hq' : Integrable (fun y : EuclidCoords ι d => growth y ^ k)
        ((μ.prod N.law).map Y) := by rw [hstat]; exact hq
    exact (integrable_map_measure hq'.aestronglyMeasurable hY.aemeasurable).1 hq'
  have hYint : (∫ p, growth (Y p) ^ k ∂μ.prod N.law) = M := by
    have hq' : Integrable (fun y : EuclidCoords ι d => growth y ^ k)
        ((μ.prod N.law).map Y) := by rw [hstat]; exact hq
    rw [← integral_map hY.aemeasurable hq'.aestronglyMeasurable, hstat]
  let F : EuclidCoords ι d × N.Ω → ℝ := fun p => growth (X p.2 z t) ^ k
  let D : EuclidCoords ι d × N.Ω → ℝ := fun p =>
    9 ^ k * (growth (Y p) ^ k + growth z ^ k + growth p.1 ^ k)
  have hD : Integrable D (μ.prod N.law) :=
    ((hqi.add (integrable_const _)).add (hq.comp_fst N.law)).const_mul _
  have hFm : Measurable F :=
    (growth_jets (I := EuclidCoord ι d) k).1.continuous.measurable.comp
      (hX.1.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
  have hFD (p : EuclidCoords ι d × N.Ω) : ‖F p‖ ≤ D p := by
    have hcon := EuclidFlowContraction.proof d γ b W N X hb hN hW hX p.2 z p.1 t ht
    have he : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [hW.1])
    have hcon' := hcon.trans (mul_le_of_le_one_left (norm_nonneg _) he)
    rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (growth_one_le _)) _)]
    exact growth_compare_pow k hcon'
  have hF : Integrable F (μ.prod N.law) :=
    hD.mono' hFm.aestronglyMeasurable (ae_of_all _ hFD)
  have hF' : Integrable (fun ξ => growth (X ξ z t) ^ k) N.law := by
    have h := hF.prod_right_ae
    have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
    obtain ⟨y, hy⟩ := h.exists
    exact hy
  refine ⟨hF', ?_⟩
  have hle : (∫ p, F p ∂μ.prod N.law) ≤ ∫ p, D p ∂μ.prod N.law :=
    integral_mono hF hD fun p => (le_abs_self _).trans (hFD p)
  have hleft : (∫ p, F p ∂μ.prod N.law) =
      ∫ ξ, growth (X ξ z t) ^ k ∂N.law := by
    exact (integral_fun_snd (fun ξ => growth (X ξ z t) ^ k)).trans (by simp)
  have hright : (∫ p, D p ∂μ.prod N.law) = 9 ^ k * (2 * M + growth z ^ k) := by
    dsimp [D]
    rw [integral_const_mul]
    have hsum : Integrable (fun p : EuclidCoords ι d × N.Ω =>
        growth (Y p) ^ k + growth z ^ k) (μ.prod N.law) :=
      hqi.add (integrable_const _)
    rw [integral_add hsum (hq.comp_fst N.law),
      integral_add hqi (integrable_const (growth z ^ k)),
      hYint, integral_const, integral_fun_fst (fun y : EuclidCoords ι d => growth y ^ k)]
    simp [Measure.real, M]
    ring
  rw [hleft, hright] at hle
  apply hle.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hz : 1 ≤ growth z ^ k := one_le_pow₀ (growth_one_le z)
  nlinarith

end

end SigmaModel.EuclidVectorHeatTools


