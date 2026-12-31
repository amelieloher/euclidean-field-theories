module

public import SigmaModel.Proofs.Stiff.Inverse.GaugeComponents
public import SigmaModel.Proofs.Stiff.Inverse.ScalarMoments
public import SigmaModel.Proofs.Stiff.Inverse.CanonicalBounds

/-!
# ConditionalInverse: moments of the skew response along the stationary pair
P2:L2574–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}
local notation "Z" => EuclidCoords g.X d

/-- A component of a sitewise linear field inherits the site moment. -/
theorem gauge_component_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0} (A : g.X → Amb d →L[ℝ] Amb d) {f : Ω → Amb d} {R : ℝ}
    (hf : MemLp f (p : ℝ≥0∞) μ) (hR : euclidLp μ p f ≤ R) (x : g.X) (i : Fin d) :
    ScalarMoment μ p (fun z => A x (f z) i) (‖A x‖*R) := by
  have hnorm : ScalarMoment μ p (fun z => ‖f z‖) R :=
    ⟨hf.norm, by rw [show euclidLp μ p (fun z => ‖f z‖) = euclidLp μ p f from
      lpNorm_norm hf.aestronglyMeasurable _]; exact hR⟩
  have hm : AEStronglyMeasurable (fun z => A x (f z) i) μ :=
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (A x).continuous)
      |>.comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine ScalarMoment.majorize hm (hnorm.scale (norm_nonneg (A x))) fun z => ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖A x‖*‖f z‖), ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans ((A x).le_opNorm _)

/-- Inputs for the product rule applied to the gauge term in the two laws. -/
structure GaugeComparison (μ : Measure (Z × Z)) (p : ℝ≥0) (W M : Z → ℝ)
    (Z₀ R G B H : ℝ) (K : g.X → g.X → ℝ) : Prop where
  regular : ContDiff ℝ (⊤ : ℕ∞) W
  modified : ContDiff ℝ (⊤ : ℕ∞) M
  coordinate : ∀ y, MemLp (fun z => euclidSite z.2 y) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
    euclidLp μ (2*p) (fun z => euclidSite z.2 y) ≤ Z₀
  coordinateDiff : ∀ y, MemLp (fun z => euclidSite (z.2-z.1) y) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
    euclidLp μ (2*p) (fun z => euclidSite (z.2-z.1) y) ≤ R
  gradDiff : ∀ x i, ScalarMoment μ p
    (fun z => euclidGrad M z.2 (x,i) - euclidGrad W z.1 (x,i)) G
  hessian : ∀ x y i j, ScalarMoment μ (2*p) (fun z => euclidHess W z.1 (y,j) (x,i)) (B*K x y)
  hessianDiff : ∀ x y i j, ScalarMoment μ (2*p)
    (fun z => euclidHess M z.2 (y,j) (x,i) - euclidHess W z.1 (y,j) (x,i)) (H*K x y)

private theorem hess_times_gauge {μ : Measure (Z × Z)} {p : ℝ≥0}
    {W M : Z → ℝ} {Z₀ R G B H : ℝ} {K : g.X → g.X → ℝ}
    (h : GaugeComparison μ p W M Z₀ R G B H K) (hp : 1 ≤ p)
    (A : g.X → Amb d →L[ℝ] Amb d) (x y : g.X) (i j : Fin d) :
    ScalarMoment μ p (fun z => A y (euclidSite z.2 y) j * euclidHess M z.2 (y,j) (x,i) -
      A y (euclidSite z.1 y) j * euclidHess W z.1 (y,j) (x,i))
      ((Z₀*H+B*R) * K x y * ‖A y‖) := by
  let f : Z × Z → ℝ := fun z => A y (euclidSite z.2 y) j
  let f' : Z × Z → ℝ := fun z => A y (euclidSite (z.2-z.1) y) j
  let L : Z × Z → ℝ := fun z => euclidHess W z.1 (y,j) (x,i)
  let J : Z × Z → ℝ := fun z => euclidHess M z.2 (y,j) (x,i) - L z
  have h1 : ScalarMoment μ (2*p) f (‖A y‖*Z₀) :=
    gauge_component_moment A (h.coordinate y).1 (h.coordinate y).2 y j
  have h2 : ScalarMoment μ (2*p) f' (‖A y‖*R) :=
    gauge_component_moment A (h.coordinateDiff y).1 (h.coordinateDiff y).2 y j
  have h3 : ScalarMoment μ p (fun z => f z * J z) ((‖A y‖*Z₀)*(H*K x y)) :=
    h1.mul (zero_lt_one.trans_le hp) (h.hessianDiff x y i j)
  have h4 : ScalarMoment μ p (fun z => f' z * L z) ((‖A y‖*R)*(B*K x y)) :=
    h2.mul (zero_lt_one.trans_le hp) (h.hessian x y i j)
  have he : (fun z : Z × Z => A y (euclidSite z.2 y) j * euclidHess M z.2 (y,j) (x,i) -
      A y (euclidSite z.1 y) j * euclidHess W z.1 (y,j) (x,i)) =
      (fun z => f z * J z + f' z * L z) := by
    funext z
    have hsite : euclidSite (z.2-z.1) y = euclidSite z.2 y - euclidSite z.1 y := by rfl
    simp only [f, f', J, L, hsite, map_sub, PiLp.sub_apply]
    ring
  rw [he]
  convert h3.add hp h4 using 1
  ring

/-- The gauge response difference on the pair. The weighted row sum is displayed explicitly. -/
theorem gauge_difference_moment {μ : Measure (Z × Z)} {p : ℝ≥0}
    {W M : Z → ℝ} {Z₀ R G B H : ℝ} {K : g.X → g.X → ℝ}
    (h : GaugeComparison μ p W M Z₀ R G B H K) (hp : 1 ≤ p)
    (A : g.X → Amb d →L[ℝ] Amb d) (x : g.X) :
    let f := fun z => euclidSite (euclidGrad (gaugeVariation M A) z.2 -
      euclidGrad (gaugeVariation W A) z.1) x
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ (d : ℝ)^2 *
      ((Z₀*H+B*R) * (∑ y, K x y * ‖A y‖) + ‖A x‖ * G) := by
  let f : Z × Z → Amb d := fun z => euclidSite (euclidGrad (gaugeVariation M A) z.2 -
      euclidGrad (gaugeVariation W A) z.1) x
  have hf (i : Fin d) : ScalarMoment μ p (fun z => f z i) ((d : ℝ) *
      ((Z₀*H+B*R) * (∑ y, K x y * ‖A y‖) + ‖A x‖ * G)) := by
    let a := fun y (j : Fin d) (z : Z × Z) => A y (euclidSite z.2 y) j *
      euclidHess M z.2 (y,j) (x,i) - A y (euclidSite z.1 y) j * euclidHess W z.1 (y,j) (x,i)
    let b := fun (j : Fin d) (z : Z × Z) => A x (WithLp.toLp 2 (Pi.single i 1)) j *
      (euclidGrad M z.2 (x,j) - euclidGrad W z.1 (x,j))
    have ha := fun y j => hess_times_gauge h hp A x y i j
    have hg (j : Fin d) : ScalarMoment μ p (b j) (‖A x‖ * G) := by
      have hh := (h.gradDiff x j)
      have he : |A x (WithLp.toLp 2 (Pi.single i 1)) j| ≤ ‖A x‖ :=
        ((PiLp.norm_apply_le _ _).trans ((A x).le_opNorm _)).trans_eq
          (by rw [norm_direction, mul_one])
      refine ScalarMoment.majorize (hh.1.aestronglyMeasurable.const_mul _)
        (hh.scale (norm_nonneg (A x))) ?_
      intro z
      dsimp only [b]
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (A x))]
      exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
    have he : (fun z => f z i) = fun z => (∑ y, ∑ j, a y j z) + ∑ j, b j z := by
      funext z
      change euclidGrad (gaugeVariation M A) z.2 (x,i) -
        euclidGrad (gaugeVariation W A) z.1 (x,i) = _
      rw [gauge_source_component _ _ _ _
            ((h.modified.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
          gauge_source_component _ _ _ _
            ((h.regular.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
      simp only [a, b, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [he]
    refine ((ScalarMoment.sum hp (fun y => ScalarMoment.sum hp (ha y))).add hp
      (ScalarMoment.sum hp hg)).of_le ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add, Finset.mul_sum]
    exact le_of_eq (by ring_nf)
  obtain ⟨hm, hl⟩ := block_lp_of_components hp f _ hf
  refine ⟨hm, hl.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The same product rule on one law controls the regular gauge response. -/
theorem gauge_single_moment {μ : Measure Z} {p : ℝ≥0}
    {W : Z → ℝ} {Z₀ G B : ℝ} {K : g.X → g.X → ℝ}
    (hp : 1 ≤ p) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hz : ∀ y, MemLp (fun z => euclidSite z y) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (2*p) (fun z => euclidSite z y) ≤ Z₀)
    (hg : ∀ x i, ScalarMoment μ p (fun z => euclidGrad W z (x,i)) G)
    (hh : ∀ x y i j, ScalarMoment μ (2*p) (fun z => euclidHess W z (y,j) (x,i)) (B*K x y))
    (A : g.X → Amb d →L[ℝ] Amb d) (x : g.X) :
    let f := fun z => euclidSite (euclidGrad (gaugeVariation W A) z) x
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ (d : ℝ)^2 *
      (Z₀*B * (∑ y, K x y * ‖A y‖) + ‖A x‖ * G) := by
  let f := fun z => euclidSite (euclidGrad (gaugeVariation W A) z) x
  have hf (i : Fin d) : ScalarMoment μ p (fun z => f z i) ((d : ℝ) *
      (Z₀*B * (∑ y, K x y * ‖A y‖) + ‖A x‖ * G)) := by
    let a := fun y (j : Fin d) z => A y (euclidSite z y) j * euclidHess W z (y,j) (x,i)
    let b := fun (j : Fin d) z => A x (WithLp.toLp 2 (Pi.single i 1)) j * euclidGrad W z (x,j)
    have ha (y : g.X) (j : Fin d) : ScalarMoment μ p (a y j) ((‖A y‖*Z₀)*(B*K x y)) :=
      (gauge_component_moment A (hz y).1 (hz y).2 y j).mul (zero_lt_one.trans_le hp) (hh x y i j)
    have hb (j : Fin d) : ScalarMoment μ p (b j) (‖A x‖*G) := by
      have he : |A x (WithLp.toLp 2 (Pi.single i 1)) j| ≤ ‖A x‖ :=
        ((PiLp.norm_apply_le _ _).trans ((A x).le_opNorm _)).trans_eq
          (by rw [norm_direction, mul_one])
      refine ScalarMoment.majorize ((hg x j).1.aestronglyMeasurable.const_mul _)
        ((hg x j).scale (norm_nonneg (A x))) ?_
      intro z
      dsimp only [b]
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (A x))]
      exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
    have he : (fun z => f z i) = fun z => (∑ y, ∑ j, a y j z) + ∑ j, b j z := by
      funext z
      exact gauge_source_component z A x i ((hW.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    rw [he]
    refine ((ScalarMoment.sum hp (fun y => ScalarMoment.sum hp (ha y))).add hp
      (ScalarMoment.sum hp hb)).of_le ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add, Finset.mul_sum]
    apply le_of_eq
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨hm, hl⟩ := block_lp_of_components hp f _ hf
  refine ⟨hm, hl.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

end SigmaModel.ConditionalInverse
