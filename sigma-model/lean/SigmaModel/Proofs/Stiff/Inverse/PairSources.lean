module

public import SigmaModel.Proofs.Stiff.Inverse.FieldSources

/-!
# ConditionalInverse: the local estimates on the common-noise coupling
P2:L2570–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory RegularWallFreeEnergy
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
  {V : Config g.Y (d+1)} {E : Frame d g.X} {m : ℕ} {γ : ℝ}
local notation "Z" => EuclidCoords g.X d
local notation "μ₀" => euclidLaw D.b (D.W V E)
local notation "μ₁" => euclidLaw D.b (D.WM V E m)

/-- The force of the wall alone is read at the modified Gibbs field. -/
theorem wall_gradient_from_chart {p : ℝ≥0} (hp : 1 ≤ p) {B r : ℝ}
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hE : Stiff.IsFrame (D.pred V) E)
    (hW : Differentiable ℝ (D.W V E)) (hM : Differentiable ℝ (D.WM V E m))
    (hj : ChartMoments μ₁ p (fun J C z =>
      euclidJet (D.ambientFamily V E (some m)) J C (fieldCoord V) z -
      euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z) B r)
    (x : g.X) :
    euclidLp μ₁ p (fun z => euclidSite (euclidGrad (D.WM V E m - D.W V E) z) x) ≤ (d : ℝ)*B := by
  let f := fun z => euclidSite (euclidGrad (D.WM V E m - D.W V E) z) x
  have h (i : Fin d) : ScalarMoment μ₁ p (fun z => f z i) B := by
    have he : (fun z => f z i) = fun z =>
        euclidGrad (D.WM V E m) z (x,i) - euclidGrad (D.W V E) z (x,i) := by
      funext z
      change (fderiv ℝ (D.WM V E m - D.W V E) z) (Pi.single (x,i) 1) = _
      rw [fderiv_sub (hM z) (hW z)]
      rfl
    rw [he]
    have he' := funext fun z => congrArg₂ (· - ·)
      (flat_jet_gradient hE (some m) z (x,i)) (flat_jet_gradient hE none z (x,i))
    exact he' ▸ fineOne_moment hr hB hj (x,i)
  have hb := (block_lp_of_components hp f (fun _ => B) h).2
  simpa using hb

/-- Read the Hilbert block in the comparison using the finitely many scalar Hessian entries. -/
theorem hessian_pair_from_chart {ν : Measure (Z × Z)} {p : ℝ≥0} (hp : 1 ≤ p)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hE : Stiff.IsFrame (D.pred V) E)
    (hj : ChartMoments ν p (fun J C z =>
      euclidJet (D.ambientFamily V E (some m)) J C (fieldCoord V) z.2 -
      euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z.1) B r)
    (x y : g.X) :
    euclidLp ν p (fun z => euclidHessianBlock (D.WM V E m) z.2 x y -
      euclidHessianBlock (D.W V E) z.1 x y) ≤
        ((d : ℝ)^2 * B) * Real.exp (-r * siteDist (g.index x) (g.index y)) := by
  let f := fun z : Z × Z => euclidHessianBlock (D.WM V E m) z.2 x y -
    euclidHessianBlock (D.W V E) z.1 x y
  have h (i : Fin d × Fin d) : ScalarMoment ν p (fun z => f z i)
      (B * Real.exp (-r * siteDist (g.index x) (g.index y))) := by
    have hh := fineTwo_moment hr hB hj y x i.2 i.1
    rw [Bg.PathGeometry.dist_comm (g.index y) (g.index x)] at hh
    have he := funext fun z : Z × Z => congrArg₂ (· - ·)
      (flat_jet_hessian hE (some m) z.2 (x,i.1) (y,i.2))
      (flat_jet_hessian hE none z.1 (x,i.1) (y,i.2))
    exact he ▸ hh
  refine (block_lp_of_components hp f _ h).2.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  ring

/-- The estimates used in the product for the skew contribution at one moment order. -/
structure PairSourceMoments (ν : Measure (Z × Z)) (p : ℝ≥0) (r Z₂ R₂ G G₂ B₂ : ℝ)
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) (m : ℕ) : Prop where
  coupling : Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E m)) ν
  coord : ∀ y, MemLp (fun z => euclidSite z y) ((2*p : ℝ≥0) : ℝ≥0∞)
      (euclidLaw D.b (D.WM V E m)) ∧
    euclidLp (euclidLaw D.b (D.WM V E m)) (2*p) (fun z => euclidSite z y) ≤ Z₂
  coordDiff : ∀ y, MemLp (fun z => euclidSite (z.2-z.1) y) ((2*p : ℝ≥0) : ℝ≥0∞) ν ∧
    euclidLp ν (2*p) (fun z => euclidSite (z.2-z.1) y) ≤ R₂
  bound : ChartMoments ν p (fun J C z =>
    euclidJet (D.ambientFamily V E (some m)) J C (fieldCoord V) z.2 -
    euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z.1) G r
  bound₂ : ChartMoments ν (2*p) (fun J C z =>
    euclidJet (D.ambientFamily V E (some m)) J C (fieldCoord V) z.2 -
    euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z.1) G₂ r
  regular₂ : ChartMoments (euclidLaw D.b (D.W V E)) (2*p)
    (fun J C => euclidJet (D.ambientFamily V E none) J C (fieldCoord V)) B₂ r

private theorem PairSourceMoments.gauge {ν : Measure (Z × Z)} {p : ℝ≥0}
    {r Z₂ R₂ G G₂ B₂ : ℝ} (hr : 0 ≤ r) (hG : 0 ≤ G) (hG₂ : 0 ≤ G₂) (hB₂ : 0 ≤ B₂)
    (h : PairSourceMoments ν p r Z₂ R₂ G G₂ B₂ D V E m) (hE : Stiff.IsFrame (D.pred V) E)
    (hW : ContDiff ℝ (⊤ : ℕ∞) (D.W V E)) (hM : ContDiff ℝ (⊤ : ℕ∞) (D.WM V E m)) :
    GaugeComparison ν p (D.W V E) (D.WM V E m) Z₂ R₂ G B₂ G₂
      (fun x y => Real.exp (-r * siteDist (g.index x) (g.index y))) := by
  refine ⟨hW, hM, fun y => ?_, h.coordDiff, fun x i => ?_, fun x y i j => ?_, fun x y i j => ?_⟩
  · obtain ⟨hm, hh⟩ := moment_comp_measurePreserving ⟨measurable_snd, h.coupling.2⟩ (h.coord y).1
    exact ⟨hm, hh.le.trans (h.coord y).2⟩
  · have he := funext fun z : Z × Z => congrArg₂ (· - ·)
      (flat_jet_gradient hE (some m) z.2 (x,i)) (flat_jet_gradient hE none z.1 (x,i))
    exact he ▸ fineOne_moment hr hG h.bound (x,i)
  · have hj := fineTwo_moment hr hB₂ h.regular₂ x y i j
    have he := funext fun z => flat_jet_hessian hE none z (y,j) (x,i)
    rw [he] at hj
    exact ScalarMoment.comp_map measurable_fst h.coupling.1 hj
  · have he := funext fun z : Z × Z => congrArg₂ (· - ·)
      (flat_jet_hessian hE (some m) z.2 (y,j) (x,i))
      (flat_jet_hessian hE none z.1 (y,j) (x,i))
    exact he ▸ fineTwo_moment hr hG₂ h.bound₂ x y i j

/-- The sum of the canonical response comparison and the skew response comparison. -/
theorem paired_source_moment (F : Families D V E m γ) {ν : Measure (Z × Z)}
    {p : ℝ≥0} (hp : 1 ≤ p) (v : Variation g d) (A : g.X → Amb d →L[ℝ] Amb d)
    {r R CE T Z₂ R₂ G G₂ B₂ : ℝ} (hR : 0 ≤ R) (hrR : R ≤ r) (hCE : 0 ≤ CE)
    (hZ₂ : 0 ≤ Z₂) (hR₂ : 0 ≤ R₂) (hG : 0 ≤ G) (hG₂ : 0 ≤ G₂) (hB₂ : 0 ≤ B₂)
    (ha : ∀ y, ‖A y‖ ≤ CE * D.H R v.w y)
    (hrow : ∀ x, ∑ y, Real.exp (-r * siteDist (g.index x) (g.index y)) * D.H R v.w y ≤
      T * D.H R v.w x)
    (hMom : PairSourceMoments ν p r Z₂ R₂ G G₂ B₂ D V E m) (hE : Stiff.IsFrame (D.pred V) E)
    (hW : Bg.HasPolynomialJets (D.W V E)) (hM : Bg.HasPolynomialJets (D.WM V E m))
    (h : ∀ n z, D.variationW V E n v z = coarseVariation (D.family V E n) V v.w z +
      gaugeVariation (framePotential D n E V) A z) (x : g.X) :
    euclidLp ν p (fun z => euclidSite (velocitySource D V E (some m) v z.2 -
      velocitySource D V E none v z.1) x) ≤
      ((d : ℝ)*(d+1)*G + (d : ℝ)^2*((Z₂*G₂+B₂*R₂)*CE*T+CE*G)) * D.H R v.w x := by
  have hr := hR.trans hrR
  obtain ⟨hm, hcan⟩ := canonical_pair_moment F hp v.w hR hrR hG hMom.bound x
  obtain ⟨_, hgb⟩ := gauge_difference_moment
    (hMom.gauge hr hG hG₂ hB₂ hE hW.1 hM.1) hp A x
  have hS := gauge_row D v.w A ha hCE _ (fun _ _ => Real.exp_nonneg _) hrow x
  let f n := euclidGrad (coarseVariation (D.family V E n) V v.w)
  let g' n := euclidGrad (gaugeVariation (framePotential D n E V) A)
  let cf := fun z : Z × Z => euclidSite (f (some m) z.2 - f none z.1) x
  let cg := fun z : Z × Z => euclidSite (g' (some m) z.2 - g' none z.1) x
  have he : (fun z : Z × Z => euclidSite (velocitySource D V E (some m) v z.2 -
      velocitySource D V E none v z.1) x) = fun z => cf z + cg z := by
    funext z
    rw [source_eq_add F v A (some m) (Or.inr rfl) hM (h _),
      source_eq_add F v A none (Or.inl rfl) hW (h _)]
    change euclidSite ((f (some m) z.2 + g' (some m) z.2) - (f none z.1 + g' none z.1)) x = _
    have hs : (f (some m) z.2 + g' (some m) z.2) - (f none z.1 + g' none z.1) =
        (f (some m) z.2 - f none z.1) + (g' (some m) z.2 - g' none z.1) := by abel
    rw [hs]
    rfl
  rw [he]
  have htri := lpNorm_add_le hm (g := cg) (by exact_mod_cast hp)
  have hG' := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ Z₂*G₂+B₂*R₂))
    (mul_le_mul_of_nonneg_right (ha x) hG)) (sq_nonneg (d : ℝ))
  exact (htri.trans (add_le_add hcan (hgb.trans hG'))).trans_eq (by ring)

end

end SigmaModel.ConditionalInverse
