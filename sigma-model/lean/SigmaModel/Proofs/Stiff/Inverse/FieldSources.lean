module

public import SigmaModel.Proofs.Stiff.Inverse.JetMomentReaders
public import SigmaModel.Proofs.Stiff.Inverse.Coupling

/-!
# ConditionalInverse: combine the canonical and skew contributions
P2:L2574–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory RegularWallFreeEnergy
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
  {V : Config g.Y (d+1)} {E : Frame d g.X} {m : ℕ} {γ : ℝ}
local notation "Z" => EuclidCoords g.X d

/-- The first variation in a moving frame is a canonical variation plus a local skew term. -/
theorem source_eq_add (F : Families D V E m γ) (v : Variation g d)
    (A : g.X → Amb d →L[ℝ] Amb d) (n : Option ℕ) (hn : n = none ∨ n = some m)
    (hW : Bg.HasPolynomialJets (framePotential D n E V))
    (h : ∀ z, D.variationW V E n v z = coarseVariation (D.family V E n) V v.w z +
      gaugeVariation (framePotential D n E V) A z) (z : Z) :
    velocitySource D V E n v z = euclidGrad (coarseVariation (D.family V E n) V v.w) z +
      euclidGrad (gaugeVariation (framePotential D n E V) A) z := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (coarseVariation (D.family V E n) V v.w) := by
    apply coarseVariation_smooth
    rcases hn with rfl | rfl
    · exact conditional_ambient_smooth F.regular.1 (F.base_mem none)
    · exact conditional_ambient_smooth F.modified.1 (F.base_mem (some m))
  have hG := (gaugeVariation_jets hW A).1
  funext c
  unfold velocitySource euclidGrad Bg.coordDeriv
  rw [funext h, fderiv_fun_add (hs.differentiable (by simp) z) (hG.differentiable (by simp) z)]
  rfl

/-- Both terms in the moving-frame source have polynomial jets. -/
theorem source_jets (F : Families D V E m γ) (v : Variation g d)
    (A : g.X → Amb d →L[ℝ] Amb d) (n : Option ℕ) (hn : n = none ∨ n = some m)
    (hW : Bg.HasPolynomialJets (framePotential D n E V))
    (h : ∀ z, D.variationW V E n v z = coarseVariation (D.family V E n) V v.w z +
      gaugeVariation (framePotential D n E V) A z) (c : EuclidCoord g.X d) :
    Bg.HasPolynomialJets (fun z => velocitySource D V E n v z c) := by
  simp_rw [source_eq_add F v A n hn hW h, Pi.add_apply]
  refine Bg.Homotopy.jets_add ?_ (Bg.Homotopy.jets_coordDeriv (gaugeVariation_jets hW A) c)
  rcases hn with rfl | rfl
  · exact canonical_source_jets v.w F.regular.1 (F.base_mem none) c
  · exact canonical_source_jets v.w F.modified.1 (F.base_mem (some m)) c

/-- A row bound on the coarse exponential kernel also bounds its action on the frame derivative. -/
theorem gauge_row (D : ConditionalData g d) (w : g.Y → Amb (d+1))
    (A : g.X → Amb d →L[ℝ] Amb d) {R T CE : ℝ}
    (ha : ∀ y, ‖A y‖ ≤ CE * D.H R w y) (hCE : 0 ≤ CE)
    (K : g.X → g.X → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hk : ∀ x, ∑ y, K x y * D.H R w y ≤ T * D.H R w x) (x : g.X) :
    ∑ y, K x y * ‖A y‖ ≤ CE * T * D.H R w x := by
  calc
    _ ≤ ∑ y, K x y * (CE * D.H R w y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ha y) (hK x y)
    _ = CE * ∑ y, K x y * D.H R w y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hk x) hCE).trans_eq (by ring)

/-- The regular source moment, from the canonical moment and the gauge product estimate. -/
theorem regular_source_moment (F : Families D V E m γ) (v : Variation g d)
    (A : g.X → Amb d →L[ℝ] Amb d) {p : ℝ≥0} (hp : 1 ≤ p)
    {r R CE T B B₂ Z₂ : ℝ} (hR : 0 ≤ R) (hrR : R ≤ r)
    (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂) (hZ₂ : 0 ≤ Z₂) (hCE : 0 ≤ CE)
    (ha : ∀ y, ‖A y‖ ≤ CE * D.H R v.w y)
    (hrow : ∀ x, ∑ y, Real.exp (-r * siteDist (g.index x) (g.index y)) * D.H R v.w y ≤
      T * D.H R v.w x)
    (hW : Bg.HasPolynomialJets (D.W V E))
    (h : ∀ z, D.variationW V E none v z = coarseVariation (D.family V E none) V v.w z +
      gaugeVariation (D.W V E) A z)
    (hj : ChartMoments (euclidLaw D.b (D.W V E)) p
      (fun J C => euclidJet (D.ambientFamily V E none) J C (fieldCoord V)) B r)
    (hj₂ : ChartMoments (euclidLaw D.b (D.W V E)) (2*p)
      (fun J C => euclidJet (D.ambientFamily V E none) J C (fieldCoord V)) B₂ r)
    (hz : ∀ y, MemLp (fun z => euclidSite z y) ((2*p : ℝ≥0) : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) (2*p) (fun z => euclidSite z y) ≤ Z₂)
    (hE : Stiff.IsFrame (D.pred V) E) (x : g.X) :
    euclidLp (euclidLaw D.b (D.W V E)) p (fun z => euclidSite (velocitySource D V E none v z) x) ≤
      ((d : ℝ)*(d+1)*B + (d : ℝ)^2*(Z₂*B₂*CE*T+CE*B)) * D.H R v.w x := by
  have hr := hR.trans hrR
  obtain ⟨hm, hcan⟩ := canonical_regular_moment F hp v.w hR hrR hB hj x
  have hg (x : g.X) (i : Fin d) : ScalarMoment (euclidLaw D.b (D.W V E)) p
      (fun z => euclidGrad (D.W V E) z (x,i)) B := by
    have he := funext fun z => flat_jet_gradient hE none z (x,i)
    rw [← show _ = (fun z => euclidGrad (D.W V E) z (x,i)) from he]
    exact fineOne_moment hr hB hj (x,i)
  have hh (x y : g.X) (i j : Fin d) : ScalarMoment (euclidLaw D.b (D.W V E)) (2*p)
      (fun z => euclidHess (D.W V E) z (y,j) (x,i))
      (B₂ * Real.exp (-r * siteDist (g.index x) (g.index y))) := by
    have he := funext fun z => flat_jet_hessian hE none z (y,j) (x,i)
    rw [← show _ = (fun z => euclidHess (D.W V E) z (y,j) (x,i)) from he]
    exact fineTwo_moment hr hB₂ hj₂ x y i j
  obtain ⟨_, hgb⟩ := gauge_single_moment hp hW.1 hz hg hh A x
  have hS := gauge_row D v.w A ha hCE _ (fun _ _ => Real.exp_nonneg _) hrow x
  simp_rw [source_eq_add F v A none (Or.inl rfl) hW h]
  change euclidLp _ p (fun z => euclidSite (_ + euclidGrad (gaugeVariation (D.W V E) A) z) x) ≤ _
  have he : ∀ z : Z, euclidSite (euclidGrad (coarseVariation (D.family V E none) V v.w) z +
      euclidGrad (gaugeVariation (D.W V E) A) z) x =
      euclidSite (euclidGrad (coarseVariation (D.family V E none) V v.w) z) x +
      euclidSite (euclidGrad (gaugeVariation (D.W V E) A) z) x := fun _ => rfl
  simp_rw [he]
  have htri := lpNorm_add_le hm
    (g := fun z => euclidSite (euclidGrad (gaugeVariation (D.W V E) A) z) x)
    (by exact_mod_cast hp)
  have hG := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hS (mul_nonneg hZ₂ hB₂))
    (mul_le_mul_of_nonneg_right (ha x) hB)) (sq_nonneg (d : ℝ))
  exact (htri.trans (add_le_add hcan (hgb.trans hG))).trans_eq (by ring)

end

end SigmaModel.ConditionalInverse
