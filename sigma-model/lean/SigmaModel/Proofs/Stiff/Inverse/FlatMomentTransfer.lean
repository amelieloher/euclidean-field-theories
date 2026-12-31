module

public import SigmaModel.Proofs.Stiff.Inverse.FlatComparison
public import SigmaModel.Proofs.Stiff.Inverse.FlatSource
public import SigmaModel.Proofs.Stiff.Inverse.GaugeVariation
public import SigmaModel.Proofs.Stiff.Inverse.CoordinateJets

/-!
# ConditionalInverse: transfer chart-jet moments to the source and Hessian components
P2:L2559–2562 and P2:L2570–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory RegularWallFreeEnergy
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
  {V : Config g.Y (d+1)} {E : Frame d g.X} {N : ℕ} {γ : ℝ}
local notation "Z" => EuclidCoords g.X d
local notation "K" => (g.Y × Fin (d+1))

/-- Regular and perturbed derivatives differ by the sum of a wall term and the regular
derivative difference along the segment. -/
theorem flat_jet_pair_moment (F : Families D V E N γ)
    {ν : Measure (Z × Z)} {p : ℝ≥0} (hp : 1 ≤ p)
    {A B c s Q S e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hQ : 0 ≤ Q) (he : 0 ≤ e) (hreg : AllRegularJets D V E A s)
    (hwall : WallJetBounds D V E N p B c s)
    (hν : Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E N)) ν)
    (hw₀ : WeightMoments (euclidLaw D.b (D.W V E)) p s Q)
    (hw₁ : WeightMoments (euclidLaw D.b (D.WM V E N)) p s Q)
    (hmass : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-(s/2)*siteDist Y (g.index x)) ≤ S)
    (hdist : ∀ x : g.X, MemLp (fun z => euclidSite (z.2-z.1) x) ((2*p : ℝ≥0) : ℝ≥0∞) ν ∧
      euclidLp ν (2*p) (fun z => euclidSite (z.2-z.1) x) ≤ e)
    (J : List K) (C : List (EuclidCoord g.X d)) (hJ : 0 < J.length + C.length)
    (hk : J.length + C.length ≤ 7) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    ScalarMoment ν p (fun z =>
      euclidJet (D.ambientFamily V E (some N)) J C (fieldCoord V) z.2 -
        euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z.1)
      ((B * Real.exp (-c*D.b) + 4*A*Q*d*S*e) *
        Real.exp (-(s/2)*euclidDiameter (jetBlocks J C))) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  let f₀ := euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
  let f₁ := euclidJet (D.ambientFamily V E (some N)) J C (fieldCoord V)
  let δ := euclidDiameter (jetBlocks J C)
  obtain h := wall_jet_bound F hwall J C hJ (hk.trans (by decide))
  let μ₁ := euclidLaw D.b (D.WM V E N)
  have h₁ : ScalarMoment μ₁ p (fun z => f₁ z-f₀ z)
      (B * Real.exp (-c*D.b) * Real.exp (-(s/2)*δ)) := by
    refine ⟨h.1, h.2.trans ?_⟩
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (Real.exp_nonneg _))
    apply Real.exp_le_exp.mpr
    have hδ : 0 ≤ δ := EuclidTreeSums.diameter_nonneg _
    nlinarith [mul_nonneg hs hδ]
  have h₂ := flat_jet_coupled_difference hp hA hs hQ he F.regular.1 (F.base_mem none)
    hreg hν hw₀ hw₁ hmass hdist J C hJ hk
  have hS := (h₁.comp_map measurable_snd hν.2).add hp h₂
  have hfun : (fun z : Z × Z => f₁ z.2-f₀ z.1) =
      fun z => (f₁ z.2-f₀ z.2)+(f₀ z.2-f₀ z.1) := by funext z; ring
  change ScalarMoment ν p (fun z => f₁ z.2-f₀ z.1) _
  rw [hfun]
  exact hS.of_le (by dsimp only [δ]; rw [add_mul])

/-- A spatial first jet in the flat family reads an ordinary force component. -/
theorem flat_jet_gradient (hE : Stiff.IsFrame (D.pred V) E) (n : Option ℕ)
    (z : Z) (a : EuclidCoord g.X d) :
    euclidJet (D.ambientFamily V E n) [] [a] (fieldCoord V) z =
      euclidGrad (framePotential D n E V) z a := by
  change euclidGrad (D.ambientFamily V E n (fieldCoord V)) z a = _
  rw [ambientFamily_base hE]
  cases n <;> rfl

/-- Two spatial slots read the ordinary Hessian entries, with the inner derivative last. -/
theorem flat_jet_hessian (hE : Stiff.IsFrame (D.pred V) E) (n : Option ℕ)
    (z : Z) (a c : EuclidCoord g.X d) :
    euclidJet (D.ambientFamily V E n) [] [c,a] (fieldCoord V) z =
      euclidHess (framePotential D n E V) z a c := by
  change euclidHess (D.ambientFamily V E n (fieldCoord V)) z a c = _
  rw [ambientFamily_base hE]
  cases n <;> rfl

/-- Sum over coarse scalar directions at a fixed fine site. -/
theorem flat_source_sum {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}
    (hp : 1 ≤ p) (w : g.Y → Amb (d+1)) {A r : ℝ} (_hA : 0 ≤ A)
    (x : g.X) (q : K → Fin d → Ω → ℝ)
    (hq : ∀ k i, ScalarMoment μ p (q k i)
      (A * Real.exp (-r * siteDist (g.index x) k.1))) :
    let f := fun z => WithLp.toLp 2 (fun i : Fin d => ∑ k : K, w k.1 k.2 * q k i z)
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ (d : ℝ)*(d+1)*A*D.H r w x := by
  let f := fun z => WithLp.toLp 2 (fun i : Fin d => ∑ k : K, w k.1 k.2 * q k i z)
  have hq' (k : K) (i : Fin d) : ScalarMoment μ p (fun z => w k.1 k.2 * q k i z)
      (‖w k.1‖ * (A * Real.exp (-r * siteDist (g.index x) k.1))) := by
    have h := (hq k i).scale (norm_nonneg (w k.1))
    refine ScalarMoment.majorize ((hq k i).1.aestronglyMeasurable.const_mul _) h fun z => ?_
    rw [abs_mul, abs_mul, abs_norm, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (abs_nonneg _)
  have hc (i : Fin d) : ScalarMoment μ p (fun z => f z i) ((d+1)*A*D.H r w x) := by
    refine (ScalarMoment.sum hp (fun k => hq' k i)).of_le ?_
    unfold ConditionalData.H
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun Y _ => ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  obtain ⟨hm, hl⟩ := block_lp_of_components hp f _ hc
  refine ⟨hm, hl.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

end SigmaModel.ConditionalInverse
