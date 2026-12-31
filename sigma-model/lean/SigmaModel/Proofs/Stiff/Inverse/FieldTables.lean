module

public import SigmaModel.Proofs.Stiff.Inverse.PairSources
public import SigmaModel.Proofs.Stiff.Inverse.Budgets

/-!
# ConditionalInverse: local estimates for the actual affine sources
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

/-- The weight, wall and site moment estimates for one field. -/
structure FieldTables (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (m : ℕ) (C : MomentConstants) (s : ℝ) : Prop where
  regular : AllRegularJets D V E C.A s
  wall : ∀ p : ℝ≥0, 2 ≤ p → WallJetBounds D V E m p (C.wall p) (C.rate p) s
  weight₀ : ∀ p : ℝ≥0, 2 ≤ p → WeightMoments (euclidLaw D.b (D.W V E)) p s (C.Q p)
  weight₁ : ∀ p : ℝ≥0, 2 ≤ p → WeightMoments (euclidLaw D.b (D.WM V E m)) p s (C.Q p)
  coordinate₀ : ∀ p : ℝ≥0, 2 ≤ p → ∀ x,
    MemLp (fun z => euclidSite z x) (p : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
    euclidLp (euclidLaw D.b (D.W V E)) p (fun z => euclidSite z x) ≤ C.Z p
  coordinate₁ : ∀ p : ℝ≥0, 2 ≤ p → ∀ x,
    MemLp (fun z => euclidSite z x) (p : ℝ≥0∞) (euclidLaw D.b (D.WM V E m)) ∧
    euclidLp (euclidLaw D.b (D.WM V E m)) p (fun z => euclidSite z x) ≤ C.Z p

private theorem regular_table (F : Families D V E m γ) {C : MomentConstants} {s : ℝ}
    (hs : 0 ≤ s) (h : FieldTables D V E m C s) (p : ℝ≥0) (hp : 2 ≤ p) :
    ChartMoments μ₀ p (fun J K => euclidJet (D.ambientFamily V E none) J K (fieldCoord V))
      (C.regularJet p) (s/2) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  intro J K hJ hk
  have hh := regular_jet_moment F.regular.1 (F.base_mem none) C.hA (h.weight₀ p hp)
    (fun z n hn hn8 I v hv i _ => h.regular z n hn hn8 I v hv i) J K hJ (hk.trans (by decide))
  refine ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (C.regularJet_nonneg p))⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (EuclidTreeSums.diameter_nonneg _)

private theorem wall_table (F : Families D V E m γ) {C : MomentConstants} {s : ℝ}
    (hs : 0 ≤ s) (h : FieldTables D V E m C s) (p : ℝ≥0) (hp : 2 ≤ p) :
    ChartMoments μ₁ p (fun J K z =>
      euclidJet (D.ambientFamily V E (some m)) J K (fieldCoord V) z -
      euclidJet (D.ambientFamily V E none) J K (fieldCoord V) z)
      (C.wallMoment D.b p) (s/2) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  intro J K hJ hk
  have hh := wall_jet_bound F (h.wall p hp) J K hJ (hk.trans (by decide))
  refine ⟨hh.1, hh.2.trans ?_⟩
  unfold MomentConstants.wallMoment
  rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (C.wallMoment_nonneg D.b p)
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (EuclidTreeSums.diameter_nonneg _)

private theorem pair_table (F : Families D V E m γ) {C : MomentConstants} {s : ℝ}
    (hd : C.d = d) (hs : 0 ≤ s) (h : FieldTables D V E m C s)
    (hmass : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-(s/2)*siteDist Y (g.index x)) ≤ C.S)
    {ν : Measure (Z × Z)} (hν : Bg.IsCoupling μ₀ μ₁ ν)
    (hcoord : ∀ p : ℝ≥0, 2 ≤ p → ∀ x,
      MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => euclidSite (z.2-z.1) x) ≤ C.coordinate D.b p)
    (p : ℝ≥0) (hp : 2 ≤ p) :
    ChartMoments ν p (fun J K z =>
      euclidJet (D.ambientFamily V E (some m)) J K (fieldCoord V) z.2 -
      euclidJet (D.ambientFamily V E none) J K (fieldCoord V) z.1) (C.pairJet D.b p) (s/2) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  intro J K hJ hk
  have hp₂ : 2 ≤ 2*p := hp.trans (le_mul_of_one_le_left (show 0 ≤ p from zero_le) (by norm_num))
  have hh := flat_jet_pair_moment F (le_trans (by norm_num) hp) C.hA (C.hwall p)
    hs (C.hQ p) (C.coordinate_nonneg D.b (2*p)) h.regular (h.wall p hp) hν
    (h.weight₀ p hp) (h.weight₁ p hp) hmass (hcoord (2*p) hp₂) J K hJ (hk.trans (by decide))
  simpa only [MomentConstants.pairJet, MomentConstants.regularJet, MomentConstants.wallMoment,
    hd, mul_assoc] using hh

/-- The three local estimates driving the common-noise coupling, for the actual potentials. -/
theorem field_coupling_estimates (F : Families D V E m γ) {C : MomentConstants} {s r : ℝ}
    (hd : C.d = d) (hr : 0 ≤ r) (hrs : r ≤ s/2)
    (h : FieldTables D V E m C s) (hE : Stiff.IsFrame (D.pred V) E)
    (hW : Bg.HasPolynomialJets (D.W V E)) (hM : Bg.HasPolynomialJets (D.WM V E m))
    (hmass : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-(s/2)*siteDist Y (g.index x)) ≤ C.S)
    (hrow : ∀ w x, ∑ y, Real.exp (-(s/2)*siteDist (g.index x) (g.index y)) * D.H r w y ≤
      C.T * D.H r w x)
    (hvariation : ∀ v : Variation g d, v.Valid D V E C.CE r →
      ∃ A : g.X → Amb d →L[ℝ] Amb d, (∀ x, ‖A x‖ ≤ C.CE * D.H r v.w x) ∧
      ∀ n z, D.variationW V E n v z = coarseVariation (D.family V E n) V v.w z +
        gaugeVariation (framePotential D n E V) A z) :
    CouplingEstimates D V E m r C.CE
      (fun x y => Real.exp (-(s/2)*siteDist (g.index x) (g.index y))) C.S₀
      C.regularSource (C.coordinate D.b) (C.difference D.b) := by
  have hs : 0 ≤ s := by linarith
  have hhalf : 0 ≤ s/2 := by linarith
  have htwo (p : ℝ≥0) (hp : 2 ≤ p) : 2 ≤ 2*p :=
    hp.trans (le_mul_of_one_le_left (show 0 ≤ p from zero_le) (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · intro p hp x
    have hh := wall_gradient_from_chart (D := D) (V := V) (E := E) (m := m)
      (le_trans (by norm_num) hp) (C.wallMoment_nonneg D.b p) hhalf hE
      (hW.1.differentiable (by simp)) (hM.1.differentiable (by simp))
      (wall_table F hs h p hp) x
    refine hh.trans_eq ?_
    rw [MomentConstants.coordinate, hd, mul_assoc, mul_div_cancel_left₀ _ C.hS₀.ne']
  · intro v hv
    obtain ⟨A, hA, ha⟩ := hvariation v hv
    constructor
    · intro n hn c
      refine source_jets F v A n hn ?_ (ha n) c
      rcases hn with rfl | rfl
      · exact hW
      · exact hM
    · intro p hp x
      have hp₂ := htwo p hp
      simpa only [MomentConstants.regularSource, hd] using regular_source_moment F v A
        (le_trans (by norm_num) hp) hr hrs (C.regularJet_nonneg p) (C.regularJet_nonneg (2*p))
        (C.hZ (2*p)) C.hCE hA (hrow v.w) hW (ha none) (regular_table F hs h p hp)
        (regular_table F hs h (2*p) hp₂) (h.coordinate₀ (2*p) hp₂) hE x
  · intro ν hν hz
    have hh := pair_table F hd hs h hmass hν hz
    constructor
    · intro p hp x y
      have h' := hessian_pair_from_chart (le_trans (by norm_num) hp)
        (C.pairJet_nonneg D.b p) hhalf hE (hh p hp) x y
      refine h'.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      simpa only [hd] using C.hessian_le_difference D.b p
    · intro v hv p hp x
      obtain ⟨A, hA, ha⟩ := hvariation v hv
      have hp₂ := htwo p hp
      have hMom : PairSourceMoments ν p (s/2) (C.Z (2*p)) (C.coordinate D.b (2*p))
          (C.pairJet D.b p) (C.pairJet D.b (2*p)) (C.regularJet (2*p)) D V E m :=
        ⟨hν, h.coordinate₁ (2*p) hp₂, hz (2*p) hp₂, hh p hp, hh (2*p) hp₂,
          regular_table F hs h (2*p) hp₂⟩
      have h' := paired_source_moment F (le_trans (by norm_num) hp) v A hr hrs C.hCE
        (C.hZ (2*p)) (C.coordinate_nonneg D.b (2*p)) (C.pairJet_nonneg D.b p)
        (C.pairJet_nonneg D.b (2*p)) (C.regularJet_nonneg (2*p)) hA (hrow v.w) hMom hE hW hM ha x
      have hH : 0 ≤ D.H r v.w x := Finset.sum_nonneg fun _ _ => by positivity
      refine h'.trans (mul_le_mul_of_nonneg_right ?_ hH)
      simpa only [MomentConstants.pairSource, hd] using C.pairSource_le_difference D.b p

end

end SigmaModel.ConditionalInverse
