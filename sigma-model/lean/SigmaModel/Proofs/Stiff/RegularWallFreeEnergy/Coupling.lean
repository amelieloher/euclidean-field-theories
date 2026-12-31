module

public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Moments
import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Segment
import SigmaModel.Proofs.Euclid.Pair.ResponseMoment
import SigmaModel.Proofs.Euclid.TreeSums.Geometry

/-! # Comparing regular jets on the conditional coupling, P2:L2670–2673. -/

public section

namespace SigmaModel.RegularWallFreeEnergy

open MeasureTheory Compact Stiff Finset GaussianFreeEnergy
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}
local notation "K" => (g.Y × Fin (d+1))
local notation "Z" => (EuclidCoords g.X d)

private theorem siteWeight_segment (r : ℝ) (Y : g.Y) (x y : Z)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    siteWeight r (AffineMap.lineMap x y t) Y ≤
      2 * (siteWeight r x Y + siteWeight r y Y) := by
  have hsite (u : g.X) : euclidSite (AffineMap.lineMap x y t) u =
      (1-t) • euclidSite x u + t • euclidSite y u := by
    ext i
    simp only [AffineMap.lineMap_apply_module, euclidSite, PiLp.add_apply, PiLp.smul_apply,
      WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply]
  have hsq (u : g.X) : ‖euclidSite (AffineMap.lineMap x y t) u‖^2 ≤
      2 * (‖euclidSite x u‖^2 + ‖euclidSite y u‖^2) := by
    rw [hsite]
    have h := norm_add_le ((1-t) • euclidSite x u) (t • euclidSite y u)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at h
    have hn : ‖(1-t) • euclidSite x u + t • euclidSite y u‖ ≤
        ‖euclidSite x u‖ + ‖euclidSite y u‖ := by
      refine h.trans (add_le_add ?_ ?_)
      · exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
      · exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by
      nlinarith [sq_nonneg (‖euclidSite x u‖ - ‖euclidSite y u‖)])
  unfold siteWeight
  calc
    _ ≤ 1 + ∑ u : g.X, 2 * (Real.exp (-r * siteDist Y (g.index u)) *
        ‖euclidSite x u‖^2 + Real.exp (-r * siteDist Y (g.index u)) * ‖euclidSite y u‖^2) := by
      apply add_le_add le_rfl
      refine (sum_le_sum (fun u _ =>
        mul_le_mul_of_nonneg_left (hsq u) (Real.exp_nonneg _))).trans_eq ?_
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      linarith

/-- Marginal moments are unchanged when evaluated on the corresponding side of a coupling. -/
theorem moment_comp_measurePreserving {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] {μ : Measure X} {ν : Measure Y} {a : X → Y}
    (ha : MeasurePreserving a μ ν) {p : ℝ≥0} {f : Y → F}
    (hf : MemLp f (p : ℝ≥0∞) ν) :
    MemLp (f ∘ a) (p : ℝ≥0∞) μ ∧ euclidLp μ p (f ∘ a) = euclidLp ν p f := by
  refine ⟨hf.comp_measurePreserving ha, ?_⟩
  unfold euclidLp
  congr 1
  rw [← ha.map_eq] at hf ⊢
  exact (eLpNorm_map_measure hf.aestronglyMeasurable ha.measurable.aemeasurable).symm

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

/-- The one-extra-derivative bound transfers exponential coordinate closeness to the
pure coarse parameter jets, using only moments of the endpoint weights. -/
theorem regular_jet_coupled_difference {U : Set (K → ℝ)}
    {ν : Measure (Z × Z)} {μ₀ μ₁ : Measure Z} {p : ℝ≥0} (hp : 1 ≤ p)
    {A r Q S e : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hQ : 0 ≤ Q) (he : 0 ≤ e)
    (hf : EuclidParamTest U (D.ambientFamily V E none)) (hV : fieldCoord V ∈ U)
    (hreg : RegularJetBounds D V E A r)
    (hν : Bg.IsCoupling μ₀ μ₁ ν)
    (hw₀ : WeightMoments (g := g) (d := d) μ₀ p r Q)
    (hw₁ : WeightMoments (g := g) (d := d) μ₁ p r Q)
    (hmass : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ S)
    (hdist : ∀ x : g.X, MemLp (fun z => euclidSite (z.2-z.1) x) ((2*p : ℝ≥0) : ℝ≥0∞) ν ∧
      euclidLp ν (2*p) (fun z => euclidSite (z.2-z.1) x) ≤ e)
    (J : List K) (hJ : 0 < J.length) (hk : J.length ≤ 7) :
    let f := euclidJet (D.ambientFamily V E none) J [] (fieldCoord V)
    MemLp (fun z => f z.2 - f z.1) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => f z.2 - f z.1) ≤ 4*A*Q*d*S*e := by
  classical
  let _ := CompactMinimumTools.siteMetric g.coarse
  have hj : J ≠ [] := by rintro rfl; simp at hJ
  obtain ⟨j, J, rfl⟩ := List.exists_cons_of_ne_nil hj
  let Y := j.1
  let f := euclidJet (D.ambientFamily V E none) (j :: J) [] (fieldCoord V)
  let w (z : Z × Z) := siteWeight r z.1 Y + siteWeight r z.2 Y
  let W (u : g.X) := Real.exp (-r * siteDist Y (g.index u))
  let F (u : EuclidCoord g.X d) (z : Z × Z) :=
    (2*A*W u.1) * ‖w z‖ * ‖euclidSite (z.2-z.1) u.1‖
  have hs := euclid_jet_smooth hf hV (j :: J) []
  have hw₀' := moment_comp_measurePreserving ⟨measurable_fst, hν.1⟩ (hw₀.bound Y).1
  have hw₁' := moment_comp_measurePreserving ⟨measurable_snd, hν.2⟩ (hw₁.bound Y).1
  have hp' : 1 ≤ 2*p := hp.trans (le_mul_of_one_le_left (show 0 ≤ p from zero_le) (by norm_num))
  have hw : MemLp w ((2*p : ℝ≥0) : ℝ≥0∞) ν ∧ euclidLp ν (2*p) w ≤ 2*Q := by
    refine ⟨hw₀'.1.add hw₁'.1, ?_⟩
    calc
      _ ≤ euclidLp ν (2*p) (_ ∘ Prod.fst) + euclidLp ν (2*p) (_ ∘ Prod.snd) :=
        euclidLp_add_le' hp' hw₀'.1 hw₁'.1
      _ ≤ 2*Q := by
        rw [hw₀'.2, hw₁'.2, two_mul Q]
        exact add_le_add (hw₀.bound Y).2 (hw₁.bound Y).2
  have hmajor (z : Z × Z) : ‖f z.2 - f z.1‖ ≤ ∑ u, F u z := by
    have hw0 : 0 ≤ w z := by unfold w siteWeight; positivity
    refine (norm_sub_le_weighted_segment (hs.differentiable (by simp)) z.1 z.2
      (fun u => 2*A*w z*W u.1) (fun t ht u => ?_)).trans ?_
    · change ‖Bg.coordDeriv u f (AffineMap.lineMap z.1 z.2 t)‖ ≤ _
      rw [Real.norm_eq_abs, euclid_jet_coordDeriv hf hV]
      have hn : 0 < (j :: J).length + [u].length := by simp
      have hm : (j :: J).length + [u].length ≤ 8 := by simpa using Nat.succ_le_succ hk
      have hh := regular_jet_bound hf hV hreg (j :: J) [u] hn hm
        (AffineMap.lineMap z.1 z.2 t)
      dsimp only at hh
      rw [jetAnchor_cons] at hh
      refine hh.trans ?_
      rw [show 2*A*w z = A*(2*w z) by ring]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (siteWeight_segment r Y z.1 z.2 ht) hA
      · apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr)
        change dist Y (g.index u.1) ≤ euclidDiameter (jetBlocks (j :: J) [u])
        exact EuclidTreeSums.dist_le_diameter (by simp [Y, jetBlocks]) (by simp [jetBlocks])
      · positivity
      · positivity
    · apply sum_le_sum
      intro u _
      have hu : |z.2 u - z.1 u| ≤ ‖euclidSite (z.2-z.1) u.1‖ := by
        simpa only [euclidSite, WithLp.ofLp_toLp, Pi.sub_apply, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (euclidSite (z.2-z.1) u.1) u.2)
      simpa only [F, Real.norm_of_nonneg hw0, mul_right_comm (2*A) (w z)] using
        mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*A*w z*W u.1)
  have hF (u : EuclidCoord g.X d) : MemLp (F u) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (F u) ≤ (2*A*W u.1) * (2*Q*e) := by
    have h := EuclidPair.scaled_norm_mul_lp (zero_lt_one.trans_le hp) hw.1 (hdist u.1).1
      (C := 2*A*W u.1) (by positivity)
    refine ⟨h.1, h.2.trans ?_⟩
    change (2*A*W u.1) * (euclidLp ν (2*p) w *
      euclidLp ν (2*p) (fun z => euclidSite (z.2-z.1) u.1)) ≤ _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hw.2 (hdist u.1).2 ENNReal.toReal_nonneg (by positivity)) (by positivity)
  have hsm := (hs.continuous.comp continuous_snd).sub (hs.continuous.comp continuous_fst)
  obtain ⟨hm, hb⟩ := EuclidPair.sum_majorant_lp hp hsm.aestronglyMeasurable F _ hF hmajor
  refine ⟨hm, hb.trans ?_⟩
  rw [← sum_mul]
  have hs' : ∑ u : EuclidCoord g.X d, W u.1 = (d : ℝ) * ∑ x : g.X, W x := by
    rw [Fintype.sum_prod_type, mul_sum]
    simp [nsmul_eq_mul]
  calc
    (∑ u : EuclidCoord g.X d, 2*A*W u.1) * (2*Q*e) =
        (2*A) * ((d : ℝ) * ∑ x, W x) * (2*Q*e) := by rw [← mul_sum, hs']
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_left (hmass Y)
        (show 0 ≤ 4*A*Q*d*e by positivity)
      dsimp [W] at *
      convert hmul using 1 <;> ring

end

end SigmaModel.RegularWallFreeEnergy


