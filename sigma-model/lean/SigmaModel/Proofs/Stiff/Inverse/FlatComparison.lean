module

public import SigmaModel.Proofs.Stiff.Inverse.ScalarMoments
public import SigmaModel.Proofs.Stiff.Taylor.Quartic
public import SigmaModel.Proofs.Stiff.Inverse.HessianDifference
public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Coupling
public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Segment

/-!
# ConditionalInverse: retain spatial decay when comparing regular chart jets
P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory RegularWallFreeEnergy
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {E : Frame d g.X}
local notation "Z" => EuclidCoords g.X d
local notation "K" => (g.Y × Fin (d+1))

private theorem siteWeight_on_segment (r : ℝ) (Y : g.Y) (x y : Z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    siteWeight r (AffineMap.lineMap x y t) Y ≤ 2*(siteWeight r x Y + siteWeight r y Y) := by
  have hsite (u : g.X) : euclidSite (AffineMap.lineMap x y t) u =
      (1-t) • euclidSite x u + t • euclidSite y u := by
    ext i
    simp only [AffineMap.lineMap_apply_module, euclidSite, PiLp.add_apply, PiLp.smul_apply,
      WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply]
  have hsq (u : g.X) : ‖euclidSite (AffineMap.lineMap x y t) u‖^2 ≤
      2*(‖euclidSite x u‖^2 + ‖euclidSite y u‖^2) := by
    rw [hsite]
    have hn := norm_add_le ((1-t) • euclidSite x u) (t • euclidSite y u)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at hn
    have h' := hn.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1]))
      (mul_le_of_le_one_left (norm_nonneg _) ht.2))
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans
      (by nlinarith [sq_nonneg (‖euclidSite x u‖-‖euclidSite y u‖)])
  unfold siteWeight
  refine (add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (hsq u) (Real.exp_nonneg _))).trans ?_
  calc
    _ = 1 + 2*(∑ u : g.X, Real.exp (-r * siteDist Y (g.index u)) * ‖euclidSite x u‖^2 +
               ∑ u : g.X, Real.exp (-r * siteDist Y (g.index u)) * ‖euclidSite y u‖^2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ ≤ _ := by linarith

private theorem jet_append_deriv {U : Set (K → ℝ)}
    (hf : EuclidParamTest U (D.ambientFamily V E none)) (hV : fieldCoord V ∈ U)
    (J : List K) (C : List (EuclidCoord g.X d)) (z : Z) (c : EuclidCoord g.X d) :
    Bg.coordDeriv c (euclidJet (D.ambientFamily V E none) J C (fieldCoord V)) z =
      euclidJet (D.ambientFamily V E none) J (C ++ [c]) (fieldCoord V) z := by
  rw [euclid_jet_coordDeriv hf hV]
  unfold euclidJet
  apply EuclidRecursion.mixed_perm hf hV z
  simp only [List.map_cons, List.map_append, List.map_nil]
  exact List.Perm.append_left _ (by simpa using
    (List.perm_middle (a := Sum.inr c) (l₁ := C.map Sum.inr) (l₂ := [])).symm)

/-- The regular jets can be anchored at any label of the derivative. -/
abbrev AllRegularJets (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (A r : ℝ) : Prop :=
  ∀ z : Z, ∀ m : ℕ, 0 < m → m ≤ 8 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
    (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
    |conditionalJet (D.family V E none) V z I v| ≤
      A * siteWeight r z (blockLabel g (I i)) * Real.exp (-r * diameter (blockLabel g ∘ I))

private theorem regular_jet_bound_at {U : Set (K → ℝ)} {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hf : EuclidParamTest U (D.ambientFamily V E none)) (hV : fieldCoord V ∈ U)
    (hreg : AllRegularJets D V E A r) (J : List K) (C : List (EuclidCoord g.X d))
    (h : 0 < J.length + C.length) (hk : J.length + C.length ≤ 8) (z : Z)
    (Y : g.Y) (hY : Y ∈ jetBlocks J C) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    |euclidJet (D.ambientFamily V E none) J C (fieldCoord V) z| ≤
      A * siteWeight r z Y * Real.exp (-r * euclidDiameter (jetBlocks J C)) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  let L := mixedLabels J C
  let I : Fin L.length → g.X ⊕ g.Y := fun i => (L.get i).1
  obtain ⟨hl, hv, hlabels⟩ := RegularSizeEstimate.mixed_basis_labels J C
  have he : L.map (fun a => blockLabel g a.1) = jetBlocks J C := by
    simpa only [jetBlocks, List.map_map, L] using hlabels
  have hslot (y : g.Y) (hy : y ∈ jetBlocks J C) : ∃ i, blockLabel g (I i) = y := by
    rw [← he] at hy
    obtain ⟨b, hb, hby⟩ := List.mem_map.mp hy
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    exact ⟨i, (congrArg (fun a => blockLabel g a.1) hi).trans hby⟩
  obtain ⟨i, hi⟩ := hslot Y hY
  have hd : euclidDiameter (jetBlocks J C) ≤ (diameter (blockLabel g ∘ I) : ℝ) :=
    EuclidTreeSums.diameter_le _ _ (Nat.cast_nonneg _) fun a ha b hb => by
      obtain ⟨i, rfl⟩ := hslot a ha
      obtain ⟨j, rfl⟩ := hslot b hb
      change (siteDist ((blockLabel g ∘ I) i) ((blockLabel g ∘ I) j) : ℝ) ≤ _
      exact_mod_cast ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) i j
  dsimp only
  rw [RegularFamily.mixed_identity D V E none hf.1 hV hf.2.1]
  have hb := hreg z L.length (hl ▸ h) (hl ▸ hk) I _ hv i
  rw [hi] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
  · exact mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hr)
  · exact mul_nonneg hA (by unfold siteWeight; positivity)

/-- One additional derivative along the segment leaves half of the original diameter
exponential after summing the displacement coordinates. -/
theorem flat_jet_coupled_difference {U : Set (K → ℝ)}
    {ν : Measure (Z × Z)} {μ₀ μ₁ : Measure Z} {p : ℝ≥0} (hp : 1 ≤ p)
    {A r Q S e : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hQ : 0 ≤ Q) (he : 0 ≤ e)
    (hf : EuclidParamTest U (D.ambientFamily V E none)) (hV : fieldCoord V ∈ U)
    (hreg : AllRegularJets D V E A r) (hν : Bg.IsCoupling μ₀ μ₁ ν)
    (hw₀ : WeightMoments (g := g) (d := d) μ₀ p r Q)
    (hw₁ : WeightMoments (g := g) (d := d) μ₁ p r Q)
    (hmass : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-(r/2)*siteDist Y (g.index x)) ≤ S)
    (hdist : ∀ x : g.X, MemLp (fun z => euclidSite (z.2-z.1) x) ((2*p : ℝ≥0) : ℝ≥0∞) ν ∧
      euclidLp ν (2*p) (fun z => euclidSite (z.2-z.1) x) ≤ e)
    (J : List K) (C : List (EuclidCoord g.X d)) (hJ : 0 < J.length + C.length)
    (hk : J.length + C.length ≤ 7) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    let f := euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
    ScalarMoment ν p (fun z => f z.2 - f z.1)
      (4*A*Q*d*S*e * Real.exp (-(r/2)*euclidDiameter (jetBlocks J C))) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  let f := euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
  have hlen : 0 < (jetBlocks J C).length := by simpa using hJ
  let i₀ : Fin (jetBlocks J C).length := ⟨0,hlen⟩
  let Y := (jetBlocks J C).get i₀
  let κ := Real.exp (-(r/2)*euclidDiameter (jetBlocks J C))
  let w (z : Z × Z) := siteWeight r z.1 Y + siteWeight r z.2 Y
  let P (u : g.X) := Real.exp (-(r/2)*siteDist Y (g.index u))
  have hY : Y ∈ jetBlocks J C := List.get_mem _ _
  have hD (u : EuclidCoord g.X d) : Real.exp (-r*euclidDiameter (jetBlocks J (C ++ [u]))) ≤
      κ * P u.1 := by
    let L := jetBlocks J (C ++ [u])
    have hL : L = jetBlocks J C ++ [g.index u.1] := by simp [L, List.append_assoc]
    have hmem : jetBlocks J C ⊆ L := by rw [hL]; exact (List.prefix_append _ _).subset
    have hδ : euclidDiameter (jetBlocks J C) ≤ euclidDiameter L :=
      EuclidTreeSums.diameter_le _ _ (EuclidTreeSums.diameter_nonneg _) fun a ha b hb =>
        EuclidTreeSums.dist_le_diameter (hmem ha) (hmem hb)
    have hY' : g.index u.1 ∈ L := by simp [hL]
    have hdist : (siteDist Y (g.index u.1) : ℝ) ≤ euclidDiameter L :=
      EuclidTreeSums.dist_le_diameter (hmem hY) hY'
    rw [show jetBlocks J (C ++ [u]) = L from rfl, show κ * P u.1 =
      Real.exp (-(r/2)*euclidDiameter (jetBlocks J C) -(r/2)*siteDist Y (g.index u.1)) by
      rw [sub_eq_add_neg, ← Real.exp_add]
      congr 1
      ring]
    have h₁ := mul_le_mul_of_nonneg_left hδ hr
    have h₂ := mul_le_mul_of_nonneg_left hdist hr
    exact Real.exp_le_exp.mpr (by linarith only [h₁,h₂])
  have hp2 : 1 ≤ 2*p := le_trans hp (le_mul_of_one_le_left p.coe_nonneg (by norm_num))
  have hw : ScalarMoment ν (2*p) w (Q+Q) :=
    (ScalarMoment.comp_map measurable_fst hν.1 (hw₀.bound Y)).add hp2
      (ScalarMoment.comp_map measurable_snd hν.2 (hw₁.bound Y))
  let M (u : EuclidCoord g.X d) (z : Z × Z) := 2*A*κ*P u.1 * w z * (z.2 u-z.1 u)
  have hm (u : EuclidCoord g.X d) : ScalarMoment ν p (M u) ((2*A*κ*P u.1*(Q+Q))*e) :=
    (hw.scale (by dsimp only [κ, P]; positivity)).mul (zero_lt_one.trans_le hp)
      (site_eval_difference (i := u.2) (hdist u.1))
  have hs := (euclid_jet_smooth hf hV J C).differentiable (by simp)
  have hterm (z : Z × Z) : ‖f z.2-f z.1‖ ≤ ∑ u, |M u z| := by
    have hweight : 0 ≤ w z := by unfold w siteWeight; positivity
    refine (norm_sub_le_weighted_segment hs z.1 z.2 (fun u => 2*A*κ*P u.1 * w z)
      (fun t ht u => ?_)).trans_eq ?_
    · change |Bg.coordDeriv u f (AffineMap.lineMap z.1 z.2 t)| ≤ _
      rw [jet_append_deriv hf hV]
      have hJ' : 0 < J.length + (C ++ [u]).length := by simp
      have hk' : J.length + (C ++ [u]).length ≤ 8 := by
        simpa [← Nat.add_assoc] using Nat.succ_le_succ hk
      have hY' : Y ∈ jetBlocks J (C ++ [u]) := by
        have he : jetBlocks J (C ++ [u]) = jetBlocks J C ++ [g.index u.1] := by
          simp [List.append_assoc]
        rw [he]
        exact (List.prefix_append _ _).subset hY
      have hb := regular_jet_bound_at hA hr hf hV hreg J (C ++ [u]) hJ' hk'
        (AffineMap.lineMap z.1 z.2 t) Y hY'
      apply hb.trans
      have hun := siteWeight_on_segment r Y z.1 z.2 ht
      have hA0 : 0 ≤ A * (2*w z) := by positivity
      have hE := mul_le_mul (mul_le_mul_of_nonneg_left hun hA) (hD u) (Real.exp_nonneg _) hA0
      exact hE.trans_eq (by ring)
    · refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [M]
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*A*κ*P u.1*w z by dsimp only [κ, P]; positivity)]
  have hS (u : EuclidCoord g.X d) : ScalarMoment ν p (fun z => |M u z|)
      ((2*A*κ*P u.1*(Q+Q))*e) := by
    have h := hm u
    change MemLp (fun z => ‖M u z‖) _ _ ∧ lpNorm (fun z => ‖M u z‖) _ _ ≤ _
    refine ⟨h.1.norm, ?_⟩
    rw [lpNorm_norm h.1.aestronglyMeasurable]
    exact h.2
  have hsm : AEStronglyMeasurable (fun z : Z × Z => f z.2 - f z.1) ν :=
    ((hs.continuous.comp continuous_snd).sub (hs.continuous.comp continuous_fst)).measurable
      |>.aestronglyMeasurable
  refine (ScalarMoment.majorize hsm (ScalarMoment.sum hp hS)
    (fun z => (hterm z).trans (le_abs_self _))).of_le ?_
  calc
    _ = (4*A*Q*(d : ℝ)*e*κ) * ∑ y : g.X, P y := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ (4*A*Q*(d : ℝ)*e*κ)*S := mul_le_mul_of_nonneg_left (hmass Y) (by
      dsimp only [κ]; positivity)
    _ = _ := by ring

end

end SigmaModel.ConditionalInverse
