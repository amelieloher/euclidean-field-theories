module

public import SigmaModel.Proofs.Hist.Trial.Core
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Pin.Patch.CompactExtension
public import SigmaModel.Proofs.Hist.RegularFactor.JointJets
public import SigmaModel.Proofs.Hist.RegularFactor.ParameterJets

/-!
# Uniform trial partition jets

The cutoff extension of the incoming energy agrees on all supported preimages of a
compact set. The common bounds for trial attempt factors then give locally uniform
partition jets and joint continuity in the ratio and spin coordinates, P2:L1878.
-/

public section

open Set Filter MeasureTheory SigmaModel.Compact SigmaModel.Hist
open SigmaModel.HistoryTrial
open scoped Topology

namespace SigmaModel.HistoryTrialRegular

noncomputable section

open Classical

variable {X Y J : Type} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J]
  {d : StepData X Y (Site R R) J n} {f : TrialFactors d}
  {C c₀ cPath : ℝ} {Q : ℕ} (h : TrialHyp d f C Q c₀ cPath)

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem preimage_coords (γ : d.Collection) (r : State X Y n) :
    Phi (trail γ) (coords r) = coords (back (trail γ) r) := by
  have hn := coords_mem_nonzero r
  obtain ⟨hp, he⟩ := Phi_spec (trail γ) hn
  calc
    Phi (trail γ) (coords r) = coords (point (Phi (trail γ) (coords r)) hp) :=
      (eq_coords_of_units (Phi_units (trail γ) (coords_mem_units r))).symm
    _ = coords (back (trail γ) r) := by rw [he, point_coords]

private def extendedTerm {f : TrialFactors d} (F : (X ⊕ Y → Amb n) → ℝ) (θ : ℝ) (γ : d.Collection)
    (u : X ⊕ Y → Amb n) : ℝ :=
  if Good (∅ : Set d.Word) γ then
    (Real.exp (-d.b * F (Phi (trail γ) u)) * Real.exp (d.b * F u)) * QQ f θ γ u
  else 0

include h

private theorem extended_eq {K : Set (State X Y n)} {F : (X ⊕ Y → Amb n) → ℝ}
    (hK : K ⊆ d.chart) (hF : ∀ r ∈ K, F (coords r) = d.energy r)
    {O : Set (State X Y n)} (hOK : O ⊆ K)
    (hpre : ∀ θ ∈ trialRange, ∀ r ∈ O, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, lw f θ g r ≠ 0) → back (trail γ) r ∈ K)
    {θ : ℝ} (hθ : θ ∈ trialRange) {r : State X Y n} (hr : r ∈ O) (γ : d.Collection) :
    (d.trial f θ).weight ∅ r γ = extendedTerm (f := f) F θ γ (coords r) := by
  have he := weight_trial h hθ (∅ : Set d.Word) (fun _ => 1) (hK (hOK hr)) γ
  rw [mul_one] at he
  refine he.trans ?_
  unfold term extendedTerm
  split_ifs with hg
  · have hqq : QQ f θ γ (coords r) = prodW f θ γ r := by
      rw [QQ_apply _ (coords_mem_nonzero r), point_coords]
      rfl
    rw [hqq]
    by_cases hg0 : ∀ g ∈ memberList γ, lw f θ g r ≠ 0
    · rw [preimage_coords, hF r (hOK hr), hF _ (hpre θ hθ r hr γ hg.1 hg0),
        mul_one, ← Real.exp_add]
      congr 2
      ring
    · push Not at hg0
      obtain ⟨g, hgM, hz⟩ := hg0
      have hzero : prodW f θ γ r = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨g, hgM, hz⟩)
      rw [hzero, mul_zero, mul_zero]
  · rfl

private theorem extended_smooth {F : (X ⊕ Y → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {θ : ℝ} (hθ : θ ∈ trialRange) (γ : d.Collection) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extendedTerm (f := f) F θ γ) (nonzero X Y n) := by
  classical
  unfold extendedTerm
  split_ifs
  · exact ((((contDiffOn_const.mul (hF.contDiffOn.comp
      (contDiffOn_Phi h (trail γ)).1 (mapsTo_univ _ _))).exp).mul
      ((contDiffOn_const.mul hF.contDiffOn).exp)).mul (contDiffOn_QQ h hθ γ))
  · exact contDiffOn_const

private theorem extended_bound {F : (X ⊕ Y → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    JetBdd (fun p : trialRange × d.Collection => extendedTerm (f := f) F p.1.1 p.2)
      (fun _ => units X Y n) := by
  classical
  let P := trialRange × d.Collection
  let F₁ := fun u => Real.exp (-d.b * F u)
  let F₂ := fun u => Real.exp (d.b * F u)
  have hs₁ : ContDiff ℝ (⊤ : ℕ∞) F₁ := (contDiff_const.mul hF).exp
  have hs₂ : ContDiff ℝ (⊤ : ℕ∞) F₂ := (contDiff_const.mul hF).exp
  have hunit := units_sub_nonzero (X := X) (Y := Y) (n := n)
  have hf₁ : JetBdd (fun _ : Unit => F₁) (fun _ => units X Y n) :=
    jetBdd_finite isOpen_nonzero isCompact_units hunit fun _ => hs₁.contDiffOn
  have hf₂ : JetBdd (fun _ : Unit => F₂) (fun _ => units X Y n) :=
    jetBdd_finite isOpen_nonzero isCompact_units hunit fun _ => hs₂.contDiffOn
  have hΦ := (jetBdd_Phi h (Fintype.card J * d.budget)).reindex
    (fun p : P => ⟨trail p.2, length_trail p.2⟩)
  have hΦs (p : P) := contDiffOn_Phi h (trail p.2)
  have h₁ := JetBdd.comp (U := fun _ : P => nonzero X Y n) (V := fun _ => nonzero X Y n)
    (fun _ => isOpen_nonzero) (fun _ => isOpen_nonzero)
    (fun p => (hΦs p).1) (fun _ => hs₁.contDiffOn) (fun p => (hΦs p).2)
    (fun _ => hunit) (fun p u hu => Phi_units (trail p.2) hu)
    (hf₁.reindex fun _ : P => ()) hΦ
  have h₁s (p : P) := hs₁.contDiffOn.comp (hΦs p).1 (hΦs p).2
  have h₂ := JetBdd.mul (U := fun _ : P => nonzero X Y n) (fun _ => isOpen_nonzero)
    h₁s (fun _ => hs₂.contDiffOn) (fun _ => hunit) h₁ (hf₂.reindex fun _ : P => ())
  have h₃ := JetBdd.mul (U := fun _ : P => nonzero X Y n) (fun _ => isOpen_nonzero)
    (fun p => (h₁s p).mul hs₂.contDiffOn) (fun p => contDiffOn_QQ h p.1.2 p.2)
    (fun _ => hunit) h₂ (jetBdd_QQ h)
  refine jetBdd_of_cover h₃
    (jetBdd_const (E := (X ⊕ Y → Amb n)) (fun _ : Unit => (0 : ℝ)) 0
      (fun _ => by simp) (fun _ => units X Y n)) fun p => ?_
  by_cases hp : Good (∅ : Set d.Word) p.2
  · exact Or.inl ⟨p, funext fun u => by simp [extendedTerm, hp, F₁, F₂], rfl⟩
  · exact Or.inr ⟨(), funext fun u => by simp [extendedTerm, hp], rfl⟩


private theorem extended_continuous {F : (X ⊕ Y → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (γ : d.Collection)
    {u : X ⊕ Y → Amb n} (hu : u ∈ units X Y n) :
    JetCont (fun θ => extendedTerm (f := f) F θ γ) trialRange u := by
  classical
  unfold extendedTerm
  by_cases hgood : Good (∅ : Set d.Word) γ
  · simp only [ite_eq_left hgood]
    let A := fun w => Real.exp (-d.b * F (Phi (trail γ) w)) * Real.exp (d.b * F w)
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) A (nonzero X Y n) :=
      ((contDiffOn_const.mul (hF.contDiffOn.comp (contDiffOn_Phi h (trail γ)).1
        (mapsTo_univ _ _))).exp).mul ((contDiffOn_const.mul hF.contDiffOn).exp)
    exact JetCont.mul isOpen_nonzero (units_sub_nonzero hu) (fun _ _ => hs)
      (fun θ hθ => contDiffOn_QQ h hθ γ) (jetCont_const _ _ _) (jetCont_QQ h γ hu)
  · simp only [ite_eq_right hgood]
    exact jetCont_const _ _ _

private theorem extended_normalized {F : (X ⊕ Y → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {K : Set (X ⊕ Y → Amb n)} (hK : IsCompact K)
    (hKn : K ⊆ nonzero X Y n) :
    JetBdd (fun p : trialRange × d.Collection =>
      extendedTerm (f := f) F p.1.val p.2 ∘ unitDir) (fun _ => K) := by
  have hrad : JetBdd (fun _ : Unit => (unitDir : (X ⊕ Y → Amb n) → _)) (fun _ => K) :=
    jetBdd_finite isOpen_nonzero hK hKn fun _ => contDiffOn_unitDir
  exact JetBdd.comp (U := fun _ => nonzero X Y n) (V := fun _ => nonzero X Y n)
    (fun _ => isOpen_nonzero) (fun _ => isOpen_nonzero) (fun _ => contDiffOn_unitDir)
    (fun p => extended_smooth h hF p.1.2 p.2)
    (fun _ u hu => units_sub_nonzero (unitDir_mem_units hu)) (fun _ => hKn)
    (fun _ u hu => unitDir_mem_units (hKn hu))
    (extended_bound h hF) (hrad.reindex fun _ : trialRange × d.Collection => ())

private theorem extended_normalized_continuous {F : (X ⊕ Y → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (γ : d.Collection)
    {u : X ⊕ Y → Amb n} (hu : u ∈ nonzero X Y n) :
    JetCont (fun θ => extendedTerm (f := f) F θ γ ∘ unitDir) trialRange u :=
  JetCont.comp isOpen_nonzero isOpen_nonzero hu
    (fun _ _ => contDiffOn_unitDir) (fun _ hθ => extended_smooth h hF hθ γ)
    (fun _ _ _ hw => units_sub_nonzero (unitDir_mem_units hw))
    (jetCont_const _ _ _) (extended_continuous h hF γ (unitDir_mem_units hu))


/-- On a neighbourhood of any chart point the weight can be calculated with a
single globally smooth extension of the energy, simultaneously for all ratios. -/
private theorem local_extended {u : X ⊕ Y → Amb n} (hu : u ∈ amb d.chart) :
    ∃ K : Set (X ⊕ Y → Amb n), IsCompact K ∧ u ∈ interior K ∧ K ⊆ amb d.chart ∧
      ∃ F : (X ⊕ Y → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
        ∀ θ ∈ trialRange, ∀ w ∈ K, ∀ γ : d.Collection,
          lift (fun r => (d.trial f θ).weight ∅ r γ) w =
            extendedTerm (f := f) F θ γ (unitDir w) := by
  have hd := base_props h
  obtain ⟨hun, huc⟩ := mem_amb.mp hu
  obtain ⟨L, hL, hLr, hLc⟩ := exists_compact_subset hd.domains.1 huc
  obtain ⟨L', hL', hL'c, hsub, hback⟩ :=
    compact_back h (Fintype.card J * d.budget) L hL hLc
  have hD : IsOpen (amb d.chart) := isOpen_amb hd.domains.1
  have hsub' : coords '' L' ⊆ amb d.chart := by
    rintro _ ⟨r, hr, rfl⟩
    exact coords_mem_amb (hL'c hr)
  obtain ⟨F, hF, hFE⟩ := PinPatch.smooth_extension_on_compact (coords '' L') (amb d.chart)
    (hL'.image continuous_coords) hD hsub' (lift d.energy) hd.energy.2
  have hFr (r : State X Y n) (hr : r ∈ L') : F (coords r) = d.energy r :=
    ((hFE _ (mem_image_of_mem _ hr)).eq_of_nhds).trans (lift_coords _ _)
  have hO : IsOpen (amb (interior L)) := isOpen_amb isOpen_interior
  have hOu : u ∈ amb (interior L) := mem_amb.mpr ⟨hun, hLr⟩
  obtain ⟨K, hK, huK, hKO⟩ := exists_compact_subset hO hOu
  have hKc : K ⊆ amb d.chart := fun w hw => by
    obtain ⟨hwn, hwL⟩ := mem_amb.mp (hKO hw)
    exact mem_amb.mpr ⟨hwn, hLc (interior_subset hwL)⟩
  refine ⟨K, hK, huK, hKc, F, hF, fun θ hθ w hw γ => ?_⟩
  obtain ⟨hwn, hwL⟩ := mem_amb.mp (hKO hw)
  rw [lift_apply _ hwn, ← coords_point _ hwn]
  exact extended_eq h hL'c hFr (interior_subset.trans hsub)
    (fun θ hθ r hr γ hγ hpos => hback θ hθ r (interior_subset hr) (trail γ) (length_trail γ)
      (positive_trail h hθ hγ hpos)) hθ hwL γ

/-- Local smoothness of the trial partition, uniform bounds on its spin derivatives,
and continuity of each derivative in the ratio at the centre of the neighbourhood. -/
theorem trial_partition_local (hn : 3 ≤ n) (hR : 3 ≤ R)
    {u : X ⊕ Y → Amb n} (hu : u ∈ amb d.chart) (j : ℕ) :
    ∃ U : Set (X ⊕ Y → Amb n), IsOpen U ∧ u ∈ U ∧ U ⊆ amb d.chart ∧
      (∀ θ ∈ trialRange, ContDiffOn ℝ j (lift ((d.trial f θ).Z ∅)) U) ∧
      (∃ B : ℝ, ∀ θ ∈ trialRange, ∀ w ∈ U,
        ‖iteratedFDeriv ℝ j (lift ((d.trial f θ).Z ∅)) w‖ ≤ B) ∧
      ContinuousOn (fun θ => iteratedFDeriv ℝ j (lift ((d.trial f θ).Z ∅)) u) trialRange := by
  obtain ⟨K, hK, huK, hKc, F, hF, hext⟩ := local_extended h hu
  let U := interior K
  let μ : Measure d.Collection := collectionReference (rules := d.rules) (budget := d.budget) d.cap
  let H (θ : ℝ) (w : X ⊕ Y → Amb n) (γ : d.Collection) :=
    extendedTerm (f := f) F θ γ (unitDir w)
  have hU : IsOpen U := isOpen_interior
  have hUK : U ⊆ K := interior_subset
  have hUc : U ⊆ amb d.chart := hUK.trans hKc
  have hUn : U ⊆ nonzero X Y n := hUc.trans (amb_sub_nonzero d.chart)
  have hKn : K ⊆ nonzero X Y n := hKc.trans (amb_sub_nonzero d.chart)
  have hfacts (θ : ℝ) (hθ : θ ∈ trialRange) :=
    HistoryNormalisation.proof n hn C Q c₀ cPath (base_props h).positive.1
      (base_props h).positive.2.2.1 (base_props h).positive.2.2.2 R hR X Y J
      (d.trial f θ) (h.1 θ hθ).1 (h.1 θ hθ).2 ∅ MeasurableSet.empty
  have hμ : IsFiniteMeasure μ :=
    Eq.mp (congrArg (fun ν : Measure d.Collection => IsFiniteMeasure ν)
      (reference_trial d f 1 ∅)) (hfacts 1 (one_mem h)).1
  have hmeas (θ : ℝ) (hθ : θ ∈ trialRange) (w : X ⊕ Y → Amb n) (hw : w ∈ U) :
      AEStronglyMeasurable (H θ w) μ := by
    have hM : Measurable (fun γ : d.Collection =>
        (d.trial f θ).weight ∅ (point w (hUn hw)) γ) :=
      (hfacts θ hθ).2.2.1.comp (measurable_const.prodMk measurable_id)
    have hme : Measurable (H θ w) := by
      convert hM using 1
      funext γ
      exact (hext θ hθ w (hUK hw) γ).symm.trans (lift_apply _ (hUn hw))
    exact hme.aestronglyMeasurable
  have hs (θ : ℝ) (hθ : θ ∈ trialRange) (γ : d.Collection) :
      ContDiffOn ℝ j (fun w => H θ w γ) U :=
    (((extended_smooth h hF hθ γ).comp contDiffOn_unitDir
      (fun _ hw => units_sub_nonzero (unitDir_mem_units hw))).mono hUn).of_le (by simp)
  obtain ⟨B, -, hB⟩ := (extended_normalized h hF hK hKn).upTo j
  have hb (θ : ℝ) (hθ : θ ∈ trialRange) (γ : d.Collection) (w : X ⊕ Y → Amb n)
      (hw : w ∈ U) (k : ℕ) (hk : k ≤ j) :
      ‖iteratedFDeriv ℝ k (fun z => H θ z γ) w‖ ≤ B :=
    hB k hk (⟨θ, hθ⟩, γ) w (hUK hw)
  have heq (θ : ℝ) (hθ : θ ∈ trialRange) :
      EqOn (lift ((d.trial f θ).Z ∅)) (fun w => ∫ γ, H θ w γ ∂μ) U := by
    intro w hw
    rw [lift_apply _ (hUn hw)]
    let Fw (γ : d.Collection) := (d.trial f θ).weight ∅ (point w (hUn hw)) γ
    calc
      (d.trial f θ).Z ∅ (point w (hUn hw)) =
          ∫ γ, Fw γ ∂((d.trial f θ).weights ∅).reference := rfl
      _ = ∫ γ, Fw γ ∂μ :=
        congrArg (fun ν : Measure d.Collection => ∫ γ, Fw γ ∂ν) (reference_trial d f θ ∅)
      _ = ∫ γ, H θ w γ ∂μ := integral_congr_ae (ae_of_all _ fun γ =>
        (lift_apply _ (hUn hw)).symm.trans (hext θ hθ w (hUK hw) γ))
  have heqJet (θ : ℝ) (hθ : θ ∈ trialRange) (w : X ⊕ Y → Amb n) (hw : w ∈ U) :
      iteratedFDeriv ℝ j (lift ((d.trial f θ).Z ∅)) w =
        iteratedFDeriv ℝ j (fun v => ∫ γ, H θ v γ ∂μ) w := by
    have he : lift ((d.trial f θ).Z ∅) =ᶠ[𝓝 w] (fun v => ∫ γ, H θ v γ ∂μ) := by
      filter_upwards [hU.mem_nhds hw] with v hv
      exact heq θ hθ hv
    exact (he.iteratedFDeriv ℝ j).eq_of_nhds
  have hi (θ : ℝ) (hθ : θ ∈ trialRange) :=
    Bg.ParametricIntegralJet.proof μ j U (H θ) (fun _ => B) hU (integrable_const B)
      (Bg.IteratedFDerivMeasurable.proof μ j U (H θ) hU (hmeas θ hθ)
        (ae_of_all _ (hs θ hθ)))
      (ae_of_all _ fun γ => ⟨hs θ hθ γ, fun w hw k hk => hb θ hθ γ w hw k hk⟩)
  refine ⟨U, hU, huK, hUc, fun θ hθ => (hi θ hθ).1.congr (heq θ hθ),
    ⟨∫ _ : d.Collection, B ∂μ, fun θ hθ w hw => ?_⟩, ?_⟩
  · rw [heqJet θ hθ w hw, (((hi θ hθ).2 w hw).1 j le_rfl).2]
    exact norm_integral_le_of_norm_le (integrable_const B)
      (ae_of_all _ fun γ => hb θ hθ γ w hw j le_rfl)
  · exact (continuousOn_iterated_integral hU huK j (B := B)
      (fun θ hθ => ae_of_all _ fun γ => ⟨hs θ hθ γ, hb θ hθ γ⟩)
      hmeas (ae_of_all _ fun γ => extended_normalized_continuous h hF γ (hUn huK) j)
      ).congr fun θ hθ => heqJet θ hθ u huK


/-- The trial partition has jointly continuous derivatives on the full history chart. -/
theorem trial_partition_joint (hn : 3 ≤ n) (hR : 3 ≤ R) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ((X ⊕ Y) → Amb n) =>
      iteratedFDeriv ℝ j (lift ((d.trial f p.1).Z ∅)) p.2)
      (trialRange ×ˢ amb d.chart) := by
  have hD : IsOpen (amb d.chart) := isOpen_amb (base_props h).domains.1
  have hS (θ : ℝ) (hθ : θ ∈ trialRange) :
      ContDiffOn ℝ (⊤ : ℕ∞) (lift ((d.trial f θ).Z ∅)) (amb d.chart) := by
    refine contDiffOn_infty.mpr fun k u hu => ?_
    obtain ⟨U, hU, huU, _, hs, _, _⟩ := trial_partition_local h hn hR hu k
    exact ((hs θ hθ).contDiffAt (hU.mem_nhds huU)).contDiffWithinAt
  refine continuousOn_joint_jet hD hS j (fun u hu => ?_) (fun u hu => ?_)
  · obtain ⟨_, _, _, _, _, _, hc⟩ := trial_partition_local h hn hR hu j
    exact hc
  · obtain ⟨U, hU, huU, _, _, hb, _⟩ := trial_partition_local h hn hR hu (j + 1)
    exact ⟨U, hU, huU, hb⟩

end

end SigmaModel.HistoryTrialRegular
