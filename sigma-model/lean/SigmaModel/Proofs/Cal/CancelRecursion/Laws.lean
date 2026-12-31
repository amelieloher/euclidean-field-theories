module

public import SigmaModel.Proofs.Cal.CancelRecursion.Level
public import SigmaModel.Statements.Cal.Pinned

/-!
# The residual and pinned laws as weighted averages, for `CalCancelRecursion`
The integrals of `Recursive` (P2:L4898–4922) against `Cal.residual` and `Cal.pinned`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.CalCancelRecursion

open Compact Hist CompactMinimumTools HistoryRegularIntegral Cal

variable {g : Grid} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem isProb {A : RegularData g n} (h : Good A) :
    IsProbabilityMeasure (productUnif g.X n) := by
  have := isProbabilityMeasure_sphUnif h.n_pos
  unfold productUnif
  infer_instance

private theorem meas_dens {A : RegularData g n} {V : Config g.Y n}
    (hV : V ∈ chart A.ρ) : Measurable (dens A V) := by
  have h := (wt_cont (A := A) Finset.univ hV).measurable
  have he : wt A Finset.univ V = dens A V := by
    funext q
    rw [wt, merge_univ]
  rwa [he] at h

/-- The integral against the unpinned residual law. -/
theorem integral_residual {A : RegularData g n} (h : Good A) {V : Config g.Y n}
    (hV : V ∈ chart A.ρ) (G : Config g.X n → F) :
    ∫ q, G q ∂(g.conditionalFine A.φ A.t A.b A.U A.S A.Z V) = avg A Finset.univ V G := by
  have := isProb h
  have hchart : MeasurableSet (chart A.t.τ : Set (Config g.X n)) :=
    (isOpen_chart A.t.τ).measurableSet
  set Z := g.regularFactor A.φ A.t A.b A.U A.S A.Z V with hZdef
  have hmass : mass A Finset.univ V = Z := by
    rw [hZdef, Grid.regularFactor, ← integral_indicator hchart]
    unfold mass wt
    simp only [merge_univ]
    rfl
  have hZ : 0 < Z := hmass ▸ mass_pos h Finset.univ hV
  have hlaw : g.conditionalFine A.φ A.t A.b A.U A.S A.Z V =
      (productUnif g.X n).withDensity fun q => ENNReal.ofReal (dens A V q / Z) := by
    unfold Grid.conditionalFine
    rw [← withDensity_indicator hchart]
    congr 1
    funext q
    unfold dens
    by_cases hq : q ∈ chart A.t.τ
    · simp only [indicator_of_mem hq, ← hZdef]
    · simp [hq]
  rw [hlaw, integral_withDensity_eq_integral_toReal_smul
    ((meas_dens hV).div_const Z).ennreal_ofReal
    (ae_of_all _ fun q => ENNReal.ofReal_lt_top)]
  unfold avg
  rw [hmass, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [wt, merge_univ]
  rw [ENNReal.toReal_ofReal (div_nonneg (dens_nonneg h V q) hZ.le), smul_smul,
    div_eq_inv_mul]

/-- The free coordinates of a product field have the product law. -/
private theorem integral_restrict {A : RegularData g n} (h : Good A) (S : Finset g.X)
    (f : Config S n → F) (hf : StronglyMeasurable f) :
    ∫ u, f u ∂productUnif S n = ∫ q, f (fun x => q x.val) ∂productUnif g.X n := by
  have := isProbabilityMeasure_sphUnif h.n_pos
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : g.X => sphUnif n)
    (fun x => x ∈ S)
  have h2 := measurePreserving_fst.comp h1
  have h3 : (productUnif g.X n).map (fun q (x : S) => q x.val) = productUnif S n := by
    refine h2.map_eq.trans ?_
    unfold productUnif
    congr
    exact Subsingleton.elim _ _
  have hm : Measurable fun q : Config g.X n => fun x : S => q x.val :=
    Measurable.of_eval fun x => measurable_pi_apply _
  rw [← h3, integral_map hm.aemeasurable hf.aestronglyMeasurable]

/-- The integral against the pinned residual law with the fixed spins at the centres. -/
theorem integral_pinned {A : RegularData g n} (h : Good A) (B : Finset g.Y)
    {V : Config g.Y n} (hV : V ∈ chart A.ρ) {G : Config g.X n → F} (hG : StronglyMeasurable G) :
    ∫ q, G q ∂(pinnedLaw B A.φ A.t A.b A.U A.S A.Z V fun x => A.S V x.val) =
      avg A B V G := by
  have := isProb h
  set a : Config (fixedSites g B) n := fun x => A.S V x.val with ha
  set w := pinnedWeight B A.φ A.t A.b A.U A.S A.Z V a with hwdef
  have hfill : Measurable fun u : Config (freeSites g B) n => pinnedFill B u a := by
    refine Measurable.of_eval fun x => ?_
    unfold pinnedFill
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hmerge : ∀ q : Config g.X n, pinnedFill B (fun x => q x.val) a = merge A B V q := by
    intro q
    funext x
    by_cases hx : g.index x ∈ B
    · have : x ∈ freeSites g B := by simpa [freeSites] using hx
      simp [pinnedFill, merge, hx, this]
    · have : x ∉ freeSites g B := by simpa [freeSites] using hx
      simp [pinnedFill, merge, hx, this, ha]
  have hfixed : ∀ (q : Config g.X n) x, x ∉ freeSites g B →
      A.t.ξ (residualChord (merge A B V q) (A.S V) x) = 1 := by
    intro q x hx
    have hx' : g.index x ∉ B := by simpa [freeSites] using hx
    have h0 : residualChord (merge A B V q) (A.S V) x = 0 := by
      simp [residualChord, merge, hx']
    rw [h0, xi_zero A.valid]
  have hw : ∀ q : Config g.X n, w (fun x => q x.val) = wt A B V q := by
    intro q
    have hprod : ∏ x ∈ freeSites g B, A.t.ξ (residualChord (merge A B V q) (A.S V) x) =
        ∏ x, A.t.ξ (residualChord (merge A B V q) (A.S V) x) :=
      Finset.prod_subset (Finset.subset_univ _) fun x _ hx => hfixed q x hx
    simp only [hwdef, pinnedWeight, wt, dens]
    by_cases hq : merge A B V q ∈ chart A.t.τ
    · have hq' : pinnedFill B (fun x => q x.val) a ∈ chart A.t.τ := by rwa [hmerge]
      rw [ite_eq_left hq', indicator_of_mem hq]
      simp only [hmerge, hprod]
      rfl
    · have hq' : pinnedFill B (fun x => q x.val) a ∉ chart A.t.τ := by rwa [hmerge]
      rw [ite_eq_right hq', indicator_of_notMem hq]
  have hwm : Measurable w := by
    have he : w = fun u => dens A V (pinnedFill B u a) := by
      funext u
      have hprod : ∏ x ∈ freeSites g B, A.t.ξ (residualChord (pinnedFill B u a) (A.S V) x) =
          ∏ x, A.t.ξ (residualChord (pinnedFill B u a) (A.S V) x) := by
        refine Finset.prod_subset (Finset.subset_univ _) fun x _ hx => ?_
        have h0 : residualChord (pinnedFill B u a) (A.S V) x = 0 := by
          simp [residualChord, pinnedFill, hx, ha]
        rw [h0, xi_zero A.valid]
      simp only [hwdef, pinnedWeight, dens]
      by_cases hq : pinnedFill B u a ∈ chart A.t.τ
      · rw [ite_eq_left hq, indicator_of_mem hq, hprod]
        rfl
      · rw [ite_eq_right hq, indicator_of_notMem hq]
    rw [he]
    exact (meas_dens hV).comp hfill
  have hw0 : ∀ u, 0 ≤ w u := by
    intro u
    simp only [hwdef, pinnedWeight]
    split
    · next hq =>
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (h.Z_pos _ _ hq).le)
        (Finset.prod_nonneg fun _ _ => xi_nonneg _ _)
    · exact le_rfl
  have hmass : ∫ u, w u ∂productUnif (freeSites g B) n = mass A B V := by
    rw [integral_restrict h _ w hwm.stronglyMeasurable]
    simp only [hw, mass]
  have hpos : 0 < mass A B V := mass_pos h B hV
  have hint : Integrable w (productUnif (freeSites g B) n) := by
    by_contra hc
    rw [integral_undef hc] at hmass
    exact hpos.ne hmass
  have htotal : ((productUnif (freeSites g B) n).withDensity fun u =>
      ENNReal.ofReal (w u)) univ = ENNReal.ofReal (mass A B V) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hw0), hmass]
  unfold pinnedLaw
  rw [← hwdef, integral_map hfill.aemeasurable hG.aestronglyMeasurable, SigmaModel.normalize,
    integral_smul_measure, htotal, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
    integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal
      (ae_of_all _ fun q => ENNReal.ofReal_lt_top)]
  unfold avg
  congr 1
  have hsm : StronglyMeasurable fun u => w u • G (pinnedFill B u a) :=
    hwm.stronglyMeasurable.smul (hG.comp_measurable hfill)
  simp only [ENNReal.toReal_ofReal (hw0 _)]
  rw [integral_restrict h _ _ hsm]
  simp only [hw, hmerge]

end SigmaModel.CalCancelRecursion
