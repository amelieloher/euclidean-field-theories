module

public import SigmaModel.Statements.Hist.Symmetry
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-! # HistorySymmetry: the area law and inverse Jacobians (P2:L1839–1845, L1864). -/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySymmetry

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (s : StepSymmetry d)

def stateEquiv : State X Y n ≃ᵐ State X Y n :=
  (MeasurableEquiv.piCongrLeft (fun _ : X => Sph n) s.fine).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : Y => Sph n) s.observation)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
@[simp] theorem stateEquiv_apply (r : State X Y n) : stateEquiv s r = s.act d r := by
  change ((MeasurableEquiv.piCongrLeft (fun _ : X => Sph n) s.fine) r.1,
    (MeasurableEquiv.piCongrLeft (fun _ : Y => Sph n) s.observation) r.2) = _
  apply Prod.ext
  · funext x
    obtain ⟨x, rfl⟩ := s.fine.surjective x
    change (MeasurableEquiv.piCongrLeft (fun _ : X => Sph n) s.fine) r.1 (s.fine x) =
      r.1 (s.fine.symm (s.fine x))
    simp [MeasurableEquiv.piCongrLeft_apply_apply]
  · funext y
    obtain ⟨y, rfl⟩ := s.observation.surjective y
    change (MeasurableEquiv.piCongrLeft (fun _ : Y => Sph n) s.observation)
      r.2 (s.observation y) = r.2 (s.observation.symm (s.observation y))
    simp [MeasurableEquiv.piCongrLeft_apply_apply]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_act : Continuous (s.act d) := by
  exact (continuous_pi fun x => (continuous_apply (s.fine.symm x)).comp continuous_fst).prodMk
    (continuous_pi fun y => (continuous_apply (s.observation.symm y)).comp continuous_snd)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem area_preserving (hn : 0 < n) : MeasurePreserving (stateEquiv s) d.area d.area := by
  have := isProbabilityMeasure_sphUnif hn
  unfold StepData.area
  change MeasurePreserving _ ((Measure.pi _).prod (Measure.pi _))
    ((Measure.pi _).prod (Measure.pi _))
  exact (measurePreserving_piCongrLeft (fun _ => sphUnif n) s.fine).prod
    (measurePreserving_piCongrLeft (fun _ => sphUnif n) s.observation)

omit [DecidableEq X] [DecidableEq Y] in
theorem continuous_of_smoothOn_univ {f : State X Y n → ℝ}
    (hf : Hist.SmoothOn f Set.univ) : Continuous f := by
  let A : State X Y n → (X ⊕ Y → Amb n) := fun r z => (joinState r z : Amb n)
  have hA : Continuous A := by
    apply continuous_pi
    rintro (x | y)
    · exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    · exact continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
  have hn (r : State X Y n) (z : X ⊕ Y) : A r z ≠ 0 := by
    have h : ‖(joinState r z : Amb n)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (joinState r z).property
    exact norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  have hmem (r : State X Y n) : A r ∈ ambientChart (splitState ⁻¹' (Set.univ : Set _)) :=
    ⟨hn r, Set.mem_univ _⟩
  have h := hf.continuousOn.comp_continuous hA hmem
  apply h.congr
  intro r
  change normalizedExtension (f ∘ splitState) (fun z => (joinState r z : Amb n)) = f r
  rw [CompactLocalCentres.normalizedExtension_coe]
  cases r
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem inverse_act (hs : s.Valid d) (j : J) (m : (d.rules j).Mark) (r : State X Y n) :
    ((d.rules (s.label j)).map (s.mark j m)).symm (s.act d r) =
      s.act d (((d.rules j).map m).symm r) := by
  apply ((d.rules (s.label j)).map (s.mark j m)).injective
  rw [Equiv.apply_symm_apply, (hs.2.2.2.2.2.2.2.2 j _).2 m |>.2, Equiv.apply_symm_apply]

theorem inverseJac_act {C c₀ cPath : ℝ} {P : ℕ} (hn : 0 < n)
    (hp : RuleProperties d C P c₀ cPath) (hm : RuleSmooth d C P) (hs : s.Valid d)
    (j : J) (m : (d.rules j).Mark) (r : State X Y n) :
    d.invJac (s.label j) (s.mark j m) (s.act d r) = d.invJac j m r := by
  let T := stateEquiv s
  let F := (d.rules j).map m
  let G := (d.rules (s.label j)).map (s.mark j m)
  let f := d.invJac j m
  let g := d.invJac (s.label j) (s.mark j m)
  have hT : MeasurePreserving T d.area d.area := area_preserving s hn
  have hF : Measurable F :=
    (hp.normalized j).2.2.2.2.1.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G :=
    (hp.normalized (s.label j)).2.2.2.2.1.comp (measurable_const.prodMk measurable_id)
  have hmap : T ∘ F = G ∘ T := by
    funext z
    simpa only [T, F, G, Function.comp_apply, stateEquiv_apply] using
      ((hs.2.2.2.2.2.2.2.2 j z).2 m).2.symm
  have hg : Measurable (ENNReal.ofReal ∘ g) :=
    (hp.jacobian (s.label j) (s.mark j m)).1.ennreal_ofReal
  have hden : d.area.withDensity (ENNReal.ofReal ∘ f) =
      d.area.withDensity ((ENNReal.ofReal ∘ g) ∘ T) := by
    apply T.map_measurableEquiv_injective
    rw [Bg.LawTower.map_withDensity_comp hT hg]
    have hfd : d.area.map F = d.area.withDensity (ENNReal.ofReal ∘ f) :=
      (hp.jacobian j m).2.1
    rw [← hfd, Measure.map_map T.measurable hF, hmap, ← Measure.map_map hG T.measurable,
      hT.map_eq]
    exact (hp.jacobian (s.label j) (s.mark j m)).2.1
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif X n) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : X => sphUnif n))
  have : IsProbabilityMeasure (productUnif Y n) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Y => sphUnif n))
  have : IsProbabilityMeasure d.area := inferInstanceAs
    (IsProbabilityMeasure ((productUnif X n).prod (productUnif Y n)))
  have : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have : (productUnif X n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have : (productUnif Y n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have : d.area.IsOpenPosMeasure := inferInstanceAs
    (((productUnif X n).prod (productUnif Y n)).IsOpenPosMeasure)
  have hae := (withDensity_eq_iff_of_sigmaFinite (hp.jacobian j m).1.ennreal_ofReal.aemeasurable
    (hg.comp T.measurable).aemeasurable).mp hden
  have he : f =ᵐ[d.area] g ∘ T := by
    filter_upwards [hae] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff ((hp.jacobian j m).2.2 z).1.le
      ((hp.jacobian (s.label j) (s.mark j m)).2.2 (T z)).1.le).mp hz
  have hfc := continuous_of_smoothOn_univ (hm.factors j m).2.2
  have hgc := continuous_of_smoothOn_univ (hm.factors (s.label j) (s.mark j m)).2.2
  have hTc : Continuous T := by
    have heq : (T : State X Y n → State X Y n) = s.act d :=
      funext (stateEquiv_apply s)
    exact heq.symm ▸ continuous_act s
  simpa only [Function.comp_apply, T, stateEquiv_apply] using
    (congrFun (Measure.eq_of_ae_eq he hfc (hgc.comp hTc)) r).symm

end

end SigmaModel.HistorySymmetry

