module

import KPZ.Proofs.Sec11.LimitExistence.Tightness
public import KPZ.Statements.Sec11.LimitSteps
import KPZ.Proofs.Sec11.LimitIndependence.Law
import KPZ.Proofs.Sec11.LimitIndependence.FiniteFamilies
import KPZ.Proofs.Sec11.LimitIndependence.RegionalSlices
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series

/-! Theorem 11.1(ii), Step 4 of the proof. The finite observation laws
give independence on cylinder events and hence on the restriction sigma fields. -/

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped Topology

namespace KPZ.Foundations

private abbrev KernelObservation (I : Set ℝ) :=
  {st : OrderedTimes // st.1.1 ∈ I ∧ st.1.2 ∈ I} × (Plane × Plane)

private abbrev KernelObservation.times {I : Set ℝ} (j : KernelObservation I) : OrderedTimes :=
  j.1.1

private theorem comap_continuousMap_eq {Ω X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] (g : Ω → C(X, ℝ)) :
    MeasurableSpace.comap g inferInstance =
      ⨆ x, MeasurableSpace.comap (fun ω => g ω x) inferInstance := by
  change (borel C(X, ℝ)).comap g = _
  rw [ContinuousMap.borel_eq_iSup_comap_eval]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  rfl

private theorem landscapeSigma_observations {Ω : Type} (L : Ω → Landscape) (I : Set ℝ) :
    landscapeSigma L I = ⨆ j : KernelObservation I,
      MeasurableSpace.comap (fun ω => kernelSlice (L ω) j.1.1 j.2) inferInstance := by
  simp only [landscapeSigma, comap_continuousMap_eq, iSup_prod]

private theorem slab_subset_scaled_interior {T : ℝ} (hT : 0 < T)
    {I : Set ℝ} (hI : OrdConnected I) (j : KernelObservation I) :
    Icc (T * j.times.1.1 + 1) (T * j.times.1.2 - 1) ⊆
      (fun x => T * x) '' interior I := by
  intro u hu
  refine ⟨u / T, ?_, mul_div_cancel₀ _ hT.ne'⟩
  apply (interior_maximal (Ioo_subset_Icc_self.trans (hI.out j.1.2.1 j.1.2.2)) isOpen_Ioo)
  exact ⟨(lt_div_iff₀ hT).2 (by linarith [hu.1]),
    (div_lt_iff₀ hT).2 (by linarith [hu.2])⟩

private theorem scaled_interiors_iIndep {Cw : ℝ} (B : KernelScale Cw) (hT : 0 < B.T)
    {n : ℕ} (I : Fin n → Set ℝ)
    (hI : Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j)))) :
    iIndep (fun i => noiseSigma B.ξ (((fun x => B.T * x) '' interior (I i)) ×ˢ univ)) B.P := by
  apply noiseIndependence B.side B.Ω B.P B.ξ B.white.toIsWhiteNoise
  intro i j hij
  have hd : Disjoint ((fun x => B.T * x) '' interior (I i))
      ((fun x => B.T * x) '' interior (I j)) := by
    rw [Set.disjoint_left]
    rintro u ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hab : b = a := mul_left_cancel₀ hT.ne' he
    exact Set.disjoint_left.mp (hI hij) ha (hab ▸ hb)
  have he : (((fun x => B.T * x) '' interior (I i)) ×ˢ (univ : Set Plane)) ∩
      (((fun x => B.T * x) '' interior (I j)) ×ˢ univ) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    exact fun _ hp => Set.disjoint_left.mp hd hp.1.1 hp.2.1
  rw [he, measure_empty]

private theorem interval_independence {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) {n : ℕ} (I : Fin n → Set ℝ)
    (hI : ∀ i, OrdConnected (I i))
    (hdisj : Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j)))) :
    iIndep (fun i => landscapeSigma (fun ω => (Z ω).1) (I i)) P := by
  classical
  simp only [landscapeSigma_observations]
  apply iIndep_iSup_of_finset_cylinders
  · intro i j
    exact measurable_iff_comap_le.mp ((continuous_eval_const (j.1.1, j.2)).measurable.comp
      hS.2.1.fst)
  intro A
  let J := (i : Fin n) × A i
  let e := Fintype.equivFin J
  let times (j : Fin (Fintype.card J)) : OrderedTimes := (e.symm j).2.1.times
  let project (w : (Fin (Fintype.card J) → KernelSlice) × (Fin 0 → Height))
      (i : Fin n) (j : A i) : ℝ :=
    w.1 (e ⟨i, j⟩) j.1.2
  have hc : Continuous project := continuous_pi fun i => continuous_pi fun j =>
    (continuous_eval_const j.1.2).comp ((continuous_apply (e ⟨i, j⟩)).comp continuous_fst)
  have hlim := (hS.2.2 _ 0 times Fin.elim0).continuous_comp hc
  have ht (i : Fin n) (j : A i) : times (e ⟨i, j⟩) = j.1.times :=
    congrArg (fun q : J => q.2.1.times) (e.symm_apply_apply ⟨i, j⟩)
  simp only [Function.comp_def, project, ht] at hlim
  have hpre : ∀ᶠ k in atTop, iIndepFun (fun (i : Fin n) (ω : (S k).Ω) (j : A i) =>
      (S k).toKernelScale.continuousSlice η j.1.times ω j.1.2) (S k).P := by
    have hg : ∀ᶠ k in atTop, ∀ i, ∀ j : A i,
        2 ≤ (S k).T * (j.1.times.1.2 - j.1.times.1.1) :=
      eventually_all.2 fun i => eventually_all.2 fun j =>
        LimitExistenceProof.eventually_kernel_guard hS.1 j.1.times
    filter_upwards [hg, hS.1.1.eventually_ge_atTop 1] with k hk hT
    let B := (S k).toKernelScale
    have hpos : 0 < B.T := zero_lt_one.trans_le hT
    have hind := scaled_interiors_iIndep B hpos I hdisj
    choose g hgm hge using fun i (j : A i) =>
      fixedTimes_regional_kernelSlice η B j.1.times (hk i j) j.1.2
    have hmeas (i : Fin n) : Measurable[
        noiseSigma B.ξ (((fun x => B.T * x) '' interior (I i)) ×ˢ univ)]
        (fun ω j => g i j ω) := by
      let : MeasurableSpace B.Ω :=
        noiseSigma B.ξ (((fun x => B.T * x) '' interior (I i)) ×ˢ univ)
      exact measurable_pi_iff.2 fun j => (hgm i j).mono (Regional.noiseSigma_mono
        (prod_mono (slab_subset_scaled_interior hpos (hI i) j.1) Subset.rfl)) le_rfl
    have hind' : iIndepFun (fun i ω j => g i j ω) B.P :=
      iIndep_of_iIndep_of_le hind fun i => measurable_iff_comap_le.mp (hmeas i)
    exact (iIndepFun_congr (fun i =>
      (eventually_all.2 (hge i)).mono fun _ he => funext he)).2 hind'
  simpa only [MeasurableSpace.comap_process_pi] using
    (iIndepFun_of_tendstoInDistribution_finite hlim hpre).iIndep

private theorem future_independence {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) (s : ℝ) :
    Indep (landscapeSigma (fun ω => (Z ω).1) (Ici s))
      (MeasurableSpace.comap (fun ω => limitShape (Z ω).2 s) inferInstance) P := by
  classical
  rw [landscapeSigma_observations, comap_continuousMap_eq]
  apply indep_iSup_of_finset_cylinders
  · intro j
    exact measurable_iff_comap_le.mp ((continuous_eval_const (j.1.1, j.2)).measurable.comp
      hS.2.1.fst)
  · intro x
    exact measurable_iff_comap_le.mp
      (((continuous_eval_const (s, x)).measurable.sub (continuous_eval_const (s, 0)).measurable).comp
        hS.2.1.snd)
  intro A D
  let times (j : Fin A.card) : OrderedTimes := (A.equivFin.symm j).1.times
  let project (w : (Fin A.card → KernelSlice) × (Fin 1 → Height)) :
      (A → ℝ) × (D → ℝ) :=
    (fun j => w.1 (A.equivFin j) j.1.2, fun x => w.2 0 x.1 - w.2 0 0)
  have hK : Continuous (fun w : (Fin A.card → KernelSlice) × (Fin 1 → Height) => w.1) :=
    continuous_fst
  have hH := (continuous_apply (0 : Fin 1)).comp
    (continuous_snd : Continuous (Prod.snd : ((Fin A.card → KernelSlice) × (Fin 1 → Height)) → _))
  have hc : Continuous project := by
    unfold project
    exact (continuous_pi fun j : A => (continuous_eval_const j.1.2).comp
      ((continuous_apply (A.equivFin j)).comp hK)).prodMk
      (continuous_pi fun x : D => ((continuous_eval_const x.1).comp hH).sub
        ((continuous_eval_const 0).comp hH))
  have hlim := (hS.2.2 _ 1 times (fun _ => s)).continuous_comp hc
  have ht (j : A) : times (A.equivFin j) = j.1.times :=
    congrArg (fun q : A => q.1.times) (A.equivFin.symm_apply_apply j)
  simp only [Function.comp_def, project, ht] at hlim
  have hpre : ∀ᶠ k in atTop, IndepFun
      (fun (ω : (S k).Ω) (j : A) => (S k).toKernelScale.continuousSlice η j.1.times ω j.1.2)
      (fun (ω : (S k).Ω) (x : D) => (S k).heightSlice s ω x.1 - (S k).heightSlice s ω 0)
      (S k).P := by
    have hg : ∀ᶠ k in atTop, ∀ j : A, 2 ≤ (S k).T * (j.1.times.1.2 - j.1.times.1.1) :=
      eventually_all.2 fun j => LimitExistenceProof.eventually_kernel_guard hS.1 j.1.times
    filter_upwards [hg, hS.1.1.eventually_ge_atTop 1] with k hk hT
    let B := (S k).toKernelScale
    have hpos : 0 < B.T := zero_lt_one.trans_le hT
    have hind := (Pullback.time_indep B.white.toIsWhiteNoise (B.T * s)).symm
    choose g hgm hge using fun j : A =>
      fixedTimes_regional_kernelSlice η B j.1.times (hk j) j.1.2
    choose f hfm hfe using fun x : D => fixedTimes_regional_heightShape (S k) s x.1
    have hgm' : Measurable[noiseSigma B.ξ (Ici (B.T * s) ×ˢ univ)] (fun ω j => g j ω) := by
      let : MeasurableSpace B.Ω := noiseSigma B.ξ (Ici (B.T * s) ×ˢ univ)
      refine measurable_pi_iff.2 fun j => (hgm j).mono (Regional.noiseSigma_mono
        (prod_mono ?_ Subset.rfl)) le_rfl
      intro u hu
      exact (mul_le_mul_of_nonneg_left j.1.1.2.1 hpos.le).trans (by linarith [hu.1])
    have hfm' : Measurable[noiseSigma B.ξ (Iic (B.T * s) ×ˢ univ)] (fun ω x => f x ω) := by
      let : MeasurableSpace B.Ω := noiseSigma B.ξ (Iic (B.T * s) ×ˢ univ)
      exact measurable_pi_iff.2 hfm
    have hind' : IndepFun (fun ω j => g j ω) (fun ω x => f x ω) B.P :=
      indep_of_indep_of_le hind (measurable_iff_comap_le.mp hgm') (measurable_iff_comap_le.mp hfm')
    exact hind'.congr ((eventually_all.2 hge).mono fun _ he => (funext he).symm)
      ((eventually_all.2 hfe).mono fun _ he => (funext he).symm)
  have hi := indepFun_of_tendstoInDistribution_pair hlim hpre
  rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi] at hi
  exact hi

/-- The limit has independent restrictions to disjoint time interiors, and its
future restriction is independent of its present spatial shape. -/
public theorem strong_limit_independence_holds : strong_limit_independence.Stmt := by
  intro η Cw _ Ω _ P _ Z hZ
  obtain ⟨S, hS⟩ := hZ
  exact ⟨fun _ I hI hd => interval_independence hS I hI hd, fun s => future_independence hS s⟩

end KPZ.Foundations
