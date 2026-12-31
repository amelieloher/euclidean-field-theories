module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S9.TunedTori
import Phi44.Proofs.S1314.KLimit.Bounds
import Phi44.Proofs.S1314.KLimit.Coupling
import Phi44.Proofs.S1314.KLimit.Data
import Phi44.Proofs.S1314.KLimit.Laws
import Phi44.Proofs.S1314.KLimit.Passage
import Phi44.Proofs.P1.DynExist.Target2
import Phi44.Proofs.P1.Walk.Geometry

/-!
# Lemma 13.3 (i) on the lattice and the tuned tori

The first variation at line 4474 and the coupled dynamics at line 4469
give the limit of the torus kernel at line 4539. The tuned-mass and moment
bounds at line 4527 are uniform in the depth.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

open KLimit DynExist

private noncomputable def couplingWindow (hDyn : CriticalDynamicsTorusLimit.Stmt)
    (hSup : CriticalDynamicsSupBound.Stmt) (hUnique : CriticalLangevinUnique.Stmt) : ℝ :=
  min (Classical.choose hDyn) (min (Classical.choose hSup) (Classical.choose hUnique))

private theorem couplingWindow_pos (hDyn : CriticalDynamicsTorusLimit.Stmt)
    (hSup : CriticalDynamicsSupBound.Stmt) (hUnique : CriticalLangevinUnique.Stmt) :
    0 < couplingWindow hDyn hSup hUnique :=
  lt_min (Classical.choose_spec hDyn).1 (lt_min (Classical.choose_spec hSup).1 (Classical.choose_spec hUnique).1)

private theorem kernel_on_coupled_tori
    (hKernel : KernelTorus.Stmt) (hDyn : CriticalDynamicsTorusLimit.Stmt)
    (hSup : CriticalDynamicsSupBound.Stmt) (hUnique : CriticalLangevinUnique.Stmt)
    (hCompare : TorusLatticeWalkComparison.Stmt) (hSeries : LatticeWalkSeriesDomain.Stmt)
    (hExists : TorusLangevinExists.Stmt) (hStationary : TorusLangevinStationaryReversible.Stmt)
    (hRestrict : RestrictNoiseIsWhite.Stmt)
    {g : ℝ} (hg : g ∈ Ioo 0 (couplingWindow hDyn hSup hUnique))
    (D : TunedSetup) (hb : 2 ≤ D.b) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝 (criticalMass g)))
    (hconv : ConvergesLocallyWithMoments
      (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (lam M) g)) (criticalLaw g))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field} (hφ : IsCriticalLangevin g ξ φ P) :
    (∀ t, 0 ≤ t → AEMeasurable (φ t) P) ∧
    (∀ t, 0 ≤ t → ∀ x : Site,
      Integrable (fun ω => φ 0 ω 0 * φ t ω x) P ∧
      HasDerivWithinAt (fun s => dynCorrelation φ P s x) (-dynKernel φ P t x) (Ici 0) t ∧
      dynKernel φ P t x = ∫ ω, spinVariation (criticalMass g) g φ t ω x ∂P) ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∃ u : (M : ℕ) → ℝ → Ω × Rnd → TorusField (D.side (M + N)),
      (∀ M, IsTorusLangevinSolution (D.side (M + N)) (lam (M + N)) g
        (torusGibbs (D.side (M + N)) (lam (M + N)) g)
        (restrictNoise (D.side (M + N)) (liftNoise ξ)) (u M) (P.prod rnd)) ∧
      ∀ T, 0 ≤ T → ∀ x : Site,
        TendstoUniformlyOn (fun M t => torusDynKernel (u M) (P.prod rnd) t (toTorusSite (D.side (M + N)) x))
          (fun t => dynKernel φ P t x) atTop (Icc 0 T) := by
  have hg1 : g ∈ Ioo 0 (Classical.choose hDyn) := ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  have hg2 : g ∈ Ioo 0 (Classical.choose hSup) :=
    ⟨hg.1, hg.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hg3 : g ∈ Ioo 0 (Classical.choose hUnique) :=
    ⟨hg.1, hg.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let Q := P.prod rnd
  let φ' : ℝ → Ω × Rnd → Field := fun s q => φ s q.1
  let ξ' := liftNoise ξ
  have hφ' : IsCriticalLangevin g ξ' φ' Q := IsLangevinSolution.comp_fst hφ
  obtain ⟨hmφ, N, hN, B, C, hB, hC, hB', hC', u, hu, hini⟩ :=
    exists_coupled_dynamics hg.1 D hb hlam hconv hExists hStationary hRestrict hφ
      ((Classical.choose_spec hUnique).2 g hg3 |>.2 (Ω × Rnd) Q ξ' φ' · hφ')
  let L : ℕ → ℕ := fun M => D.side (M + N)
  let m : ℕ → ℝ := fun M => lam (M + N)
  have hL : Tendsto L atTop atTop := (tendsto_side D hb).comp (tendsto_add_atTop_nat N)
  have hm : Tendsto m atTop (𝓝 (criticalMass g)) := hlam.comp (tendsto_add_atTop_nat N)
  have hQ : Measure.QuasiMeasurePreserving (Prod.fst : Ω × Rnd → Ω) Q P :=
    Measure.quasiMeasurePreserving_fst
  have hmφ' (t : ℝ) (ht : 0 ≤ t) : AEMeasurable (φ' t) Q :=
    (hmφ t ht).comp_quasiMeasurePreserving hQ
  have hD := (Classical.choose_spec hDyn).2 g hg1 (Ω × Rnd) Q ξ' φ' hφ'
    L m u hL hm ⟨C, hC, hC'⟩ hu hini
  have hS := (Classical.choose_spec hSup).2 g hg2 (Ω × Rnd) Q ξ' φ' hφ'
  obtain ⟨hdev, hU⟩ :=
    coupled_kernel_limit hKernel hCompare hSeries hStationary hg.1 hL hm hφ' hmφ' hu ⟨B, hB, hB'⟩ hS hD
  have hmeas (s : ℝ) (hs : 0 ≤ s) (x : Site) : AEMeasurable (fun ω => φ s ω x) P :=
    (measurable_pi_apply x).comp_aemeasurable (hmφ s hs)
  have hcor (s : ℝ) (hs : 0 ≤ s) (x : Site) : dynCorrelation φ' Q s x = dynCorrelation φ P s x :=
    integral_comp_fst ((hmeas 0 le_rfl 0).mul (hmeas s hs x))
  have hk (t : ℝ) (ht : 0 ≤ t) (x : Site) : dynKernel φ' Q t x = dynKernel φ P t x := by
    unfold dynKernel
    have he : EqOn (fun s => dynCorrelation φ' Q s x) (fun s => dynCorrelation φ P s x) (Ici 0) :=
      fun s hs => hcor s hs x
    exact congrArg Neg.neg (derivWithin_congr he (hcor t ht x))
  refine ⟨hmφ, fun t ht x => ⟨?_, ?_, ?_⟩, N, hN, u, hu, fun T hT x => ?_⟩
  · have hmap : Q.map Prod.fst = P := by dsimp [Q]; rw [Measure.map_fst_prod]; simp
    rw [← hmap]
    refine (integrable_map_measure ?_ (measurable_fst.aemeasurable)).2 (hdev t ht x).1
    rw [hmap]
    exact ((hmeas 0 le_rfl 0).mul (hmeas t ht x)).aestronglyMeasurable
  · rw [← hk t ht x]
    exact (hdev t ht x).2.1.congr (fun s hs => (hcor s hs x).symm) (hcor t ht x).symm
  · rw [← hk t ht x, (hdev t ht x).2.2]
    exact integral_comp_fst (spinVariation_integrable hSeries hg.1.le hφ.continuous hmeas ht x).aemeasurable
  · exact (hU T hT x).congr_right (fun t ht => hk t ht.1 x)

private theorem kernel_bounds_of_coupling
    (hKernel : KernelTorus.Stmt) (hSeries : LatticeWalkSeriesDomain.Stmt)
    {g : ℝ} (hg : 0 < g) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field} (hφ : IsCriticalLangevin g ξ φ P)
    (hval : ∀ t, 0 ≤ t → ∀ x : Site,
      dynKernel φ P t x = ∫ ω, spinVariation (criticalMass g) g φ t ω x ∂P)
    (hmφ : ∀ t, 0 ≤ t → AEMeasurable (φ t) P)
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] {m : ℕ → ℝ} {u : ∀ M, ℝ → Ω × Rnd → TorusField (L M)}
    (hL : Tendsto L atTop atTop)
    (hu : ∀ M, IsTorusLangevinSolution (L M) (m M) g (torusGibbs (L M) (m M) g)
      (restrictNoise (L M) (liftNoise ξ)) (u M) (P.prod rnd))
    (hU : ∀ T, 0 ≤ T → ∀ x : Site,
      TendstoUniformlyOn (fun M t => torusDynKernel (u M) (P.prod rnd) t (toTorusSite (L M) x))
        (fun t => dynKernel φ P t x) atTop (Icc 0 T)) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ x : Site, 0 ≤ dynKernel φ P t x ∧ dynKernel φ P t x = dynKernel φ P t (-x) ∧
        dynKernel φ P t x ≤ Real.exp (|criticalMass g| * t) * poissonTail (8 * t) (siteNormInf x)) ∧
      Summable (dynKernel φ P t) ∧ ∑' x, dynKernel φ P t x ≤ 1 := by
  intro t ht
  have hh (M : ℕ) :=
    (hKernel (L M) (m M) g hg (Ω × Rnd) (P.prod rnd) (restrictNoise (L M) (liftNoise ξ)) (u M) (hu M)).2.2.2.1 t ht
  have hlim (x : Site) := (hU t ht x).tendsto_at (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  have hpos (x : Site) : 0 ≤ dynKernel φ P t x :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hlim x)
      (Filter.Eventually.of_forall fun M => ((hh M).1 _).1)
  have hsum := summable_and_tsum_le_of_torus_limit hL
    (fun M => ⟨fun z => ((hh M).1 z).1, (hh M).2⟩) hpos hlim
  refine ⟨fun x => ⟨hpos x, ?_, ?_⟩, hsum⟩
  · apply tendsto_nhds_unique (hlim x)
    refine (hlim (-x)).congr fun M => ?_
    rw [Phi44.Proofs.Walk.toTorusSite_neg]
    exact ((hh M).1 _).2.1.symm
  · rw [hval t ht x]
    have hmeas (s : ℝ) (hs : 0 ≤ s) (z : Site) : AEMeasurable (fun ω => φ s ω z) P :=
      (measurable_pi_apply z).comp_aemeasurable (hmφ s hs)
    have hbound := integral_mono_ae
      (spinVariation_integrable hSeries hg.le hφ.continuous hmeas ht x)
      (integrable_const (Real.exp (|criticalMass g| * t) * walkKernel t x))
      ((spinVariation_bounds hSeries hg.le hφ.continuous ht x).mono fun _ h => h.2.1)
    rw [integral_const, probReal_univ, one_smul] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left (walkKernel_le_poissonTail ht x) (Real.exp_pos _).le)

public theorem kernelZ4_of (h1 : Phi44.KernelTorus.Stmt) (h2 : Phi44.CriticalDynamicsTorusLimit.Stmt)
    (h3 : Phi44.CriticalDynamicsSupBound.Stmt) (h4 : Phi44.CriticalLangevinUnique.Stmt)
    (_h5 : Phi44.CriticalLangevinStationaryReversible.Stmt) (h6 : Phi44.TorusLatticeWalkComparison.Stmt)
    (h7 : Phi44.LatticeWalkSeriesDomain.Stmt) (_h8 : Phi44.WalkBounds.Stmt)
    (h9 : Phi44.TorusLangevinExists.Stmt) (_h10 : Phi44.TorusLangevinUniqueLaw.Stmt)
    (h11 : Phi44.TorusLangevinStationaryReversible.Stmt) (h12 : Phi44.RestrictNoiseIsWhite.Stmt)
    (h13 : Phi44.TunedTori.Stmt) (h14 : Phi44.TunedMass.Stmt) (_h15 : Phi44.FlowExports.Stmt) :
    Phi44.KernelZ4.Stmt := by
  obtain ⟨D, hb, hD⟩ := exists_setup (setup_eventually_and h13 (eventually_tuned_masses h14))
  have h := (hD.1.and hD.2.2).and (Ioo_mem_nhdsGT (couplingWindow_pos h2 h3 h4))
  obtain ⟨g₀, hg₀, hS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨g₀, hg₀, fun g hg Ω _ P _ ξ φ hφ => ?_⟩
  obtain ⟨⟨htune, ⟨lam, hlam⟩⟩, hg'⟩ := hS hg
  obtain ⟨hMass, hGibbs⟩ := htune lam hlam
  obtain ⟨hmφ, hd, N, -, u, hu, hU⟩ :=
    kernel_on_coupled_tori h1 h2 h3 h4 h6 h7 h9 h11 h12 hg' D (by omega) hMass hGibbs hφ
  let v := spinVariation (criticalMass g) g φ
  have hsol := spinVariation_solution (m := criticalMass g) hg.1.le hφ.continuous
  have hval (t : ℝ) (ht : 0 ≤ t) (x : Site) : dynKernel φ P t x = ∫ ω, v t ω x ∂P := (hd t ht x).2.2
  have hmeas (s : ℝ) (hs : 0 ≤ s) (x : Site) : AEMeasurable (fun ω => φ s ω x) P :=
    (measurable_pi_apply x).comp_aemeasurable (hmφ s hs)
  have hi (t : ℝ) (ht : 0 ≤ t) (x : Site) : Integrable (fun ω => v t ω x) P :=
    spinVariation_integrable h7 hg.1.le hφ.continuous hmeas ht x
  have hB := kernel_bounds_of_coupling (L := fun M => D.side (M + N)) h1 h7 hg.1 hφ hval hmφ
    ((tendsto_side D (by omega)).comp (tendsto_add_atTop_nat N)) hu hU
  refine ⟨⟨v, hsol, fun t ht x => ⟨hi t ht x, hval t ht x⟩⟩, fun t ht x => ⟨(hd t ht x).1, (hd t ht x).2.1⟩,
    ?_, hB, ?_⟩
  · intro x
    rw [hval 0 le_rfl x]
    have he : (fun ω => v 0 ω x) =ᵐ[P] fun _ => if x = 0 then 1 else 0 := by
      filter_upwards [hsol] with ω hw
      have hh := congrFun hw.1.1 x
      simpa only [Pi.single_apply, eq_comm] using hh
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  · intro R hR p
    have hc (x : Site) : ContinuousOn (fun t => dynKernel φ P t x) (Ici 0) := by
      refine (continuousOn_integral_of_bounded_paths (f := fun t ω => v t ω x) ?_
        (fun t ht => (hi t ht x).aemeasurable) ?_).congr (fun t ht => hval t ht x)
      · exact hsol.mono fun ω hw t ht => (hw.1.2 x t ht).continuousWithinAt
      · intro T _
        refine ⟨Real.exp (|criticalMass g| * T), ?_⟩
        filter_upwards [hφ.continuous] with ω hw t ht
        have hpath := latticeVariation_bounds (potential_continuousOn (m := criticalMass g) (g := g) hw)
          (fun s _ z => potential_lower hg.1.le φ s ω z) ht.1 x
        have hh := (h7.2 t ht.1).2.1
        have hwk : walkKernel t x ≤ 1 := by
          rw [← hh.tsum_eq]
          exact hh.summable.le_tsum x (fun y _ => ((h7.2 t ht.1).1 y).1)
        rw [Real.norm_of_nonneg (show 0 ≤ v t ω x from hpath.1)]
        exact hpath.2.trans ((mul_le_of_le_one_right (Real.exp_pos _).le hwk).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))))
    exact integrableOn_dynLaplaceIntegrand (fun t ht x => (hd t ht x).2.1) hc
      (fun t ht => ⟨fun x => ((hB t ht).1 x).1, (hB t ht).2⟩) hR p

public theorem kernelTunedLimit_of (h1 : Phi44.KernelTorus.Stmt) (h2 : Phi44.CriticalDynamicsTorusLimit.Stmt)
    (h3 : Phi44.CriticalDynamicsSupBound.Stmt) (h4 : Phi44.CriticalLangevinUnique.Stmt)
    (h5 : Phi44.TorusLatticeWalkComparison.Stmt) (h6 : Phi44.LatticeWalkSeriesDomain.Stmt)
    (h7 : Phi44.TorusLangevinExists.Stmt) (h8 : Phi44.TorusLangevinUniqueLaw.Stmt)
    (h9 : Phi44.TorusLangevinStationaryReversible.Stmt) (h10 : Phi44.RestrictNoiseIsWhite.Stmt)
    (h11 : Phi44.TunedTori.Stmt) (_h12 : Phi44.TunedMass.Stmt) (h13 : Phi44.FlowExports.Stmt) :
    Phi44.KernelTunedLimit.Stmt := by
  have hbEvt : TunedSetup.Eventually fun D => 3 ≤ D.b := by
    unfold TunedSetup.Eventually
    refine Filter.Eventually.of_forall fun _ => ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
    exact fun _ _ => Filter.Eventually.of_forall fun _ _ _ _ =>
      Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => hb
  have hh := setup_eventually_and hbEvt (setup_eventually_and h11 (eventually_mass_add_secondMoment h13))
  unfold TunedSetup.Eventually at hh
  unfold KernelTunedLimit.Stmt TunedSetup.Eventually
  filter_upwards [hh] with κ hh
  filter_upwards [hh] with b hh
  intro hb hodd
  filter_upwards [hh hb hodd] with θ hh
  intro Q hQ hr
  filter_upwards [hh Q hQ hr] with Cbar hh
  filter_upwards [hh] with K' hh
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', hb, hQ⟩
  obtain ⟨hb₃, hTori, C, hC, hbound⟩ := hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTori, hbound, Ioo_mem_nhdsGT (couplingWindow_pos h2 h3 h4)] with g hTori hbound hg
  intro T
  refine ⟨hbound T, ?_⟩
  intro Ω _ P _ ξ φ hφ Ωs _ Ps _ ξs φs hsol T₀ hT₀ x
  obtain ⟨hlam, hconv⟩ := hTori T.lam T.isTunedMass
  obtain ⟨-, -, N, hN, u, hu, hU⟩ :=
    kernel_on_coupled_tori h1 h2 h3 h4 h5 h6 h7 h9 h10 hg D (by change 2 ≤ b; omega) hlam hconv hφ
  have he (M : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      torusDynKernel (φs (M + N)) (Ps (M + N)) s (toTorusSite (D.side (M + N)) x) =
        torusDynKernel (u M) (P.prod rnd) s (toTorusSite (D.side (M + N)) x) := by
    have hu' := hsol (M + N) (hN.trans (Nat.le_add_left _ _))
    let L := D.side (M + N)
    let m := T.lam (M + N)
    have hstat₁ := (h9 L m g hg.1 _ (Ps (M + N)) _ _ hu').1
    have hstat₂ := (h9 L m g hg.1 _ (P.prod rnd) _ _ (hu M)).1
    exact torusDynKernel_eq_of_law (fun t ht => (hstat₁ t ht).aemeasurable)
      (fun t ht => (hstat₂ t ht).aemeasurable)
      (h8 L m g hg.1 _ _ (Ps (M + N)) _ _ _ (P.prod rnd) _ _ hu' (hu M)) hs _
  refine (tendsto_add_atTop_iff_nat N).mp ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ' : 0 < δ := ENNReal.ofReal_pos.mp hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hU T₀ hT₀ x) δ hδ'] with M hM
  refine iSup₂_le fun t ht => ?_
  rw [he M t ht.1]
  have hh := hM t ht
  rw [dist_comm, Real.dist_eq] at hh
  exact (ENNReal.ofReal_le_ofReal hh.le).trans hδε.le

end Phi44.Proofs
