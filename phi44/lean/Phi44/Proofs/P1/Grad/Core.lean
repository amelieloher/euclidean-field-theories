module

public import Phi44.Proofs.P1.Grad.Adjoint
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Compact smooth cylinders for the gradient graph of paper line 245. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

namespace Phi44.Proofs.Grad

variable (μ : Measure Field) [IsProbabilityMeasure μ]

/-- Every compact smooth cylinder and every fixed coordinate derivative are bounded. -/
public theorem cylinder_bounds (F : Field → ℝ) (hf : IsSmoothCylinder F) (x : Site) :
    (∃ B, ∀ φ, ‖F φ‖ ≤ B) ∧ (∃ B, ∀ φ, ‖spinPartial F x φ‖ ≤ B) := by
  obtain ⟨n, s, f, hfd, hfc, rfl⟩ := hf
  let v : Fin n → ℝ := fun i => if s i = x then 1 else 0
  obtain ⟨B, hB⟩ := hfd.continuous.bounded_above_of_compact_support hfc
  obtain ⟨D, hD⟩ := ((hfd.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))).bounded_above_of_compact_support (hfc.fderiv_apply ℝ v)
  refine ⟨⟨B, fun φ => hB (fun i => φ (s i))⟩, ⟨D, fun φ => ?_⟩⟩
  rw [spinPartial_cylinder_eq s f (hfd.differentiable (by simp))]
  exact hD (fun i => φ (s i))

private theorem cylinder_gradDomain (F : L2 μ) (f : Field → ℝ) (hf : IsSmoothCylinder f)
    (hF : (F : Field → ℝ) =ᵐ[μ] f) : F ∈ gradDomain μ := by
  classical
  obtain ⟨n, s, u, hus, huc, rfl⟩ := hf
  let f : Field → ℝ := fun φ => u fun i => φ (s i)
  have hf : IsSmoothCylinder f := ⟨n, s, u, hus, huc, rfl⟩
  let S := Finset.univ.image s
  let v : Field → Ell2 := fun φ => ∑ x ∈ S, lp.single 2 x (spinPartial f x φ)
  have hD (x : Site) : MemLp (spinPartial f x) 2 μ := by
    obtain ⟨B, hB⟩ := (cylinder_bounds f hf x).2
    exact MemLp.of_bound (fibre_derivative f hf x).2.1.aestronglyMeasurable B
      (Filter.Eventually.of_forall hB)
  have hv : MemLp v 2 μ := by
    have H := memLp_finsetSum' (p := 2) S (f := fun x φ => lp.single 2 x (spinPartial f x φ))
      (fun x _ => (lp.singleContinuousLinearMap ℝ (fun _ : Site => ℝ) 2 x).comp_memLp' (hD x))
    convert H using 1
    funext φ
    simp only [v, Finset.sum_apply]
  have hvx (φ : Field) (x : Site) : (v φ : Site → ℝ) x = spinPartial f x φ := by
    simp only [v, lp.coeFn_sum, Finset.sum_apply]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x]
      · exact lp.single_apply_self _ _ _
      · intro y _ hne
        exact lp.single_apply_ne _ _ _ hne.symm
      · exact fun H => (H hx).elim
    · rw [Finset.sum_eq_zero]
      · change 0 = spinPartial (fun φ => u fun i => φ (s i)) x φ
        rw [spinPartial_cylinder_eq s u (hus.differentiable (by simp))]
        have hz : (fun i => if s i = x then (1 : ℝ) else 0) = 0 := by
          funext i
          have hi : s i ≠ x := fun he => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
          simp only [hi, ite_false, Pi.zero_apply]
        rw [hz, map_zero]
      · intro y hy
        exact lp.single_apply_ne _ _ _ (fun h => hx (h.symm ▸ hy))
  refine ⟨(F, hv.toLp v), Submodule.le_topologicalClosure _ (Submodule.subset_span ?_), rfl⟩
  refine ⟨f, hf, hF, ?_⟩
  filter_upwards [hv.coeFn_toLp] with φ hφ
  intro x
  exact (congrArg (fun w : Ell2 => (w : Site → ℝ) x) hφ).trans (hvx φ x)

/-- Scalar L² classes with a smooth compact cylinder representative. -/
@[expose] public def smoothClasses : Set (L2 μ) :=
  {u | ∃ f, IsSmoothCylinder f ∧ (u : Field → ℝ) =ᵐ[μ] f}

private theorem pull_smooth {s : Finset Site} (f : (s → ℝ) → ℝ)
    (hfs : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    IsSmoothCylinder (fun φ => f (s.restrict φ)) := by
  let e := (Fintype.equivFin s).symm
  let P := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : s => ℝ) e
  refine ⟨Fintype.card s, fun i => (e i).val, f ∘ P, hfs.comp P.contDiff,
    hfc.comp_homeomorph P.toHomeomorph, ?_⟩
  funext φ
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  change φ (e j).val = (Equiv.piCongrLeft (fun _ : s => ℝ) e (fun i => φ (e i).val)) (e j)
  rw [Equiv.piCongrLeft_apply_apply]

private theorem indicator_in_smoothClosure (s : Finset Site) (A : Set (s → ℝ))
    (hA : MeasurableSet A) :
    indicatorConstLp 2 hA.cylinder (measure_ne_top μ _) (1 : ℝ) ∈
      (Submodule.span ℝ (smoothClasses μ)).topologicalClosure := by
  let P := s.restrict (π := fun _ => ℝ)
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply i.val
  let ν := μ.map P
  have hp : MeasurePreserving P μ ν := ⟨hP, rfl⟩
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let incl : Lp ℝ 2 ν → L2 μ := Lp.compMeasurePreserving P hp
  have hc : Continuous incl := (Lp.isometry_compMeasurePreserving hp).continuous
  let Z := (Submodule.span ℝ (smoothClasses μ)).topologicalClosure
  have hclosed : IsClosed (incl ⁻¹' (Z : Set (L2 μ))) :=
    (Submodule.isClosed_topologicalClosure _).preimage hc
  have hcore : {u : Lp ℝ 2 ν | ∃ f : (s → ℝ) → ℝ, u =ᵐ[ν] f ∧
        HasCompactSupport f ∧ ContDiff ℝ ∞ f} ⊆ incl ⁻¹' (Z : Set (L2 μ)) := by
    rintro u ⟨f, huf, hfc, hfs⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨fun φ => f (P φ), pull_smooth f hfs hfc, ?_⟩)
    exact (Lp.coeFn_compMeasurePreserving u hp).trans (hp.quasiMeasurePreserving.ae_eq_comp huf)
  let a := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℝ)
  have ha : incl a ∈ Z :=
    closure_minimal hcore hclosed (Lp.dense_hasCompactSupport_contDiff (μ := ν) (by norm_num) a)
  have hei : incl a = indicatorConstLp 2 hA.cylinder (measure_ne_top μ _) (1 : ℝ) := by
    apply Lp.ext
    have hl := (Lp.coeFn_compMeasurePreserving a hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (μ := ν) (p := 2) (hs := hA) (hμs := measure_ne_top ν A) (c := (1 : ℝ))))
    have hr := indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA.cylinder) (hμs := measure_ne_top μ _) (c := (1 : ℝ))
    apply hl.trans
    have H : A.indicator (fun _ => (1 : ℝ)) ∘ P = (cylinder s A).indicator (fun _ => (1 : ℝ)) := by
      funext φ
      change A.indicator (fun _ => (1 : ℝ)) (P φ) =
        (P ⁻¹' A).indicator ((fun _ => (1 : ℝ)) ∘ P) φ
      by_cases hφ : P φ ∈ A
      · exact (Set.indicator_of_mem hφ _).trans (Set.indicator_of_mem (show φ ∈ P ⁻¹' A from hφ) ((fun _ => (1 : ℝ)) ∘ P)).symm
      · exact (Set.indicator_of_notMem hφ _).trans (Set.indicator_of_notMem (show φ ∉ P ⁻¹' A from hφ) _).symm
    exact H ▸ hr.symm
  rwa [hei] at ha

/-- Smooth cylinders span a dense subspace of scalar L² for any probability law. -/
public theorem smooth_span_dense : Dense (Submodule.span ℝ (smoothClasses μ) : Set (L2 μ)) := by
  let Z := (Submodule.span ℝ (smoothClasses μ)).topologicalClosure
  have hclosed : IsClosed (Z : Set (L2 μ)) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace Z := hclosed.completeSpace_coe
  have hZ : Z = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    have hset (A : Set Field) (hA : A ∈ measurableCylinders (fun _ : Site => ℝ)) :
        ∫ φ in A, w φ ∂μ = 0 := by
      obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders A).mp hA
      have hz := indicator_in_smoothClosure μ s B hB
      rw [← L2.inner_indicatorConstLp_one hB.cylinder (measure_ne_top μ _) w, real_inner_comm]
      exact (Z.mem_orthogonal' w).mp hw _ hz
    have hwi := (Lp.memLp w).integrable (by norm_num : (1 : ENNReal) ≤ 2)
    apply Lp.ext
    have hall (A : Set Field) (hA : MeasurableSet A) : ∫ φ in A, w φ ∂μ = 0 := by
      induction A, hA using MeasurableSpace.induction_on_inter
          (generateFrom_measurableCylinders (α := fun _ : Site => ℝ)).symm isPiSystem_measurableCylinders with
      | empty => rw [Measure.restrict_empty, integral_zero_measure]
      | basic A hA => exact hset A hA
      | compl A hA ih =>
        rw [setIntegral_compl hA hwi, ih, sub_zero]
        simpa only [Measure.restrict_univ] using hset _ (univ_mem_measurableCylinders _)
      | iUnion f hd hm ih =>
        rw [integral_iUnion hm hd hwi.integrableOn]
        simp only [ih, tsum_zero]
    exact (hwi.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => hall A hA).trans
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)).symm
  intro w
  change w ∈ Z
  rw [hZ]
  trivial

/-- The domain of the gradient graph is dense in scalar L². -/
public theorem grad_domain_dense : Dense (gradDomain μ : Set (L2 μ)) := by
  apply (smooth_span_dense μ).mono
  exact Submodule.span_le.mpr fun F ⟨f, hf, hF⟩ => cylinder_gradDomain μ F f hf hF

end Phi44.Proofs.Grad
