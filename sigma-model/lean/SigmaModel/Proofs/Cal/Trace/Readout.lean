module

public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry
public import SigmaModel.Proofs.Cal.ScalarBump.Laws
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The microscopic readout in CalTrace, P2:L5143–5157

Its only arguments on the microscopic field are the descendants of the
specified site. The reverse law transports it under a common rotation.
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Compact Stiff Cal
open scoped ENNReal NNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

/-- The scalar-normalized microscopic spin average, on its own input field. -/
@[expose] def readout (D : Chain s hs) (i : Fin (s.J+1))
    (x : s.LevelSite true i) (q : Level s true 0) : Amb s.n :=
  (D.b i.val) ^ (-spinNu s.n 1) •
    (s.β ^ spinNu s.n 1 • Cal.average s hs true 0 i (fun y => (q y : Amb s.n)) x)

theorem continuous_readout (i : Fin (s.J+1)) (x : s.LevelSite true i) :
    Continuous (readout D i x) := by
  unfold readout Cal.average
  dsimp only
  fun_prop

theorem readout_agree {i k : Fin (s.J+1)} (hik : i ≤ k)
    {A : Finset (s.LevelSite true k)} {x : s.LevelSite true i}
    (hx : Cal.ancestor s true i k x ∈ A) {q q' : Level s true 0}
    (h : Set.EqOn q q' (descendants s hs true 0 k A)) :
    readout D i x q = readout D i x q' := by
  unfold readout Cal.average
  congr 1
  congr 1
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  have he : Cal.ancestor s true 0 i y = x := by simpa [descendants] using hy
  have hmem : y ∈ descendants s hs true 0 k A := by
    simpa [descendants, ← CalEntropyJoint.ancestor_comp hs (Fin.zero_le i) hik, he] using hx
  rw [h hmem]

theorem readout_rotation (i : Fin (s.J+1)) (x : s.LevelSite true i)
    (g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) (q : Level s true 0) :
    readout D i x (rotConfig g q) = g (readout D i x q) := by
  unfold readout Cal.average
  simp only [map_smul, map_sum]
  rfl

theorem localTest_readout {i k : Fin (s.J+1)} (hik : i ≤ k)
    {A : Finset (s.LevelSite true k)} {x : s.LevelSite true i}
    (hx : Cal.ancestor s true i k x ∈ A) {f : Amb s.n → ℝ} (hf : Measurable f) :
    LocalTest hs true k A none (fun q => f (readout D i x q)) :=
  ⟨hf.comp (continuous_readout i x).measurable, fun _ _ h =>
    congrArg f (readout_agree hik hx h)⟩

theorem integrable_micro {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Level s true 0 → F} (hf : Continuous f) (μ : Measure (Run s true))
    [IsFiniteMeasure μ] : Integrable (fun z : Run s true => f z.q) μ := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image hf.norm).bddAbove
  refine Integrable.of_bound
    (hf.stronglyMeasurable.comp_measurable measurable_fst.fst).aestronglyMeasurable B ?_
  exact ae_of_all _ fun z => hB ⟨z.q, Set.mem_univ _, rfl⟩

/-- Integrals of continuous microscopic tests obey the one-step reverse recursion. -/
theorem integral_micro_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hE : E.Valid r) (k : Fin s.J) {V : Level s true k.succ}
    (hV : V ∈ levelSupport D r.t true k.succ) {f : Level s true 0 → F} (hf : Continuous f) :
    (∫ z, f z.q ∂E.givenV k.succ V) =
      ∫ W, (∫ z, f z.q ∂E.givenV k.castSucc W) ∂E.reverse.steps k V := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Level s true k.castSucc), μ = E.reverse.steps k V :=
    ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := hμ ▸ CalScalarBump.steps_prob hE k V
  have := hE.2.2.2.1.2.2.2.2.2.2.1 k.castSucc
  have h := CalScalarBump.law_field hE k V hV none (Fin.zero_le _)
  let κ := (E.givenV k.castSucc).map (Run.q (s := s) (ref := true))
  have hm : Measurable (Run.q (s := s) (ref := true)) := measurable_fst.fst
  have h1 : (E.givenV k.succ V).map Run.q = μ.bind κ := by
    rw [hμ]
    refine h.trans ?_
    congr 1
    funext W
    exact (Kernel.map_apply _ hm W).symm
  have hfm := hf.stronglyMeasurable
  have hb : Integrable f (μ.bind κ) := by
    rw [← h1, integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable]
    have := CalScalarBump.givenV_prob hE k.succ V
    exact integrable_micro hf _
  have hc : (∫ q, f q ∂μ.bind κ) = ∫ W, ∫ q, f q ∂κ W ∂μ :=
    Kernel.integral_comp (η := κ) (κ := Kernel.const Unit μ) (a := ()) hb
  have hi : (∫ z, f z.q ∂E.givenV k.succ V) =
      ∫ W : Level s true k.castSucc, (∫ z, f z.q ∂E.givenV k.castSucc W) ∂μ := by
    rw [← integral_map hm.aemeasurable hfm.aestronglyMeasurable, h1, hc]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    change ∫ q, f q ∂((E.givenV k.castSucc).map Run.q) W = _
    rw [Kernel.map_apply _ hm, integral_map hm.aemeasurable hfm.aestronglyMeasurable]
  exact hi.trans (congrArg (fun m : Measure (Level s true k.castSucc) =>
    ∫ W, ∫ z, f z.q ∂E.givenV k.castSucc W ∂m) hμ)

/-- Integrals of continuous microscopic tests commute with the orthogonal action. -/
theorem integral_micro_rotation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hr : r.Valid) (hE : E.Valid r) (hsupp : CalScalarBump.StepSupport E r)
    (k : Fin (s.J+1)) {V : Level s true k} (hV : V ∈ levelSupport D r.t true k)
    (g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) {f : Level s true 0 → F} (hf : Continuous f)
    (G : F →L[ℝ] F) (heq : ∀ q, f (rotConfig g q) = G (f q)) :
    (∫ z, f z.q ∂E.givenV k (rotConfig g V)) =
      G (∫ z, f z.q ∂E.givenV k V) := by
  have := CalScalarBump.givenV_prob hE k V
  have hm : Measurable (Run.q (s := s) (ref := true)) := measurable_fst.fst
  have hT (l : Fin (s.J+1)) :
      (CalScalarBump.rotationSym hr hE g k).T l = rotConfig g :=
    funext (CalScalarBump.rotationSym_T hr hE g k l)
  have hg : Measurable (rotConfig g : Level s true 0 → Level s true 0) :=
    hT 0 ▸ (CalScalarBump.rotationSym hr hE g k).meas 0
  have h := CalScalarBump.law_sym hE hsupp (CalScalarBump.rotationSym hr hE g k)
    none k le_rfl (Fin.zero_le _) V hV
  change (E.givenV k ((CalScalarBump.rotationSym hr hE g k).T k V)).map Run.q =
    ((E.givenV k V).map Run.q).map ((CalScalarBump.rotationSym hr hE g k).T 0) at h
  rw [hT k, hT 0] at h
  have hfm := hf.stronglyMeasurable
  rw [← integral_map hm.aemeasurable hfm.aestronglyMeasurable, h,
    integral_map hg.aemeasurable hfm.aestronglyMeasurable]
  change (∫ q, (f ∘ rotConfig g) q ∂(E.givenV k V).map Run.q) = _
  rw [integral_map hm.aemeasurable (hfm.comp_measurable hg).aestronglyMeasurable]
  simp_rw [Function.comp_apply, heq]
  exact G.integral_comp_comm (integrable_micro hf _)

end
end SigmaModel.CalTrace
