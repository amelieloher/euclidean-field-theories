module

public import SigmaModel.Statements.Model.Closable
public import SigmaModel.Proofs.Model.Plane.PlaneUnique
public import SigmaModel.Proofs.Bg.Laws.Kernel.Continuous
public import SigmaModel.Proofs.Bg.Laws.Kernel.Transport
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-!
# PlaneGibbs

The periodic limit inherits the Gibbs update of L203–L209 and L239–L246,
as used at L7400. Each cylinder test and the bonds of its update fit into
an injective patch of all sufficiently large tori.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SigmaModel
namespace PlaneGibbs

private theorem eventually_injOn_toTorus (B : Finset (Site 0 0)) :
    ∀ᶠ R : ℕ in atTop, Set.InjOn (toTorus (R + 3)) (B : Set (Site 0 0)) := by
  apply (B.eventually_all).2
  intro x _
  apply (B.eventually_all).2
  intro y _
  filter_upwards [eventually_gt_atTop ((coordInt y.1 - coordInt x.1).natAbs),
    eventually_gt_atTop ((coordInt y.2 - coordInt x.2).natAbs)] with R h₁ h₂ he
  have coord {a b : ℤ} (h : (a : ZMod (R + 3)) = b) (hR : (b - a).natAbs < R) :
      a = b := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (R + 3)).mp h
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      change (b - a).natAbs < ((R + 3 : ℕ) : ℤ).natAbs
      rw [Int.natAbs_natCast]
      omega))).symm
  exact Prod.ext (coord (congrArg Prod.fst he) h₁) (coord (congrArg Prod.snd he) h₂)

private theorem toTorus_add_step (R : ℕ) (x : Site 0 0) (i : Fin 2) :
    toTorus R (x + step 0 0 i) = toTorus R x + step R R i := by
  fin_cases i <;> apply Prod.ext <;>
    simp [toTorus, coordInt, step]
  · change (((coordInt x.1 + 1 : ℤ) : ZMod R)) = _
    rw [Int.cast_add, Int.cast_one]
    rfl
  · change (((coordInt x.2 + 1 : ℤ) : ZMod R)) = _
    rw [Int.cast_add, Int.cast_one]
    rfl

private def patch (A Q : Finset (Site 0 0)) : Finset (Site 0 0) :=
  A ∪ Q ∪ Finset.univ.biUnion fun i : Fin 2 =>
    Q.image (fun x => x + step 0 0 i) ∪ Q.image (fun x => x - step 0 0 i)

private theorem site_mem_patch {A Q : Finset (Site 0 0)} {x : Site 0 0}
    (hx : x ∈ Q ∨ x ∈ Bg.exteriorNeighbours Q) : x ∈ patch A Q := by
  rcases hx with h | ⟨_, y, hy, i, h | h⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, h.symm⟩)⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨y, hy, sub_eq_of_eq_add h⟩)⟩)

private theorem test_mem_patch {A Q : Finset (Site 0 0)} (x : A) :
    (x : Site 0 0) ∈ patch A Q :=
  Finset.mem_union_left _ (Finset.mem_union_left _ x.2)

private def extend {n : ℕ} (s : Sph n) (B : Finset (Site 0 0))
    (q : Config B n) (x : Site 0 0) : Sph n :=
  if hx : x ∈ B then q ⟨x, hx⟩ else s

private theorem continuous_extend {n : ℕ} (s : Sph n) (B : Finset (Site 0 0)) :
    Continuous (extend s B) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ B
  · simpa [extend, hx] using
      (continuous_apply (⟨x, hx⟩ : B) : Continuous fun q : Config B n => q ⟨x, hx⟩)
  · simpa [extend, hx] using (continuous_const : Continuous fun _ : Config B n => s)

private def cylinder {n : ℕ} {A : Finset (Site 0 0)}
    (f : C(Config A n, ℝ)) : C(Config (Site 0 0) n, ℝ) :=
  f.comp ⟨A.restrict, A.continuous_restrict⟩

private noncomputable def updateTest {n : ℕ} (hn : 0 < n) (β : ℝ)
    {A : Finset (Site 0 0)} (Q : Finset (Site 0 0)) (s : Sph n)
    (f : C(Config A n, ℝ)) : C(Config (patch A Q) n, ℝ) :=
  ⟨fun η => ∫ q, cylinder f q ∂Bg.condUpdate β Q (extend s (patch A Q) η),
    (Bg.CondUpdateContinuous.proof n 0 0 hn β Q (cylinder f)).comp (continuous_extend s _)⟩

private theorem integral_updateTest {n : ℕ} (hn : 0 < n) (β : ℝ)
    {A : Finset (Site 0 0)} (Q : Finset (Site 0 0)) (s : Sph n)
    (f : C(Config A n, ℝ)) (η : Config (Site 0 0) n) :
    updateTest hn β Q s f ((patch A Q).restrict η) =
      ∫ q, cylinder f q ∂Bg.condUpdate β Q η := by
  let ξ := extend s (patch A Q) ((patch A Q).restrict η)
  have heq (x : Site 0 0) (hx : x ∈ patch A Q) : ξ x = η x := by
    simp [ξ, extend, hx]
  have hlaw := Bg.CondLawLocality.proof n 0 0 β Q ξ η
    (fun x hx => heq x (site_mem_patch (Or.inr hx)))
  change (∫ q, cylinder f q ∂Bg.condUpdate β Q ξ) = _
  simp only [Bg.condUpdate, integral_map (continuous_glue Q _).measurable.aemeasurable
    (cylinder f).continuous.aestronglyMeasurable, hlaw]
  apply integral_congr_ae
  refine .of_forall fun q => congrArg f ?_
  funext x
  by_cases hx : (x : Site 0 0) ∈ Q
  · simp [Finset.restrict, glue, hx]
  · simp [Finset.restrict, glue, hx, heq _ (test_mem_patch x)]

private noncomputable def imageEquiv {α γ : Type*} [DecidableEq γ]
    (Q : Finset α) (g : α → γ) (hg : Set.InjOn g (Q : Set α)) : Q ≃ Q.image g :=
  Equiv.ofBijective (fun x => ⟨g x, Finset.mem_image_of_mem _ x.2⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (hg x.2 y.2 (congrArg Subtype.val h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

private theorem glue_toTorus {n R : ℕ} {A Q : Finset (Site 0 0)}
    (hi : Set.InjOn (toTorus R) (patch A Q : Set (Site 0 0)))
    {e : Q ≃ Q.image (toTorus R)} (he : ∀ x : Q, (e x : Site R R) = toTorus R x)
    (η : Config (Site R R) n) (q : Config Q n) (x : A) :
    glue (Q.image (toTorus R)) (fun y => q (e.symm y)) η (toTorus R x) =
      glue Q q (η ∘ toTorus R) x := by
  by_cases hx : (x : Site 0 0) ∈ Q
  · have hx' := Finset.mem_image_of_mem (toTorus R) hx
    rw [glue_of_mem _ _ hx', glue_of_mem _ _ hx]
    congr 1
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (he ⟨x, hx⟩).symm
  · have hx' : toTorus R x ∉ Q.image (toTorus R) := by
      intro h
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
      exact hx (hi (site_mem_patch (Or.inl hy)) (test_mem_patch x) hyx ▸ hy)
    rw [glue_of_notMem _ _ hx', glue_of_notMem _ _ hx]
    rfl

private theorem update_toTorus {n R : ℕ} (β : ℝ)
    {A : Finset (Site 0 0)} (Q : Finset (Site 0 0)) (f : C(Config A n, ℝ))
    (hi : Set.InjOn (toTorus R) (patch A Q : Set (Site 0 0))) (η : Config (Site R R) n) :
    (∫ q, cylinder f q ∂Bg.condUpdate β Q (η ∘ toTorus R)) =
      ∫ q, f (fun x : A => glue (Q.image (toTorus R)) q η (toTorus R x))
        ∂condLaw β (Q.image (toTorus R)) η := by
  let e := imageEquiv Q (toTorus R) (fun _ hx _ hy => hi
    (site_mem_patch (Or.inl hx)) (site_mem_patch (Or.inl hy)))
  have he (x : Q) : (e x : Site R R) = toTorus R x := rfl
  have hcond := Bg.CondLawTransport.proof n 0 0 R R β Q _ (toTorus R) e he
    (fun _ hx _ hy => hi (site_mem_patch hx) (site_mem_patch hy))
    (fun i x _ => toTorus_add_step R x i) (η ∘ toTorus R) η (fun _ _ => rfl)
  have hrel : Continuous (fun (q : Config Q n) (y : Q.image (toTorus R)) => q (e.symm y)) :=
    continuous_pi fun _ => continuous_apply _
  have hf : Continuous
      (fun q : Config (Q.image (toTorus R)) n =>
        f (fun x : A => glue (Q.image (toTorus R)) q η (toTorus R x))) :=
    f.continuous.comp (continuous_pi fun x =>
      (continuous_apply (toTorus R x)).comp (continuous_glue _ η))
  rw [Bg.condUpdate, integral_map (continuous_glue Q _).measurable.aemeasurable
    (cylinder f).continuous.aestronglyMeasurable, ← hcond,
    integral_map hrel.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun q =>
    congrArg f (funext fun x => (glue_toTorus hi he η q x).symm))

private theorem torus_updateTest {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    {A : Finset (Site 0 0)} (Q : Finset (Site 0 0)) (s : Sph n) (f : C(Config A n, ℝ))
    (hi : Set.InjOn (toTorus R) (patch A Q : Set (Site 0 0))) :
    (∫ η, updateTest hn β Q s f (fun x : patch A Q => η (toTorus R x)) ∂torusLaw β R R n) =
      ∫ η, f (fun x : A => η (toTorus R x)) ∂torusLaw β R R n := by
  have := isProbabilityMeasure_torusLaw hn β R R
  let F (q : Config (Site R R) n) := f (fun x : A => q (toTorus R x))
  have hF : Continuous F := f.continuous.comp (continuous_pi fun _ => continuous_apply _)
  have hInt : Integrable F (torusLaw β R R n) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S := Q.image (toTorus R)
  have hInv := (Bg.TorusDisintegration.proof n hn β R R).2 S
  have hFub := (Bg.CondLawFubini.proof n R R hn β (torusLaw β R R n) S hInv ℝ F hInt).2.2
  rw [← hFub]
  exact integral_congr_ae (.of_forall fun η =>
    (integral_updateTest hn β Q s f (η ∘ toTorus R)).trans (update_toTorus β Q f hi η))

private theorem plane_update_integral {n : ℕ} (hn : 0 < n) {β : ℝ}
    {μ : Measure (Config (Site 0 0) n)} (hμ : IsPlaneLimit β μ)
    (Q A : Finset (Site 0 0)) (s : Sph n) (f : C(Config A n, ℝ)) :
    (∫ η, (∫ q, cylinder f q ∂Bg.condUpdate β Q η) ∂μ) = ∫ q, cylinder f q ∂μ := by
  have ht := hμ (patch A Q) (updateTest hn β Q s f)
  have he := eventually_injOn_toTorus (patch A Q)
  have ht' := ht.congr' (he.mono fun R hR => torus_updateTest hn β Q s f hR)
  have h := tendsto_nhds_unique ht' (hμ A f)
  change (∫ η, updateTest hn β Q s f ((patch A Q).restrict η) ∂μ) =
    ∫ q, cylinder f q ∂μ at h
  simpa only [integral_updateTest] using h

private theorem update_marginal {n : ℕ} (hn : 0 < n) {β : ℝ}
    {μ : Measure (Config (Site 0 0) n)} [IsProbabilityMeasure μ] (hμ : IsPlaneLimit β μ)
    (Q : Finset (Site 0 0)) (s : Sph n)
    (K : Kernel (Config (Site 0 0) n) (Config (Site 0 0) n)) [IsMarkovKernel K]
    (hK : ∀ η, K η = Bg.condUpdate β Q η) (A : Finset (Site 0 0)) :
    (K ∘ₘ μ).map A.restrict = μ.map A.restrict := by
  have hm := Finset.measurable_restrict (X := fun _ : Site 0 0 => Sph n) A
  have : IsProbabilityMeasure ((K ∘ₘ μ).map A.restrict) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map A.restrict) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : Continuous (f : Config A n → ℝ) := f.continuous
  let F := cylinder ⟨f, hf⟩
  change (∫ q, f q ∂(K ∘ₘ μ).map A.restrict) = ∫ q, f q ∂μ.map A.restrict
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ q, F q ∂(K ∘ₘ μ)) = ∫ q, F q ∂μ
  have hInt : Integrable F ((K ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hInt]
  simpa only [Kernel.const_apply, hK] using plane_update_integral hn hμ Q A s ⟨f, hf⟩

end PlaneGibbs
theorem PlaneGibbs.proof : PlaneGibbs.Stmt := by
  intro n hn β _ μ hμ
  have hn' : 0 < n := by omega
  have hProb := PlaneProbability.proof n hn' β μ hμ
  refine ⟨hProb, fun Q => ?_⟩
  have := isProbabilityMeasure_sphUnif hn'
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphUnif n)
  obtain ⟨K, hK, hKe⟩ := Bg.CondUpdateKernel.proof n 0 0 hn' β Q
  have hMarg : IsProjectiveLimit (K ∘ₘ μ) (fun A : Finset (Site 0 0) => μ.map A.restrict) :=
    PlaneGibbs.update_marginal hn' hμ Q s K hKe
  have hSelf : IsProjectiveLimit μ (fun A : Finset (Site 0 0) => μ.map A.restrict) :=
    fun _ => rfl
  have (A : Finset (Site 0 0)) : IsFiniteMeasure (μ.map A.restrict) := inferInstance
  have hEq := hMarg.unique hSelf
  change μ.bind (fun η => K η) = μ at hEq
  simpa only [hKe] using hEq

end SigmaModel
