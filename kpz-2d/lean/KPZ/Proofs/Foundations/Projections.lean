module

public import KPZ.Statements.Foundations.GeneralProbability
import Mathlib.Probability.Independence.Integration
import KPZ.Proofs.Foundations.Projections.Grouping

/-!
# Conditional projections of independent σ-algebras

The projection identity used in Step 2 of the grouping argument follows by testing
against intersections of events in the common and the additional coordinates.
The grouping and Efron–Stein bounds then follow from the finite projection
induction on real L². Each squared integral is the squared norm of an L² vector.
-/

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal InnerProductSpace BigOperators

namespace KPZ.Foundations

private theorem sup_eq_generateFrom_inter {Ω : Type} (m n : MeasurableSpace Ω) :
    m ⊔ n = generateFrom (Set.image2 (· ∩ ·)
      {s | MeasurableSet[m] s} {t | MeasurableSet[n] t}) := by
  refine le_antisymm (sup_le ?_ ?_) (generateFrom_le ?_)
  · intro s hs
    exact measurableSet_generateFrom ⟨s, hs, Set.univ, MeasurableSet.univ, Set.inter_univ s⟩
  · intro t ht
    exact measurableSet_generateFrom ⟨Set.univ, MeasurableSet.univ, t, ht, Set.univ_inter t⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact ((show m ≤ m ⊔ n from le_sup_left) s hs).inter
      ((show n ≤ m ⊔ n from le_sup_right) t ht)

private theorem setIntegral_inter_indep {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hn : n ≤ mΩ) (hind : Indep n m P)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    {s t : Set Ω} (hs : MeasurableSet[m] s) (ht : MeasurableSet[n] t) :
    ∫ ω in s ∩ t, f ω ∂P = P.real t * ∫ ω in s, f ω ∂P := by
  have hid : @Measurable Ω Ω mΩ m id := by
    rw [measurable_iff_comap_le, comap_id]
    exact hm
  have hcomp : @AEStronglyMeasurable Ω ℝ _ m m (s.indicator f) (@Measure.map Ω Ω mΩ m id P) :=
    (hf.indicator hs).aestronglyMeasurable
  have h := @Indep.setIntegral_eq_mul Ω Ω n mΩ P m id t hn (s.indicator f)
    (by simpa only [comap_id] using hind) ⟨id, hid, Filter.EventuallyEq.rfl⟩ ht hcomp
  simp only [id_eq] at h
  rw [setIntegral_indicator (hm s hs), integral_indicator (hm s hs), Set.inter_comm] at h
  exact h

public theorem condExpIndepProjection : CondExpIndepProjection.Stmt := by
  intro Ω ι mΩ P _ X hX G hG hInd S T
  let M := fun U : Set ι => ⨆ i ∈ U, G i
  have hle (U : Set ι) : M U ≤ mΩ := iSup_le fun i => iSup_le fun _ => hG i
  have hmono : Monotone M := fun _ _ h => iSup_mono fun _ => iSup_mono' fun hi => ⟨h hi, le_rfl⟩
  have hST : T = (S ∩ T) ∪ (T \ S) := by
    ext i
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsplit : M T = M (S ∩ T) ⊔ M (T \ S) := by
    conv_lhs => rw [hST]
    exact iSup_union
  have hdis : Disjoint (T \ S) S := Set.disjoint_left.mpr fun _ h h' => h.2 h'
  have hind := indep_iSup_of_disjoint hG hInd hdis
  let Y := condExp (M S) P X
  let Z := condExp (M (S ∩ T)) P X
  have hY : Integrable Y P := integrable_condExp
  have hZ : Integrable Z P := integrable_condExp
  change condExp (M T) P Y =ᵐ[P] Z
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (hle T) hY (fun _ _ _ => hZ.integrableOn)
    (fun s hs _ => ?_) (stronglyMeasurable_condExp.mono (hmono Set.inter_subset_right)).aestronglyMeasurable
  have hgen := hsplit.trans (sup_eq_generateFrom_inter (M (S ∩ T)) (M (T \ S)))
  refine @MeasurableSpace.induction_on_inter Ω (M T) (C := fun s _ =>
    ∫ x in s, Z x ∂P = ∫ x in s, Y x ∂P) _ hgen ?_ (by simp) ?_ ?_ ?_ s hs
  · intro s hs t ht _
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    obtain ⟨c, hc, d, hd, rfl⟩ := ht
    exact ⟨a ∩ c, (show MeasurableSet[M (S ∩ T)] a from ha).inter hc,
      b ∩ d, (show MeasurableSet[M (T \ S)] b from hb).inter hd,
      by ext x; simp only [Set.mem_inter_iff]; tauto⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have haS := hmono Set.inter_subset_left a ha
    rw [setIntegral_inter_indep (hle (S ∩ T)) (hle (T \ S))
        (fun a b ha hb => hind a b ha (hmono Set.inter_subset_left b hb)) stronglyMeasurable_condExp ha hb,
      setIntegral_inter_indep (hle S) (hle (T \ S)) hind stronglyMeasurable_condExp haS hb,
      setIntegral_condExp (hle (S ∩ T)) hX ha, setIntegral_condExp (hle S) hX haS]
  · intro a ha ih
    rw [setIntegral_compl (hle T a ha) hZ, setIntegral_compl (hle T a ha) hY, ih]
    rw [integral_condExp (hle (S ∩ T)), integral_condExp (hle S)]
  · intro f hd hm ih
    rw [integral_iUnion (fun i => hle T _ (hm i)) hd hZ.integrableOn,
      integral_iUnion (fun i => hle T _ (hm i)) hd hY.integrableOn]
    exact tsum_congr ih

section Energy

variable {Ω ι : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [DecidableEq ι]

private abbrev retained (G : ι → MeasurableSpace Ω) (B : Finset ι) : MeasurableSpace Ω :=
  ⨆ i ∉ B, G i

omit [DecidableEq ι] in
private theorem retained_le {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) : retained G B ≤ mΩ :=
  iSup_le fun i => iSup_le fun _ => hG i

private noncomputable def project {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P :=
  (lpMeas ℝ ℝ (retained G B) 2 P).subtype.comp
    (condExpL2 ℝ ℝ (retained_le hG B)).toLinearMap

omit [DecidableEq ι] in
private theorem project_ae {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) (u : Lp ℝ 2 P) :
    project hG B u =ᵐ[P] condExp (retained G B) P u := by
  have hu := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) (retained_le hG B)
  rw [Lp.toLp_coeFn] at hu
  exact hu

private theorem project_union {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (hInd : iIndep G P) (A B : Finset ι) (u : Lp ℝ 2 P) :
    project hG A (project hG B u) = project hG (A ∪ B) u := by
  have h := condExpIndepProjection Ω ι P u ((Lp.memLp u).integrable one_le_two)
    G hG hInd {i | i ∉ B} {i | i ∉ A}
  have hs : {i | i ∉ B} ∩ {i | i ∉ A} = {i | i ∉ A ∪ B} := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, not_or, and_comm]
  rw [hs] at h
  exact Lp.ext ((project_ae hG A _).trans
    ((condExp_congr_ae (project_ae hG B u)).trans
      (h.trans (project_ae hG (A ∪ B) u).symm)))

omit [DecidableEq ι] in
private theorem project_empty {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    {X : Ω → ℝ} (hX : MemLp X 2 P) (hXm : AEStronglyMeasurable[⨆ i, G i] X P) :
    project hG ∅ (hX.toLp X) = hX.toLp X := by
  have hm : retained G ∅ = ⨆ i, G i := by simp [retained]
  have h := condExp_of_aestronglyMeasurable' (retained_le hG ∅) (hm.symm ▸ hXm)
    (hX.integrable one_le_two)
  exact Lp.ext ((project_ae hG ∅ _).trans
    ((condExp_congr_ae hX.coeFn_toLp).trans (h.trans hX.coeFn_toLp.symm)))

omit [IsProbabilityMeasure P] in
private theorem norm_sq_eq_integral {u : Lp ℝ 2 P} {f : Ω → ℝ} (h : u =ᵐ[P] f) :
    ‖u‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  simp only [Real.inner_apply, hω, pow_two]

omit [DecidableEq ι] in
private theorem residual_ae {G : ι → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ)
    (B : Finset ι) {u : Lp ℝ 2 P} {f : Ω → ℝ} (h : u =ᵐ[P] f) :
    ((LinearMap.id - project (P := P) hG B : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P) u) =ᵐ[P] f - condExp (retained G B) P f :=
  (Lp.coeFn_sub u (project hG B u)).trans
    (h.sub ((project_ae hG B u).trans (condExp_congr_ae h)))

omit mΩ [DecidableEq ι] in
private theorem retained_singleton (G : ι → MeasurableSpace Ω) (j : ι) :
    retained G {j} = ⨆ i ≠ j, G i := by simp only [retained, Finset.mem_singleton]

omit mΩ in
private theorem retained_erase (G : ι → MeasurableSpace Ω) (B : Finset ι) (j : ι) :
    retained G (B.erase j) = ⨆ (i) (_ : i ∉ B ∨ i = j), G i := by
  simp only [retained, Finset.mem_erase, not_and_or, not_ne_iff, or_comm]

end Energy

public theorem energyGrouping : EnergyGrouping.Stmt := by
  classical
  intro Ω ι mΩ _ P _ X hX G hG hInd hXm B
  have h := (projection_group_bounds (project (P := P) hG) (project_union hG hInd)
    (fun A _ _ => inner_condExpL2_left_eq_right (retained_le hG A))
    B (hX.toLp X) (project_empty hG hX hXm)).2
  have hnorm (A : Finset ι) := norm_sq_eq_integral (residual_ae hG A hX.coeFn_toLp)
  have hnorm₂ (A C : Finset ι) :=
    norm_sq_eq_integral (residual_ae hG A (residual_ae hG C hX.coeFn_toLp))
  simp only [hnorm, hnorm₂, retained_singleton, retained_erase, Pi.sub_apply] at h
  exact h

public theorem efronStein : EfronStein.Stmt := by
  classical
  intro Ω ι mΩ _ P _ X hX G hG hInd hXm
  have h := (projection_group_bounds (project (P := P) hG) (project_union hG hInd)
    (fun A _ _ => inner_condExpL2_left_eq_right (retained_le hG A))
    Finset.univ (hX.toLp X) (project_empty hG hX hXm)).1
  have hnorm (A : Finset ι) := norm_sq_eq_integral (residual_ae hG A hX.coeFn_toLp)
  simp only [hnorm, retained_singleton, Pi.sub_apply] at h
  have hbot : retained G Finset.univ = ⊥ := by simp [retained]
  rw [hbot, condExp_bot] at h
  rwa [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]

end KPZ.Foundations
