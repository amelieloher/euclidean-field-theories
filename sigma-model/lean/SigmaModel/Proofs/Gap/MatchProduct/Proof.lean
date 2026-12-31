module

public import SigmaModel.Statements.Gap.Trials
import SigmaModel.Proofs.Gap.Annulus.Mass
import SigmaModel.Proofs.Gap.MatchProduct.Density

/-!
# GapMatchProduct

Successive reveals: the lower bounds of the common masses multiply, P2:L6074–6083.

The marginal on a free set `U` of the law given `q` on `P` has the mass ratio as density. The
density on `U ∪ T` is the density on `U` times the density on `T` given `P ∪ U`, so the integral
of the minimum of the two densities loses at most the factor `a i` at the `i`-th reveal. The
hypothesis holds at all assignments, so no null sets arise.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapMatchProduct

open Gap GapAnnulus

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

/-- The density of the marginal on `U` of the law given `q` on `P`, read on a full array. -/
private noncomputable def dens (v : VertexLaw X) (U P : v.Sites) (q x : v.Array) : ℝ≥0∞ :=
  ENNReal.ofReal (ratio v U P q x)

/-- The common mass on `U` of the laws given `q` and `q'` on `P`. -/
private noncomputable def common (v : VertexLaw X) (U P : v.Sites) (q q' : v.Array) : ℝ≥0∞ :=
  ∫⁻ x, min (dens v U P q x) (dens v U P q' x) ∂Measure.pi (fun _ => v.base)

private theorem measurable_dens (U P : v.Sites) (q : v.Array) : Measurable (dens v U P q) :=
  (measurable_ratio U P q).ennreal_ofReal

/-- The total variation of two marginals and the common mass of their densities. -/
private theorem tv_common (h : Bounded v) {U P : v.Sites} (hUP : Disjoint U P)
    (q q' : v.Array) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Bg.tv (marginal (v.given P q) U) (marginal (v.given P q') U) ≤ ENNReal.ofReal (1 - a) ↔
      ENNReal.ofReal a ≤ common v U P q q' := by
  let ext : (U → X) → v.Array := fun z i => if hi : i ∈ U then z ⟨i, hi⟩ else q i
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ U
    · simpa only [ext, dite_eq_left hi] using measurable_pi_apply (⟨i, hi⟩ : U)
    · simp only [ext, dite_eq_right hi, measurable_const]
  have hR : Measurable fun x : v.Array => U.restrict x := Finset.measurable_restrict U
  have hm : ∀ r : v.Array, Measurable fun z => dens v U P r (ext z) :=
    fun r => (measurable_dens U P r).comp hext
  have hfull : ∀ (r x : v.Array), dens v U P r (ext (U.restrict x)) = dens v U P r x :=
    fun r x => congrArg ENNReal.ofReal (ratio_congr fun i hi => by simp [ext, hi])
  have hmarg : ∀ r : v.Array, marginal (v.given P r) U =
      (Measure.pi fun _ : U => v.base).withDensity (fun z => dens v U P r (ext z)) :=
    fun r => h.marginal_given hUP r q
  have hone : ∀ r : v.Array, ∫⁻ z, dens v U P r (ext z) ∂(Measure.pi fun _ : U => v.base) = 1 := by
    intro r
    have := h.isProbability_given P r
    have hprob : IsProbabilityMeasure (marginal (v.given P r) U) :=
      (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmarg r]
    exact measure_univ
  have hcommon : ∫⁻ z, min (dens v U P q (ext z)) (dens v U P q' (ext z))
      ∂(Measure.pi fun _ : U => v.base) = common v U P q q' := by
    rw [← map_restrict_base v U, lintegral_map ((hm q).min (hm q')) hR]
    simp only [hfull, common]
  rw [hmarg q, hmarg q', ← hcommon]
  exact ⟨le_lintegral_min_of_tv_le (hm q) (hm q') (hone q) (hone q') ha ha1,
    tv_withDensity_le (hm q) (hm q') (hone q) (hone q') ha⟩

private theorem common_empty (h : Bounded v) (P : v.Sites) (q q' : v.Array) :
    common v ∅ P q q' = 1 := by
  obtain ⟨lo, hi, hlo, hb⟩ := h.mass_bounds
  have h1 : ∀ r x : v.Array, dens v ∅ P r x = 1 := by
    intro r x
    have hm : v.mass P (probPatch P r x) = v.mass P r :=
      mass_congr v fun i hi => by simp [probPatch, hi]
    rw [dens, ratio, Finset.empty_union, hm, div_self (hlo.trans_le (hb P r).1).ne',
      ENNReal.ofReal_one]
  simp [common, h1]

/-- The chain rule of the densities: reveal `U`, then `T`. -/
private theorem dens_union (h : Bounded v) (U T P : v.Sites) (q x : v.Array) :
    dens v (U ∪ T) P q x = dens v U P q x * dens v T (P ∪ U) (probPatch P q x) x := by
  obtain ⟨lo, hi, hlo, hb⟩ := h.mass_bounds
  have hpos : ∀ (S : v.Sites) (y : v.Array), 0 < v.mass S y :=
    fun S y => hlo.trans_le (hb S y).1
  have hp : probPatch (P ∪ U) (probPatch P q x) x = probPatch P q x := by
    funext i
    by_cases hP : i ∈ P <;> simp [probPatch, hP]
  have hs : U ∪ T ∪ P = T ∪ (P ∪ U) := by
    rw [Finset.union_comm P U, Finset.union_comm (U ∪ T), Finset.union_comm T,
      Finset.union_comm U P, Finset.union_assoc]
  have hr : ratio v (U ∪ T) P q x =
      ratio v U P q x * ratio v T (P ∪ U) (probPatch P q x) x := by
    simp only [ratio, hp, hs]
    rw [Finset.union_comm U P, mul_comm, div_mul_div_cancel₀ (hpos _ _).ne']
  rw [dens, dens, dens, hr, ENNReal.ofReal_mul]
  exact div_nonneg (hpos _ _).le (hpos _ _).le

private theorem dens_given_congr {T P : v.Sites} {q q' x x' : v.Array}
    (hq : ∀ i ∈ P, q i = q' i) (hx : ∀ i ∈ T, x i = x' i) :
    dens v T P q x = dens v T P q' x' := by
  refine congrArg ENNReal.ofReal ((ratio_congr hx).trans ?_)
  rw [ratio, ratio, Prescribed.patch_eq_of_agree P hq, mass_congr v hq]

/-- One reveal costs at most the factor `a` of the common mass. -/
private theorem common_union (h : Bounded v) {U T P : v.Sites} (hUT : Disjoint U T)
    (q q' : v.Array) (b : ℝ≥0∞)
    (hb : ∀ y : v.Array, b ≤ common v T (P ∪ U) (probPatch P q y) (probPatch P q' y)) :
    b * common v U P q q' ≤ common v (U ∪ T) P q q' := by
  set π : Measure v.Array := Measure.pi fun _ => v.base with hπ
  let F : v.Array → ℝ≥0∞ := fun x => min (dens v (U ∪ T) P q x) (dens v (U ∪ T) P q' x)
  have hF : Measurable F := (measurable_dens _ _ _).min (measurable_dens _ _ _)
  have hp := measurePreserving_patch v U
  have hsplit : common v (U ∪ T) P q q' = ∫⁻ y, ∫⁻ t, F (probPatch U y t) ∂π ∂π := by
    have hFp : Measurable fun p : v.Array × v.Array => F (probPatch U p.1 p.2) :=
      hF.comp hp.measurable
    rw [← lintegral_prod _ hFp.aemeasurable]
    exact (hp.lintegral_comp hF).symm
  have hfac : ∀ (r y t : v.Array), dens v (U ∪ T) P r (probPatch U y t) =
      dens v U P r y * dens v T (P ∪ U) (probPatch P r y) t := by
    intro r y t
    rw [dens_union h]
    congr 1
    · exact congrArg ENNReal.ofReal (ratio_congr fun i hi => by simp [probPatch, hi])
    · refine dens_given_congr (fun i hi => ?_) fun i hi => ?_
      · by_cases hP : i ∈ P
        · simp [probPatch, hP]
        · have hU : i ∈ U := (Finset.mem_union.mp hi).resolve_left hP
          simp [probPatch, hP, hU]
      · simp [probPatch, Finset.disjoint_right.mp hUT hi]
  have hpoint : ∀ y : v.Array, b * min (dens v U P q y) (dens v U P q' y) ≤
      ∫⁻ t, F (probPatch U y t) ∂π := by
    intro y
    have hfin : min (dens v U P q y) (dens v U P q' y) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    refine (mul_le_mul' (hb y) le_rfl).trans ?_
    rw [mul_comm, common, ← hπ, ← lintegral_const_mul' _ _ hfin]
    refine lintegral_mono fun t => ?_
    simp only [F, hfac]
    exact le_min (mul_le_mul' (min_le_left _ _) (min_le_left _ _))
      (mul_le_mul' (min_le_right _ _) (min_le_right _ _))
  have hmin : Measurable fun y => min (dens v U P q y) (dens v U P q' y) :=
    (measurable_dens _ _ _).min (measurable_dens _ _ _)
  rw [hsplit, common, ← hπ, ← lintegral_const_mul _ hmin]
  exact lintegral_mono hpoint

end SigmaModel.GapMatchProduct

namespace SigmaModel

open Gap GapAnnulus GapMatchProduct

/-- `u.gap.reveal`, successive reveals, P2:L6074–6083. -/
theorem GapMatchProduct.proof : GapMatchProduct.Stmt := by
  intro X _ v C c _ _ hinc m S T a ha hT q q' htv
  have h : Bounded v := ⟨C, hinc.1⟩
  have hS : ∀ n ≤ m, Disjoint ((Finset.range n).biUnion T) S := by
    intro n hn
    refine (Finset.disjoint_biUnion_left _ _ _).mpr fun i hi => ?_
    exact (ha i ((Finset.mem_range.mp hi).trans_le hn)).2.2.symm
  have hprod : ∀ n ≤ m, 0 ≤ ∏ i ∈ Finset.range n, a i ∧ ∏ i ∈ Finset.range n, a i ≤ 1 := by
    intro n hn
    have hi : ∀ i ∈ Finset.range n, i < m := fun i hi => (Finset.mem_range.mp hi).trans_le hn
    exact ⟨Finset.prod_nonneg fun i h => (ha i (hi i h)).1,
      Finset.prod_le_one₀ (fun i h => (ha i (hi i h)).1) fun i h => (ha i (hi i h)).2.1⟩
  have hind : ∀ n ≤ m, ENNReal.ofReal (∏ i ∈ Finset.range n, a i) ≤
      common v ((Finset.range n).biUnion T) S q q' := by
    intro n
    induction n with
    | zero => simp [common_empty h]
    | succ n ih =>
      intro hn
      have hnm : n < m := hn
      have hU : (Finset.range (n+1)).biUnion T = (Finset.range n).biUnion T ∪ T n := by
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hUT : Disjoint ((Finset.range n).biUnion T) (T n) := by
        refine (Finset.disjoint_biUnion_left _ _ _).mpr fun i hi => ?_
        have hin := Finset.mem_range.mp hi
        exact hT i (hin.trans hnm) n hnm hin.ne
      have hTP : Disjoint (T n) (S ∪ (Finset.range n).biUnion T) :=
        Finset.disjoint_union_right.mpr ⟨(ha n hnm).2.2.symm, hUT.symm⟩
      have hstep : ∀ y : v.Array, ENNReal.ofReal (a n) ≤
          common v (T n) (S ∪ (Finset.range n).biUnion T) (probPatch S q y) (probPatch S q' y) := by
        intro y
        refine (tv_common h hTP _ _ (ha n hnm).1 (ha n hnm).2.1).mp ?_
        refine htv n hnm _ _ (fun x hx => by simp [probPatch, hx])
          (fun x hx => by simp [probPatch, hx]) fun j hj x hx => ?_
        have hxS : x ∉ S := Finset.disjoint_right.mp (ha j (hj.trans hnm)).2.2 hx
        simp [probPatch, hxS]
      rw [Finset.prod_range_succ, mul_comm, ENNReal.ofReal_mul (ha n hnm).1, hU]
      exact (mul_le_mul' le_rfl (ih hnm.le)).trans (common_union h hUT q q' _ hstep)
  exact (tv_common h (hS m le_rfl) q q' (hprod m le_rfl).1 (hprod m le_rfl).2).mpr
    (hind m le_rfl)

end SigmaModel
