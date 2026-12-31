module

public import SigmaModel.Proofs.Field.Reverse.WindowLaws
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.PiSystem

/-! # Past filtration for FieldMeshTerminal (L8186–L8191)

Extend the finite-dimensional Markov law to all observations up to a fixed time.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SigmaModel.MeshTerminal

open Bg FieldReverse

noncomputable section

variable {R n : ℕ} [NeZero R] {β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}
variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)}

local notation "State" => Config (Site R R) n
local notation "π" => torusLaw β R R n

-- Each test is paired with the gap to the next observation.
private def gaps (s : ℝ≥0) (f : C(State, ℝ)) :
    List (ℝ≥0 × C(State, ℝ)) → List (ℝ≥0 × C(State, ℝ))
  | [] => [(0, f)]
  | (t, g) :: l => (t - s, f) :: gaps t g l

omit [NeZero R] in
private theorem path_gaps (x : ℝ≥0 → State) (s : ℝ≥0) (f : C(State, ℝ))
    (l : List (ℝ≥0 × C(State, ℝ)))
    (hl : l.Pairwise (fun a b => a.1 ≤ b.1)) (hs : ∀ a ∈ l, s ≤ a.1) :
    realPath x s (gaps s f l) = f (x s) * (l.map fun a => a.2 (x a.1)).prod := by
  induction l generalizing s f with
  | nil => simp [gaps, realPath]
  | cons a l ih =>
    obtain ⟨t, g⟩ := a
    obtain ⟨ht, hl⟩ := List.pairwise_cons.mp hl
    rw [gaps, realPath, add_tsub_cancel_of_le (hs _ List.mem_cons_self), ih t g hl ht]
    rfl

omit [NeZero R] in
private theorem iter_gaps (hF : IsProcessFeller Q) (s u : ℝ≥0) (f g : C(State, ℝ))
    (h : ℝ≥0) (l : List (ℝ≥0 × C(State, ℝ))) :
    realIter Q (gaps s f (l ++ [(u, 1), (u + h, g)])) =
      realIter Q (gaps s f (l ++ [(u, Q h g)])) := by
  induction l generalizing s f with
  | nil => simp [gaps, realIter, hF.c0.zero]
  | cons a l ih =>
    obtain ⟨t, b⟩ := a
    simp only [List.cons_append, gaps, realIter, ih]

private theorem sorted_product (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    [IsFiniteMeasure (torusLaw β R R n)]
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (u h : ℝ≥0) (g : C(State, ℝ)) (l : List (ℝ≥0 × C(State, ℝ)))
    (hl : l.Pairwise (fun a b => a.1 ≤ b.1)) (hu : ∀ a ∈ l, a.1 ≤ u) :
    ∫ o, (l.map fun a => a.2 (q a.1 o)).prod * g (q (u + h) o) ∂P =
      ∫ o, (l.map fun a => a.2 (q a.1 o)).prod * Q h g (q u o) ∂P := by
  have hleft : (l ++ [(u, (1 : C(State, ℝ))), (u + h, g)]).Pairwise
      (fun a b => a.1 ≤ b.1) := by
    rw [List.pairwise_append]
    refine ⟨hl, ?_, ?_⟩
    · simp
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hu a ha
      · exact (hu a ha).trans le_self_add
  have hright : (l ++ [(u, Q h g)]).Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [List.pairwise_append]
    exact ⟨hl, by simp, fun a ha b hb => by
      have hb' : b = (u, Q h g) := by simpa using hb
      subst b
      exact hu a ha⟩
  have he := (real_window_law hn hR hβ hq hQ 0
    (gaps 0 1 (l ++ [(u, 1), (u + h, g)]))).trans
    ((congrArg (fun b : C(State, ℝ) => ∫ x, b x ∂π)
      (iter_gaps hF 0 u 1 g h l)).trans
      (real_window_law hn hR hβ hq hQ 0 (gaps 0 1 (l ++ [(u, Q h g)]))).symm)
  have hL (o : Ω) := path_gaps (fun t => q t o) 0 1 _ hleft (fun _ _ => bot_le)
  have hR' (o : Ω) := path_gaps (fun t => q t o) 0 1 _ hright (fun _ _ => bot_le)
  simp only [hL, hR', ContinuousMap.one_apply, one_mul, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at he
  exact he

private theorem past_product (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    [IsFiniteMeasure (torusLaw β R R n)]
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (u h : ℝ≥0) (g : C(State, ℝ)) {j : ℕ} (t : Fin j → ℝ≥0)
    (f : Fin j → C(State, ℝ)) (ht : ∀ i, t i ≤ u) :
    ∫ o, (∏ i, f i (q (t i) o)) * g (q (u + h) o) ∂P =
      ∫ o, (∏ i, f i (q (t i) o)) * Q h g (q u o) ∂P := by
  let obs := List.ofFn fun i => (t i, f i)
  let l := obs.mergeSort fun a b => decide (a.1 ≤ b.1)
  have hp : l.Perm obs := List.mergeSort_perm _ _
  have hl : l.Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa only [l, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : ℝ≥0 × C(State, ℝ) =>
        decide (a.1 ≤ b.1))
        (fun a b c => by simpa using @le_trans ℝ≥0 _ a.1 b.1 c.1)
        (fun a b => by simpa using le_total a.1 b.1) obs)
  have hu : ∀ a ∈ l, a.1 ≤ u := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mp ha)
    exact ht i
  have he (o : Ω) : (l.map fun a => a.2 (q a.1 o)).prod =
      ∏ i, f i (q (t i) o) := by
    simpa only [obs, List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
      (hp.map fun a => a.2 (q a.1 o)).prod_eq
  simpa only [he] using sorted_product hn hR hβ hq hF hQ u h g l hl hu

variable {K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)} [∀ t, IsMarkovKernel (K t)]
variable [IsFiniteMeasure (torusLaw β R R n)]

private theorem finite_past_map (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (u h : ℝ≥0) {j : ℕ} (t : Fin (j + 1) → ℝ≥0)
    (ht : ∀ i, t i ≤ u) (hlast : t (Fin.last j) = u) :
    let A := fun o i => q (t i) o
    P.map (fun o => (A o, q (u + h) o)) =
      (P.map A) ⊗ₘ (K h).comap (fun x : Fin (j + 1) → State => x (Fin.last j))
        (measurable_pi_apply _) := by
  intro A
  have hA : Measurable A := measurable_pi_iff.mpr fun i => hq.measurable _
  have hp := hA.prodMk (hq.measurable (u + h))
  have : IsProbabilityMeasure (P.map A) :=
    ⟨by rw [Measure.map_apply hA MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (fun o => (A o, q (u + h) o))) :=
    ⟨by rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
  intro f g
  have hc : Continuous (fun z : (Fin (j + 1) → State) × State =>
      (∏ i, f i (z.1 i)) * g z.2) := by fun_prop
  have hb : Continuous (fun x : Fin (j + 1) → State =>
      (∏ i, f i (x i)) * Q h g.toContinuousMap (x (Fin.last j))) := by fun_prop
  rw [integral_map hp.aemeasurable hc.measurable.aestronglyMeasurable,
    Measure.integral_compProd (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  calc
    _ = ∫ o, (∏ i, f i (A o i)) * Q h g.toContinuousMap (A o (Fin.last j)) ∂P := by
      simpa only [A, hlast, BoundedContinuousFunction.coe_toContinuousMap] using
        past_product hn hR hβ hq hF hQ u h g.toContinuousMap t
          (fun i => (f i).toContinuousMap) ht
    _ = ∫ x, (∏ i, f i (x i)) * Q h g.toContinuousMap (x (Fin.last j)) ∂P.map A :=
      (integral_map hA.aemeasurable hb.measurable.aestronglyMeasurable).symm
    _ = _ := integral_congr_ae (.of_forall fun x => by
      dsimp only
      rw [integral_const_mul, Kernel.comap_apply, hK]
      rfl)

private theorem finite_past_setIntegral (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (u h : ℝ≥0) {j : ℕ} (t : Fin (j + 1) → ℝ≥0)
    (ht : ∀ i, t i ≤ u) (hlast : t (Fin.last j) = u)
    (g : C(State, ℝ)) (B : Set (Fin (j + 1) → State)) (hB : MeasurableSet B) :
    let A := fun o i => q (t i) o
    ∫ o in A ⁻¹' B, g (q (u + h) o) ∂P =
      ∫ o in A ⁻¹' B, Q h g (q u o) ∂P := by
  intro A
  have hA : Measurable A := measurable_pi_iff.mpr fun i => hq.measurable _
  have hp := hA.prodMk (hq.measurable (u + h))
  let F := fun z : (Fin (j + 1) → State) × State => B.indicator (fun _ => g z.2) z.1
  have hFmeas : Measurable F := by
    change Measurable ((Prod.fst ⁻¹' B).indicator (fun z => g z.2))
    exact (g.continuous.measurable.comp measurable_snd).indicator
      (measurable_fst hB)
  have hbound : ∀ z, ‖F z‖ ≤ ‖g‖ := by
    intro z
    by_cases hz : z.1 ∈ B
    · simpa [F, hz] using g.norm_coe_le_norm z.2
    · simp [F, hz]
  have he := congrArg (fun ν => ∫ z, F z ∂ν)
    (finite_past_map hn hR hβ hq hF hQ hK u h t ht hlast)
  dsimp only at he
  rw [integral_map hp.aemeasurable hFmeas.aestronglyMeasurable,
    Measure.integral_compProd (Integrable.of_bound hFmeas.aestronglyMeasurable _
      (.of_forall hbound))] at he
  have hinner (x : Fin (j + 1) → State) :
      (∫ y, F (x, y) ∂(K h).comap (fun x => x (Fin.last j))
        (measurable_pi_apply _) x) =
        B.indicator (fun x => Q h g (x (Fin.last j))) x := by
    rw [Kernel.comap_apply]
    by_cases hx : x ∈ B
    · simp [F, hx, hK]
    · simp [F, hx]
  simp_rw [hinner] at he
  have hm : Measurable (B.indicator (fun x => Q h g (x (Fin.last j)))) := by
    apply Measurable.indicator _ hB
    exact (Q h g).continuous.measurable.comp (measurable_pi_apply (Fin.last j))
  rw [integral_map hA.aemeasurable hm.aestronglyMeasurable] at he
  have hL : (fun o => F (A o, q (u + h) o)) =
      (A ⁻¹' B).indicator (fun o => g (q (u + h) o)) := rfl
  have hR' : (fun o => B.indicator (fun x => Q h g (x (Fin.last j))) (A o)) =
      (A ⁻¹' B).indicator (fun o => Q h g (q u o)) := by
    funext o
    simp only [A, hlast, Set.indicator, Set.mem_preimage]
    rfl
  rw [hL, hR', integral_indicator (hA hB), integral_indicator (hA hB)] at he
  exact he

private theorem cylinder_setIntegral (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (u h : ℝ≥0) (g : C(State, ℝ)) (S : Set Ω)
    (hS : S ∈ piiUnionInter (fun t =>
      {s | MeasurableSet[MeasurableSpace.comap (q t) inferInstance] s}) (Set.Iic u)) :
    ∫ o in S, g (q (u + h) o) ∂P = ∫ o in S, Q h g (q u o) ∂P := by
  classical
  obtain ⟨J, hJ, f, hf, rfl⟩ := hS
  let e := J.equivFin.symm
  let t : Fin (J.card + 1) → ℝ≥0 :=
    Fin.lastCases u (fun i => (e i).val)
  have ht (i : Fin (J.card + 1)) : t i ≤ u := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [t]
    · simpa [t] using hJ (e i).property
  have hlast : t (Fin.last J.card) = u := Fin.lastCases_last
  have hh (i : Fin J.card) : ∃ B : Set State, MeasurableSet B ∧
      q (e i).val ⁻¹' B = f (e i).val :=
    MeasurableSpace.measurableSet_comap.mp (hf _ (e i).property)
  choose B hB hpre using hh
  let D : Set (Fin (J.card + 1) → State) := ⋂ i : Fin J.card,
    (fun x => x i.castSucc) ⁻¹' B i
  have hD : MeasurableSet D :=
    MeasurableSet.iInter fun i => measurable_pi_apply i.castSucc (hB i)
  have he : (fun o i => q (t i) o) ⁻¹' D = ⋂ i ∈ J, f i := by
    ext o
    simp only [D, Set.mem_preimage, Set.mem_iInter, t, Fin.lastCases_castSucc]
    constructor
    · intro ho i hi
      have hh := ho (e.symm ⟨i, hi⟩)
      rw [← Set.mem_preimage, hpre] at hh
      simpa using hh
    · intro ho i
      rw [← Set.mem_preimage, hpre]
      exact ho _ (e i).property
  simpa only [he] using finite_past_setIntegral hn hR hβ hq hF hQ hK u h t ht
    hlast g D hD

/-- Markov transition tested on the entire sigma-algebra of the observations up to time u. -/
theorem past_setIntegral (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (u h : ℝ≥0) (g : C(State, ℝ)) (S : Set Ω)
    (hS : MeasurableSet[⨆ (t : ℝ≥0) (_ : t ≤ u),
      MeasurableSpace.comap (q t) inferInstance] S) :
    ∫ o in S, g (q (u + h) o) ∂P = ∫ o in S, Q h g (q u o) ∂P := by
  let m := fun t => MeasurableSpace.comap (q t) inferInstance
  have hm : (⨆ t ∈ Set.Iic u, m t) ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun t _ => (hq.measurable t).comap_le
  let A := piiUnionInter (fun t => {s | MeasurableSet[m t] s}) (Set.Iic u)
  have hgen : (⨆ t ∈ Set.Iic u, m t) = MeasurableSpace.generateFrom A :=
    (generateFrom_piiUnionInter_measurableSet m (Set.Iic u)).symm
  have hπ : IsPiSystem A :=
    isPiSystem_piiUnionInter _ (fun t => (m t).isPiSystem_measurableSet) _
  have hi : Integrable (fun o => g (q (u + h) o)) P :=
    Integrable.of_bound (g.continuous.measurable.comp
      (hq.measurable _)).aestronglyMeasurable _ (.of_forall fun _ => g.norm_coe_le_norm _)
  have hj : Integrable (fun o => Q h g (q u o)) P :=
    Integrable.of_bound ((Q h g).continuous.measurable.comp
      (hq.measurable _)).aestronglyMeasurable _ (.of_forall fun _ => (Q h g).norm_coe_le_norm _)
  have hbasic (s : Set Ω) (hs : s ∈ A) :=
    cylinder_setIntegral hn hR hβ hq hF hQ hK u h g s hs
  have hwhole : Set.univ ∈ A := by
    refine ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩
  refine @MeasurableSpace.induction_on_inter Ω (⨆ t ∈ Set.Iic u, m t)
    (fun s _ => (∫ o in s, g (q (u + h) o) ∂P) =
      ∫ o in s, Q h g (q u o) ∂P) A hgen hπ (by simp)
    (fun s hs => hbasic s hs) ?_ ?_ S hS
  · intro s hs he
    rw [setIntegral_compl (hm _ hs) hi, setIntegral_compl (hm _ hs) hj, he]
    simpa only [Measure.restrict_univ] using
      congrArg (fun x : ℝ => x - ∫ o in s, Q h g (q u o) ∂P) (hbasic _ hwhole)
  · intro s hd hs he
    rw [integral_iUnion (fun i => hm _ (hs i)) hd hi.integrableOn,
      integral_iUnion (fun i => hm _ (hs i)) hd hj.integrableOn]
    simp_rw [he]

end

end SigmaModel.MeshTerminal


