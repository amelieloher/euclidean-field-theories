module

public import SigmaModel.Proofs.Field.Reverse.WindowLaws
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Conditional transitions on the full observation history (L8205–L8234).

The finite-dimensional laws extend to the sigma-algebra of all observations
up to a deterministic time. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

variable {n R : ℕ} [NeZero R] {β : ℝ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

local notation "State" => Config (Site R R) n
local notation "π" => torusLaw β R R n

open Bg FieldReverse

variable [IsFiniteMeasure (torusLaw β R R n)]
variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ]
  C(Config (Site R R) n, ℝ)}
variable {K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)} [∀ t, IsMarkovKernel (K t)]

private def observations (s t : ℝ≥0) (g : C(State, ℝ)) :
    List (ℝ≥0 × C(State, ℝ)) → List (ℝ≥0 × C(State, ℝ))
  | [] => [(t - s, 1), (0, g)]
  | (u, f) :: l => (u - s, 1) :: attachFirst f (observations u t g l)
where
  attachFirst (f : C(State, ℝ)) :
      List (ℝ≥0 × C(State, ℝ)) → List (ℝ≥0 × C(State, ℝ))
    | [] => []
    | (v, a) :: l => (v, f * a) :: l

omit [NeZero R] in
private theorem observations_nonempty (s t : ℝ≥0) (g : C(State, ℝ))
    (l : List (ℝ≥0 × C(State, ℝ))) :
    observations s t g l ≠ [] := by
  cases l <;> simp [observations]

omit [NeZero R] in
private theorem path_attach (x : ℝ≥0 → State) (s : ℝ≥0)
    (f : C(State, ℝ)) (l : List (ℝ≥0 × C(State, ℝ))) (hl : l ≠ []) :
    realPath x s (observations.attachFirst f l) = f (x s) * realPath x s l := by
  cases l with
  | nil => contradiction
  | cons a l =>
    simp [observations.attachFirst, realPath, mul_assoc]

omit [NeZero R] in
private theorem iter_attach (Q : ℝ≥0 → C(State, ℝ) →L[ℝ] C(State, ℝ))
    (f : C(State, ℝ)) (l : List (ℝ≥0 × C(State, ℝ)))
    (hl : l ≠ []) :
    realIter Q (observations.attachFirst f l) = f * realIter Q l := by
  cases l with
  | nil => contradiction
  | cons a l => simp [observations.attachFirst, realIter, mul_assoc]

omit [NeZero R] in
private theorem path_observations (x : ℝ≥0 → State) (s t : ℝ≥0)
    (g : C(State, ℝ)) (l : List (ℝ≥0 × C(State, ℝ)))
    (hs : s ≤ t) (hl : l.Pairwise (fun a b => a.1 ≤ b.1))
    (hlo : ∀ p ∈ l, s ≤ p.1) (hhi : ∀ p ∈ l, p.1 ≤ t) :
    realPath x s (observations s t g l) =
      (l.map fun p => p.2 (x p.1)).prod * g (x t) := by
  induction l generalizing s with
  | nil => simp [observations, realPath, add_tsub_cancel_of_le hs]
  | cons a l ih =>
    have ha := hlo a (by simp)
    have hb := hhi a (by simp)
    rw [observations, realPath, add_tsub_cancel_of_le ha,
      path_attach x _ _ _ (observations_nonempty a.1 t g l),
      ih a.1 hb (List.pairwise_cons.mp hl).2 (List.pairwise_cons.mp hl).1
        (fun p hp => hhi p (by simp [hp]))]
    simp [mul_assoc]

omit [NeZero R] in
private theorem iter_observations (Q : ℝ≥0 → C(State, ℝ) →L[ℝ] C(State, ℝ)) (hQ : IsProcessFeller Q)
    (s t h : ℝ≥0) (g : C(State, ℝ)) (l : List (ℝ≥0 × C(State, ℝ)))
    (hs : s ≤ t) (hlo : ∀ p ∈ l, p.1 ≤ t) :
    realIter Q (observations s (t + h) g (l ++ [(t, 1)])) =
      realIter Q (observations s t (Q h g) (l ++ [(t, 1)])) := by
  induction l generalizing s with
  | nil =>
    simp [observations, observations.attachFirst, realIter, hQ.c0.zero,
      add_tsub_cancel_left]
  | cons a l ih =>
    simp only [List.cons_append, observations, realIter]
    rw [iter_attach Q, iter_attach Q, ih a.1 (hlo a (by simp))
      (fun p hp => hlo p (by simp [hp]))]
    all_goals apply observations_nonempty

private theorem finite_past_test (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (s h : ℝ≥0) {j : ℕ} (t : Fin j → ℝ≥0) (ht : ∀ i, t i ≤ s)
    (f : Fin j → C(State, ℝ)) (g : C(State, ℝ)) :
    ∫ o, (∏ i, f i (q (t i) o)) * g (q (s + h) o) ∂P =
      ∫ o, (∏ i, f i (q (t i) o)) * Q h g (q s o) ∂P := by
  let tests := List.ofFn fun i => (t i, f i)
  let l := tests.mergeSort fun a b => decide (a.1 ≤ b.1)
  have hp : l.Perm tests := List.mergeSort_perm _ _
  have hs : l.Pairwise (fun a b => a.1 ≤ b.1) := by
    unfold l
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort
        (le := fun a b : ℝ≥0 × C(State, ℝ) => decide (a.1 ≤ b.1))
        (fun a b c => by simpa only [decide_eq_true_eq] using @le_trans ℝ≥0 _ a.1 b.1 c.1)
        (fun a b => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total a.1 b.1)
        tests)
  have hb (a) (ha : a ∈ l) : a.1 ≤ s := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mp ha)
    exact ht i
  let l' := l ++ [(s, (1 : C(State, ℝ)))]
  have hs' : l'.Pairwise (fun a b => a.1 ≤ b.1) := by
    simp [l', List.pairwise_append, hs]
    exact fun a b h => hb (a, b) h
  have hb' (a) (ha : a ∈ l') : a.1 ≤ s := by
    rcases List.mem_append.mp ha with ha | ha
    · exact hb _ ha
    · simpa using congrArg Prod.fst (List.mem_singleton.mp ha) ▸ (le_refl s)
  have hprod (o : Ω) : (l'.map fun p => p.2 (q p.1 o)).prod =
      ∏ i, f i (q (t i) o) := by
    simp only [l', List.map_append, List.prod_append, List.map_singleton,
      List.prod_cons, List.prod_nil, ContinuousMap.one_apply, mul_one]
    simpa [tests, List.map_ofFn, List.prod_ofFn] using
      (hp.map fun p => p.2 (q p.1 o)).prod_eq
  have he (u : ℝ≥0) (hu : s ≤ u) (a : C(State, ℝ)) :
      ∫ o, realPath (fun t => q t o) 0 (observations 0 u a l') ∂P =
        ∫ o, (∏ i, f i (q (t i) o)) * a (q u o) ∂P := by
    apply integral_congr_ae
    exact .of_forall fun o => by
      change realPath (fun t => q t o) 0 (observations 0 u a l') = _
      rw [path_observations _ 0 _ _ _ bot_le hs' (fun _ _ => bot_le)
        (fun p hp => (hb' p hp).trans hu), hprod]
  rw [← he (s + h) (by simp) g, ← he s le_rfl (Q h g),
    real_window_law hn hR hβ hq hQ, real_window_law hn hR hβ hq hQ,
    iter_observations Q hF 0 s h g l bot_le hb]

private theorem finite_past_map (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (s h : ℝ≥0) {j : ℕ} (t : Fin (j + 1) → ℝ≥0) (ht : ∀ i, t i ≤ s)
    (hlast : t (Fin.last j) = s) :
    let A := fun o i => q (t i) o
    P.map (fun o => (A o, q (s + h) o)) =
      (P.map A) ⊗ₘ (K h).comap (fun x : Fin (j + 1) → State => x (Fin.last j))
        (measurable_pi_apply _) := by
  intro A
  have hA : Measurable A := measurable_pi_iff.mpr fun i => hq.measurable _
  have hp := hA.prodMk (hq.measurable (s + h))
  have : IsProbabilityMeasure (P.map A) :=
    ⟨by rw [Measure.map_apply hA MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (fun o => (A o, q (s + h) o))) :=
    ⟨by rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
  intro f g
  have hc : Continuous (fun z : (Fin (j + 1) → State) × State =>
      (∏ i, f i (z.1 i)) * g z.2) := by fun_prop
  have hb : Continuous (fun x : Fin (j + 1) → State =>
      (∏ i, f i (x i)) * Q h g.toContinuousMap (x (Fin.last j))) := by fun_prop
  rw [integral_map hp.aemeasurable hc.measurable.aestronglyMeasurable,
    Measure.integral_compProd
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc
    _ = ∫ o, (∏ i, f i (A o i)) * Q h g.toContinuousMap (A o (Fin.last j)) ∂P := by
      simp only [A, hlast]
      exact finite_past_test hn hR hβ hq hF hQ s h t ht
        (fun i => (f i).toContinuousMap) g.toContinuousMap
    _ = ∫ x, (∏ i, f i (x i)) * Q h g.toContinuousMap (x (Fin.last j)) ∂P.map A :=
      (integral_map hA.aemeasurable hb.measurable.aestronglyMeasurable).symm
    _ = _ := integral_congr_ae (.of_forall fun x => by
      dsimp only
      rw [integral_const_mul, Kernel.comap_apply, hK]
      rfl)

private theorem finite_past_integral (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (s h : ℝ≥0) {j : ℕ} (t : Fin (j + 1) → ℝ≥0) (ht : ∀ i, t i ≤ s)
    (hlast : t (Fin.last j) = s) (g : C(State, ℝ))
    (B : Set (Fin (j + 1) → State)) (hB : MeasurableSet B) :
    ∫ o in (fun o i => q (t i) o) ⁻¹' B, g (q (s + h) o) ∂P =
      ∫ o in (fun o i => q (t i) o) ⁻¹' B, Q h g (q s o) ∂P := by
  let A := fun o i => q (t i) o
  have hA : Measurable A := measurable_pi_iff.mpr fun i => hq.measurable _
  let W : (Fin (j + 1) → State) × State → ℝ :=
    fun z => B.indicator (fun _ => (1 : ℝ)) z.1 * g z.2
  have hW : Measurable W :=
    ((measurable_const.indicator hB).comp measurable_fst).mul
      (g.continuous.measurable.comp measurable_snd)
  have hbW (z) : ‖W z‖ ≤ ‖g‖ := by
    by_cases hz : z.1 ∈ B
    · simpa [W, Set.indicator, hz] using g.norm_coe_le_norm z.2
    · simp [W, Set.indicator, hz]
  have hmap := finite_past_map hn hR hβ hq hF hQ hK s h t ht hlast
  dsimp only at hmap
  change P.map (fun o => (A o, q (s + h) o)) = _ at hmap
  have hI : Integrable W ((P.map A) ⊗ₘ
      (K h).comap (fun x : Fin (j + 1) → State => x (Fin.last j))
        (measurable_pi_apply _)) :=
    Integrable.of_bound hW.aestronglyMeasurable ‖g‖ (.of_forall hbW)
  rw [← integral_indicator (hA hB), ← integral_indicator (hA hB)]
  calc
    _ = ∫ z, W z ∂P.map (fun o => (A o, q (s + h) o)) := by
      rw [integral_map (hA.prodMk (hq.measurable _)).aemeasurable hW.aestronglyMeasurable]
      apply integral_congr_ae
      exact .of_forall fun o => by by_cases ho : A o ∈ B <;> simp [W, Set.indicator, A] at ho ⊢
        <;> simp [ho]
    _ = ∫ x, B.indicator (fun _ => (1 : ℝ)) x * Q h g (x (Fin.last j)) ∂P.map A := by
      rw [hmap, Measure.integral_compProd hI]
      apply integral_congr_ae
      exact .of_forall fun x => by
        change (∫ y, W (x, y) ∂(K h).comap _ _ x) =
          B.indicator (fun _ => (1 : ℝ)) x * Q h g (x (Fin.last j))
        rw [show (fun y => W (x, y)) =
        fun y => B.indicator (fun _ => (1 : ℝ)) x * g y by rfl,
          integral_const_mul, Kernel.comap_apply, hK]
    _ = _ := by
      have hMeas : Measurable (fun x : Fin (j + 1) → State =>
          B.indicator (fun _ => (1 : ℝ)) x * Q h g (x (Fin.last j))) :=
        (measurable_const.indicator hB).mul
          ((Q h g).continuous.measurable.comp (measurable_pi_apply _))
      rw [integral_map hA.aemeasurable hMeas.aestronglyMeasurable]
      apply integral_congr_ae
      exact .of_forall fun o => by
        by_cases ho : A o ∈ B <;> simp [Set.indicator, A] at ho ⊢ <;> simp [ho, hlast]

/-- The conditional transition law on the entire past, in the original time units. -/
theorem observation_condExp (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (s h : ℝ≥0) (g : C(State, ℝ)) :
    condExp (⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (q u) inferInstance)
      P (fun o => g (q (s + h) o)) =ᵐ[P] fun o => Q h g (q s o) := by
  classical
  let M (u : ℝ≥0) := MeasurableSpace.comap (q u) inferInstance
  let m := ⨆ (u : ℝ≥0) (_ : u ≤ s), M u
  let _ : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ :=
    iSup₂_le fun u _ => (hq.measurable u).comap_le
  let f := fun o => g (q (s + h) o)
  let b := fun o => Q h g (q s o)
  have hf : Integrable f P := Integrable.of_bound
    (g.continuous.measurable.comp (hq.measurable _)).aestronglyMeasurable ‖g‖
    (.of_forall fun o => g.norm_coe_le_norm _)
  have hb : Integrable b P := Integrable.of_bound
    ((Q h g).continuous.measurable.comp (hq.measurable _)).aestronglyMeasurable ‖Q h g‖
    (.of_forall fun o => (Q h g).norm_coe_le_norm _)
  have hbm : @Measurable Ω ℝ m _ b :=
    (Q h g).continuous.measurable.comp
      (measurable_iff_comap_le.mpr (le_iSup₂ (f := fun u (_ : u ≤ s) => M u) s le_rfl))
  have hpi : IsPiSystem (piiUnionInter (fun u => {a | MeasurableSet[M u] a})
      (Set.Iic s)) := by
    apply isPiSystem_piiUnionInter
    intro u a ha b hb _
    change MeasurableSet[M u] a at ha
    change MeasurableSet[M u] b at hb
    exact @MeasurableSet.inter Ω (M u) a b ha hb
  have hgen : m = MeasurableSpace.generateFrom
      (piiUnionInter (fun u => {a | MeasurableSet[M u] a}) (Set.Iic s)) :=
    (generateFrom_piiUnionInter_measurableSet M (Set.Iic s)).symm
  have hbasic (a) (ha : a ∈ piiUnionInter (fun u => {a | MeasurableSet[M u] a})
      (Set.Iic s)) : ∫ o in a, b o ∂P = ∫ o in a, f o ∂P := by
    obtain ⟨p, hp, a', ha', rfl⟩ := ha
    let e := Fintype.equivFin ↥p
    let t : Fin (p.card + 1) → ℝ≥0 :=
      Fin.lastCases s (fun i => (e.symm (Fin.cast (Fintype.card_coe p).symm i)).val)
    have ht (i) : t i ≤ s := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [t]
      · simpa only [t, Fin.lastCases_castSucc] using
          Set.mem_Iic.mp (hp (e.symm (Fin.cast (Fintype.card_coe p).symm j)).property)
    have hlast : t (Fin.last p.card) = s := by simp [t]
    have hex (u : ↥p) : ∃ B : Set State, MeasurableSet B ∧ q u ⁻¹' B = a' u :=
      MeasurableSpace.measurableSet_comap.mp (ha' u u.property)
    choose B hB hEq using hex
    let C : Set (Fin (p.card + 1) → State) :=
      ⋂ u : ↥p, (fun x => x (Fin.castSucc (Fin.cast (Fintype.card_coe p) (e u)))) ⁻¹' B u
    have hC : MeasurableSet C :=
      MeasurableSet.iInter fun u => (measurable_pi_apply _) (hB u)
    have heq : (fun o i => q (t i) o) ⁻¹' C = ⋂ u ∈ p, a' u := by
      ext o
      simp only [C, Set.mem_preimage, Set.mem_iInter, t, Fin.lastCases_castSucc,
        Fin.cast_cast]
      constructor
      · intro h u hu
        have he := h ⟨u, hu⟩
        rw [← hEq ⟨u, hu⟩]
        simpa using he
      · intro h u
        have he := h u u.property
        rw [← hEq u] at he
        simpa using he
    rw [← heq]
    exact (finite_past_integral hn hR hβ hq hF hQ hK s h t ht hlast g C hC).symm
  have hall : ∀ a, MeasurableSet[m] a → ∫ o in a, b o ∂P = ∫ o in a, f o ∂P := by
    have hu := hbasic Set.univ (by
      refine ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩)
    rw [setIntegral_univ, setIntegral_univ] at hu
    refine MeasurableSpace.induction_on_inter (C := fun a _ =>
      ∫ o in a, b o ∂P = ∫ o in a, f o ∂P) hgen hpi (by simp) (fun a ha => hbasic a ha)
      (fun a ha he => ?_) (fun a hd ha he => ?_)
    · rw [setIntegral_compl (hm _ ha) hb, setIntegral_compl (hm _ ha) hf, hu, he]
    · rw [integral_iUnion (fun i => hm _ (ha i)) hd hb.integrableOn,
        integral_iUnion (fun i => hm _ (ha i)) hd hf.integrableOn]
      exact tsum_congr he
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ => hb.integrableOn)
    (fun a ha _ => hall a ha) hbm.aestronglyMeasurable).symm

end

end SigmaModel.FieldMeshCovarianceProof







