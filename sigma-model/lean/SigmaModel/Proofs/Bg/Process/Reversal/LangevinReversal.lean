module

public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import SigmaModel.Statements.Bg.Process.Torus
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Heat.Real

/-!
# LangevinReversal

The stationary diffusion of L225–L226 has reversible finite-dimensional laws,
as used at L8087. Sort the times and transpose each heat operator
and each multiplication operator in the integrated Markov law.
-/

public section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace SigmaModel.Bg

namespace LangevinReversal

section Pairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private noncomputable def lpConj (a : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ a

private theorem lpConj_apply (a : Lp ℂ 2 μ) :
    lpConj a =ᵐ[μ] fun x => (starRingEnd ℂ) (a x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL a

private theorem decompose_into_real (a : Lp ℂ 2 μ) :
    ∃ u v : Lp ℂ 2 μ,
      (∀ᵐ x ∂μ, (u x).im = 0) ∧ (∀ᵐ x ∂μ, (v x).im = 0) ∧
      a = u + Complex.I • v := by
  let re := Complex.ofRealCLM.comp Complex.reCLM
  let im := Complex.ofRealCLM.comp Complex.imCLM
  let u := re.compLpL 2 μ a
  let v := im.compLpL 2 μ a
  have hu := re.coeFn_compLpL a
  have hv := im.coeFn_compLpL a
  refine ⟨u, v, hu.mono (fun x hx => ?_), hv.mono (fun x hx => ?_), Lp.ext ?_⟩
  · change u x = ((a x).re : ℂ) at hx
    rw [hx, Complex.ofReal_im]
  · change v x = ((a x).im : ℂ) at hx
    rw [hx, Complex.ofReal_im]
  · filter_upwards [hu, hv, Lp.coeFn_add u (Complex.I • v), Lp.coeFn_smul Complex.I v]
      with x hux hvx hadd hsmul
    change u x = ((a x).re : ℂ) at hux
    change v x = ((a x).im : ℂ) at hvx
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hux, hvx, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im (a x)).symm

private theorem lpConj_add_I_smul {u v : Lp ℂ 2 μ}
    (hu : ∀ᵐ x ∂μ, (u x).im = 0) (hv : ∀ᵐ x ∂μ, (v x).im = 0) :
    lpConj (u + Complex.I • v) = u + (-Complex.I) • v := by
  apply Lp.ext
  filter_upwards [hu, hv, lpConj_apply (u + Complex.I • v), Lp.coeFn_add u (Complex.I • v),
    Lp.coeFn_smul Complex.I v, Lp.coeFn_add u ((-Complex.I) • v),
    Lp.coeFn_smul (-Complex.I) v] with x hux hvx hconj hadd hsmul hadd' hsmul'
  rw [hconj, hadd, hadd', Pi.add_apply, Pi.add_apply, hsmul, hsmul']
  simp only [Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_I,
    Complex.conj_eq_iff_im.mpr hux, Complex.conj_eq_iff_im.mpr hvx]

private theorem lpConj_operator (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hreal : ∀ a, (∀ᵐ x ∂μ, (a x).im = 0) → ∀ᵐ x ∂μ, (A a x).im = 0)
    (a : Lp ℂ 2 μ) : lpConj (A a) = A (lpConj a) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := decompose_into_real a
  rw [map_add, map_smul, lpConj_add_I_smul (hreal u hu) (hreal v hv),
    lpConj_add_I_smul hu hv, map_add, map_smul]

private noncomputable def pairing (a b : Lp ℂ 2 μ) : ℂ :=
  ∫ x, a x * b x ∂μ

private theorem pairing_inner (a b : Lp ℂ 2 μ) :
    pairing a b = ⟪lpConj a, b⟫_ℂ := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lpConj_apply a] with x hx
  change a x * b x = b x * (starRingEnd ℂ) (lpConj a x)
  rw [hx, Complex.conj_conj, mul_comm]

private theorem pairing_operator (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : IsSelfAdjoint A)
    (hreal : ∀ a, (∀ᵐ x ∂μ, (a x).im = 0) → ∀ᵐ x ∂μ, (A a x).im = 0)
    (a b : Lp ℂ 2 μ) : pairing a (A b) = pairing (A a) b := by
  rw [pairing_inner, pairing_inner, lpConj_operator A hreal]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA (lpConj a) b).symm

private theorem pairing_comm (a b : Lp ℂ 2 μ) : pairing a b = pairing b a :=
  integral_congr_ae (ae_of_all _ fun x => mul_comm (a x) (b x))

end Pairing

private abbrev Observation (X : Type*) [TopologicalSpace X] := ℝ≥0 × C(X, ℂ)

private def reflect {X : Type*} [TopologicalSpace X] (T : ℝ≥0) (p : Observation X) :
    Observation X :=
  (T - p.1, p.2)

private theorem reflect_gap {s t T : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    (T - s) - (T - t) = t - s := by
  by_cases h : s ≤ t
  · apply NNReal.coe_injective
    rw [NNReal.coe_sub (tsub_le_tsub_left h T), NNReal.coe_sub hs, NNReal.coe_sub ht,
      NNReal.coe_sub h]
    exact sub_sub_sub_cancel_left (s : ℝ) (t : ℝ) (T : ℝ)
  · have h' := le_of_not_ge h
    rw [tsub_eq_zero_of_le (tsub_le_tsub_left h' T), tsub_eq_zero_of_le h']

/-- Encode observations as successive time gaps, with an initial test and terminal time. -/
private def encode {X : Type*} [TopologicalSpace X] (T : ℝ≥0) :
    ℝ≥0 → C(X, ℂ) → List (Observation X) → List (Observation X)
  | s, g, [] => [(T - s, g)]
  | s, g, (t, f) :: l => (t - s, g) :: encode T t f l

private theorem pathProd_encode {ι : Type*} {n : ℕ} (q : ℝ≥0 → Config ι n) (T s : ℝ≥0)
    (g : C(Config ι n, ℂ)) (l : List (Observation (Config ι n)))
    (horder : l.Pairwise (fun p p' => p.1 ≤ p'.1)) (hs : ∀ p ∈ l, s ≤ p.1) :
    pathProd q s (encode T s g l) = g (q s) * (l.map fun p => p.2 (q p.1)).prod := by
  induction l generalizing s g with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨t, f⟩
    have hst : s ≤ t := hs _ List.mem_cons_self
    obtain ⟨ht, hl⟩ := List.pairwise_cons.mp horder
    rw [encode, pathProd, add_tsub_cancel_of_le hst, ih t f hl ht, List.map_cons, List.prod_cons]

section MarkovLaw

variable {ι : Type*} [Fintype ι] {n : ℕ}
variable (μ : Measure (Config ι n)) [IsFiniteMeasure μ]

private noncomputable def oneL2 : FunL2 μ :=
  ContinuousMap.toLp (E := ℂ) 2 μ ℂ 1

private theorem oneL2_apply : oneL2 μ =ᵐ[μ] fun _ => (1 : ℂ) := by
  exact (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) (1 : C(Config ι n, ℂ))).mono
    fun x hx => hx.trans (ContinuousMap.one_apply x)

private noncomputable def multiply (f : C(Config ι n, ℂ)) (a : FunL2 μ) : FunL2 μ :=
  ContinuousMap.toLp (E := ℂ) ⊤ μ ℂ f • a

private theorem multiply_apply (f : C(Config ι n, ℂ)) (a : FunL2 μ) :
    multiply μ f a =ᵐ[μ] fun x => f x * a x := by
  unfold multiply
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (ContinuousMap.toLp ⊤ μ ℂ f) a,
    ContinuousMap.coeFn_toLp (p := ⊤) μ (𝕜 := ℂ) f] with x hmul hf
  rw [hmul]
  change (ContinuousMap.toLp ⊤ μ ℂ f) x * a x = f x * a x
  rw [hf]

private theorem pairing_multiply (f : C(Config ι n, ℂ)) (a b : FunL2 μ) :
    pairing a (multiply μ f b) = pairing (multiply μ f a) b := by
  apply integral_congr_ae
  filter_upwards [multiply_apply μ f a, multiply_apply μ f b] with x ha hb
  rw [ha, hb, mul_left_comm, mul_assoc]

private theorem pairing_one (a : FunL2 μ) : pairing (oneL2 μ) a = ∫ x, a x ∂μ := by
  apply integral_congr_ae
  filter_upwards [oneL2_apply μ] with x hx
  rw [hx, one_mul]

private theorem multiply_one_test (a : FunL2 μ) : multiply μ 1 a = a := by
  apply Lp.ext
  filter_upwards [multiply_apply μ 1 a] with x hx
  rw [hx, ContinuousMap.one_apply, one_mul]

variable [MeasurableSpace ι]

/-- The Markov product started at time `s` with terminal function `b` at time `T`. -/
private noncomputable def evolve (T : ℝ≥0) :
    ℝ≥0 → List (Observation (Config ι n)) → FunL2 μ → FunL2 μ
  | s, [], b => heat μ (T - s : ℝ≥0) b
  | s, (t, f) :: l, b => heat μ (t - s : ℝ≥0) (multiply μ f (evolve T t l b))

private theorem evolve_snoc (T s : ℝ≥0) (l : List (Observation (Config ι n)))
    (p : Observation (Config ι n)) (b : FunL2 μ) :
    evolve μ T s (l ++ [p]) b =
      evolve μ p.1 s l (multiply μ p.2 (heat μ (T - p.1 : ℝ≥0) b)) := by
  induction l generalizing s with
  | nil => cases p; rfl
  | cons a l ih =>
    cases a
    simp only [List.cons_append, evolve, ih]

private theorem pairing_evolve_reverse
    (hsym : ∀ d : ℝ≥0, ∀ a b : FunL2 μ,
      pairing a (heat μ d b) = pairing (heat μ d a) b)
    (T s : ℝ≥0) (l : List (Observation (Config ι n))) (a b : FunL2 μ)
    (hs : s ≤ T) (hl : ∀ p ∈ l, p.1 ≤ T) :
    pairing a (evolve μ T s l b) =
      pairing b (evolve μ (T - s) 0 (l.reverse.map (reflect T)) a) := by
  induction l generalizing s a with
  | nil =>
    simp only [evolve, List.reverse_nil, List.map_nil, tsub_zero]
    rw [hsym, pairing_comm]
  | cons p l ih =>
    rcases p with ⟨t, f⟩
    have ht : t ≤ T := hl _ List.mem_cons_self
    have hrest : ∀ p ∈ l, p.1 ≤ T := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    rw [evolve, hsym, pairing_multiply, ih t _ ht hrest, List.reverse_cons,
      List.map_append, List.map_singleton, evolve_snoc, reflect, reflect_gap hs ht]

private theorem iterHeat_encode (T s : ℝ≥0) (g : C(Config ι n, ℂ))
    (l : List (Observation (Config ι n))) :
    iterHeat μ (encode T s g l) = multiply μ g (evolve μ T s l (oneL2 μ)) := by
  induction l generalizing s g with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨t, f⟩
    simp only [encode, iterHeat, ih, evolve, multiply]

end MarkovLaw

private theorem reflected_sorted {X : Type*} [TopologicalSpace X] (T : ℝ≥0)
    {l : List (Observation X)} (hl : l.Pairwise (fun p p' => p.1 ≤ p'.1)) :
    (l.reverse.map (reflect T)).Pairwise (fun p p' => p.1 ≤ p'.1) := by
  rw [List.pairwise_map, List.pairwise_reverse]
  exact hl.imp fun h => tsub_le_tsub_left h T

private noncomputable def sortObservations {X : Type*} [TopologicalSpace X]
    (l : List (Observation X)) : List (Observation X) :=
  l.mergeSort fun p p' => decide (p.1 ≤ p'.1)

private theorem sortObservations_perm {X : Type*} [TopologicalSpace X]
    (l : List (Observation X)) : (sortObservations l).Perm l :=
  List.mergeSort_perm _ _

private theorem sortObservations_sorted {X : Type*} [TopologicalSpace X]
    (l : List (Observation X)) : (sortObservations l).Pairwise (fun p p' => p.1 ≤ p'.1) := by
  unfold sortObservations
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun p p' : Observation X => decide (p.1 ≤ p'.1))
      (fun p p' p'' => by simpa only [decide_eq_true_eq] using @le_trans ℝ≥0 _ p.1 p'.1 p''.1)
      (fun p p' => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total p.1 p'.1) l)

section Torus

variable {n R : ℕ} [NeZero R] {β : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

private theorem sorted_law (hq : IsLangevin β R P q) (T : ℝ≥0)
    (l : List (Observation (Config (Site R R) n))) (hl : l.Pairwise (fun p p' => p.1 ≤ p'.1))
    [IsFiniteMeasure (torusLaw β R R n)] :
    ∫ o, (l.map fun p => p.2 (q p.1 o)).prod ∂P =
      pairing (oneL2 (torusLaw β R R n))
        (evolve (torusLaw β R R n) T 0 l (oneL2 (torusLaw β R R n))) := by
  rw [pairing_one, ← multiply_one_test (torusLaw β R R n)
    (evolve (torusLaw β R R n) T 0 l (oneL2 (torusLaw β R R n))), ← iterHeat_encode]
  convert hq.law (encode T 0 1 l) using 2
  funext o
  rw [pathProd_encode (fun t => q t o) T 0 1 l hl (fun _ _ => bot_le),
    ContinuousMap.one_apply, one_mul]

private theorem sorted_reversal (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (T : ℝ≥0) (l : List (Observation (Config (Site R R) n)))
    (hl : l.Pairwise (fun p p' => p.1 ≤ p'.1)) (hT : ∀ p ∈ l, p.1 ≤ T) :
    ∫ o, (l.map fun p => p.2 (q p.1 o)).prod ∂P =
      ∫ o, ((l.reverse.map (reflect T)).map fun p => p.2 (q p.1 o)).prod ∂P := by
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega) β R R
  have hG := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨-, -, -, hself, -, -⟩ := ModelHeatSemigroup.proof (torusLaw β R R n) hG
  have hsym (d : ℝ≥0) (a b : FunL2 μ) :
      pairing a (heat μ d b) = pairing (heat μ d a) b :=
    pairing_operator _ (hself d).2.1 (ModelHeatReal.proof (torusLaw β R R n) hG d) a b
  rw [sorted_law hq T l hl, sorted_law hq T _ (reflected_sorted T hl)]
  simpa only [tsub_zero] using
    pairing_evolve_reverse (torusLaw β R R n) hsym T 0 l
      (oneL2 (torusLaw β R R n)) (oneL2 (torusLaw β R R n)) bot_le hT

end Torus

end LangevinReversal

open LangevinReversal in
theorem LangevinReversal.proof : LangevinReversal.Stmt := by
  intro n R _ hn hR β hβ Ω _ P _ q hq T m t f ht
  let tests := List.ofFn fun i => (t i, f i)
  let l := sortObservations tests
  have hperm : l.Perm tests := sortObservations_perm tests
  have hl : l.Pairwise (fun p p' => p.1 ≤ p'.1) := sortObservations_sorted tests
  have hT : ∀ p ∈ l, p.1 ≤ T := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hp)
    exact ht i
  calc
    _ = ∫ o, (l.map fun p => p.2 (q p.1 o)).prod ∂P := by
      apply integral_congr_ae
      refine ae_of_all _ fun o => ?_
      simpa only [tests, List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
        (hperm.map fun p => p.2 (q p.1 o)).prod_eq.symm
    _ = ∫ o, ((l.reverse.map (reflect T)).map fun p => p.2 (q p.1 o)).prod ∂P :=
      sorted_reversal hn hR hβ hq T l hl hT
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun o => ?_
      have hr := (List.reverse_perm l).trans hperm
      simpa only [tests, List.map_map, List.map_ofFn, List.prod_ofFn, Function.comp_def, reflect]
        using (hr.map fun p => p.2 (q (T - p.1) o)).prod_eq

end SigmaModel.Bg
