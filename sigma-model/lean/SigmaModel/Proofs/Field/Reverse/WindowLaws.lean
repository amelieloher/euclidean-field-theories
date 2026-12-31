module

public import SigmaModel.Proofs.Field.Reverse.TorusHeat
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import SigmaModel.Proofs.Bg.Process.Reversal.LangevinReversal
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# Finite-window laws for `FieldReverse`

The Markov and reversal identities for the discrete argument at L8087–L8091.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SigmaModel.FieldReverse

open Bg

noncomputable section

variable {R n : ℕ} [NeZero R] {β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}
variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)}
variable {K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)}

local notation "State" => Config (Site R R) n
local notation "π" => torusLaw β R R n

variable [IsFiniteMeasure (torusLaw β R R n)] [∀ t, IsMarkovKernel (K t)]

private theorem integrable_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → ℝ} (hf : Continuous f)
    (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The joint law of a pair of observations with prescribed time gap. -/
theorem pair_map (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x) (s h : ℝ≥0) :
    P.map (fun o => (q s o, q (s + h) o)) = π ⊗ₘ K h := by
  have hm := (hq.measurable s).prodMk (hq.measurable (s + h))
  have : IsProbabilityMeasure (P.map (fun o => (q s o, q (s + h) o))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  have hc : Continuous (fun z : State × State => f z.1 * g z.2) := by fun_prop
  rw [integral_map hm.aemeasurable hc.measurable.aestronglyMeasurable,
    Measure.integral_compProd (integrable_continuous hc _)]
  have hl := real_window_law hn hR hβ hq hQ s
    [(h, f.toContinuousMap), (0, g.toContinuousMap)]
  simp only [realPath, mul_one, realIter, hF.c0.zero, one_apply_eq_self,
    ContinuousMap.mul_apply] at hl
  exact hl.trans (integral_congr_ae (.of_forall fun x => by
    change f x * Q h g.toContinuousMap x = ∫ y, f x * g y ∂K h x
    rw [integral_const_mul, hK]
    rfl))

/-- The one-time stationary law. -/
theorem time_map (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x) (s : ℝ≥0) :
    P.map (q s) = π := by
  have hp := pair_map hn hR hβ hq hF hQ hK s 0
  have hf := congrArg Measure.fst hp
  rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst
    ((hq.measurable s).prodMk (hq.measurable (s + 0)))] at hf
  exact hf

omit [NeZero R] in
private theorem realIter_replace_last (hF : IsProcessFeller Q)
    (h : ℝ≥0) (f g : C(State, ℝ)) :
    ∀ l : List (ℝ≥0 × C(State, ℝ)),
      realIter Q (l ++ [(h, f), (0, g)]) =
        realIter Q (l ++ [(0, f * Q h g)])
  | [] => by simp [realIter, hF.c0.zero]
  | (d, a) :: l => by
    simp only [List.cons_append, realIter, realIter_replace_last hF h f g l]

omit [NeZero R] in
private theorem realPath_mesh_append (x : ℝ≥0 → State) (h : ℝ≥0) :
    ∀ (j : ℕ) (f : Fin j → C(State, ℝ)) (l : List (ℝ≥0 × C(State, ℝ))) (s : ℝ≥0),
      realPath x s (List.ofFn (fun i => (h, f i)) ++ l) =
        (∏ i, f i (x (s + (i.val : ℝ≥0) * h))) * realPath x (s + j * h) l
  | 0, f, l, s => by simp
  | j + 1, f, l, s => by
    rw [List.ofFn_succ, List.cons_append, realPath, realPath_mesh_append, Fin.prod_univ_succ]
    push_cast
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_succ]
    have hadd (a : ℝ≥0) : s + h + a * h = s + (a + 1) * h := by ring
    simp only [Nat.cast_add, Nat.cast_one, hadd, mul_assoc]

private theorem mesh_test (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (s h : ℝ≥0) (j : ℕ) (f : Fin (j + 1) → C(State, ℝ)) (g : C(State, ℝ)) :
    ∫ o, (∏ i, f i (q (s + (i.val : ℝ≥0) * h) o)) * g (q (s + (j + 1) * h) o) ∂P =
    ∫ o, (∏ i, f i (q (s + (i.val : ℝ≥0) * h) o)) * Q h g (q (s + j * h) o) ∂P := by
  let l := List.ofFn (fun i : Fin j => (h, f i.castSucc))
  let a := f (Fin.last j)
  have hp := (real_window_law hn hR hβ hq hQ s (l ++ [(h, a), (0, g)])).trans
    ((congrArg (fun b : C(State, ℝ) => ∫ x, b x ∂π) (realIter_replace_last hF h a g l)).trans
      (real_window_law hn hR hβ hq hQ s (l ++ [(0, a * Q h g)])).symm)
  simp only [l, realPath_mesh_append, realPath, mul_one, ContinuousMap.mul_apply] at hp
  simpa [Fin.prod_univ_castSucc, a, add_mul, add_assoc, mul_assoc] using hp

/-- The mesh past together with the next observation has the transition-kernel law. -/
theorem mesh_map (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x) (s h : ℝ≥0) (j : ℕ) :
    let A := fun o (i : Fin (j + 1)) => q (s + (i.val : ℝ≥0) * h) o
    P.map (fun o => (A o, q (s + (j + 1) * h) o)) =
      (P.map A) ⊗ₘ (K h).comap (fun x : Fin (j + 1) → State => x (Fin.last j))
        (measurable_pi_apply _) := by
  intro A
  have hA : Measurable A := measurable_pi_iff.mpr fun i => hq.measurable _
  have hp := hA.prodMk (hq.measurable (s + (j + 1) * h))
  have : IsProbabilityMeasure (P.map A) :=
    ⟨by rw [Measure.map_apply hA MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (fun o => (A o, q (s + (j + 1) * h) o))) :=
    ⟨by rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
  intro f g
  have hc : Continuous (fun z : (Fin (j + 1) → State) × State =>
      (∏ i, f i (z.1 i)) * g z.2) := by fun_prop
  have hb : Continuous (fun x : Fin (j + 1) → State =>
      (∏ i, f i (x i)) * Q h g.toContinuousMap (x (Fin.last j))) := by fun_prop
  rw [integral_map hp.aemeasurable hc.measurable.aestronglyMeasurable,
    Measure.integral_compProd (integrable_continuous hc _)]
  calc
    _ = ∫ o, (∏ i, f i (A o i)) * Q h g.toContinuousMap (A o (Fin.last j)) ∂P :=
      mesh_test hn hR hβ hq hF hQ s h j (fun i => (f i).toContinuousMap) g.toContinuousMap
    _ = ∫ x, (∏ i, f i (x i)) * Q h g.toContinuousMap (x (Fin.last j)) ∂P.map A :=
      (integral_map hA.aemeasurable hb.measurable.aestronglyMeasurable).symm
    _ = _ := integral_congr_ae (.of_forall fun x => by
      dsimp only
      rw [integral_const_mul, Kernel.comap_apply, hK]
      rfl)

omit [IsFiniteMeasure (torusLaw β R R n)] in
/-- Reflection of a finite window gives equality for measurable joint tests. -/
theorem reflected_map (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (T : ℝ≥0) {j : ℕ} (t : Fin j → ℝ≥0) (u : ℝ≥0)
    (ht : ∀ i, t i ≤ T) (hu : u ≤ T) :
    P.map (fun o => ((fun i => q (t i) o), q u o)) =
      P.map (fun o => ((fun i => q (T - t i) o), q (T - u) o)) := by
  have hm : ∀ (v : Fin j → ℝ≥0) w,
      Measurable (fun o => ((fun i => q (v i) o), q w o)) := fun v w =>
    (measurable_pi_iff.mpr fun i => hq.measurable (v i)).prodMk (hq.measurable w)
  have : IsProbabilityMeasure (P.map (fun o => ((fun i => q (t i) o), q u o))) :=
    ⟨by rw [Measure.map_apply (hm t u) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (fun o => ((fun i => q (T - t i) o), q (T - u) o))) :=
    ⟨by rw [Measure.map_apply (hm (fun i => T - t i) (T - u)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
  intro f g
  have hc : Continuous (fun z : (Fin j → State) × State =>
      (∏ i, f i (z.1 i)) * g z.2) := by fun_prop
  rw [integral_map (hm _ _).aemeasurable hc.measurable.aestronglyMeasurable,
    integral_map (hm _ _).aemeasurable hc.measurable.aestronglyMeasurable]
  have hr := LangevinReversal.proof n R hn hR β hβ Ω P q hq T (j + 1)
    (Fin.lastCases u t)
    (Fin.lastCases (complexTest g.toContinuousMap) (fun i => complexTest (f i).toContinuousMap))
    (Fin.lastCases (motive := fun i => Fin.lastCases u t i ≤ T) (by simpa using hu)
      (fun i => by simpa using ht i))
  simp only [Fin.prod_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
    complexTest, ContinuousMap.coe_mk, BoundedContinuousFunction.coe_toContinuousMap,
    ← Complex.ofReal_prod, ← Complex.ofReal_mul, integral_complex_ofReal] at hr
  exact Complex.ofReal_injective hr

end

end SigmaModel.FieldReverse
