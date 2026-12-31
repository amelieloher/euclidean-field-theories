module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Reversal of finite Markov chain integrals

Detailed balance for finitely many times: for a family of kernels reversible for a measure `π`, the nested
integral `∫ f₀ T_{δ₁}(f₁ T_{δ₂}(⋯ f_k)) dπ` is unchanged when the list of times is reflected.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.Reversible.PathLaw

variable {E : Type*} [MeasurableSpace E]

/-- Lintegral form of detailed balance. -/
theorem lintegral_mul_kernel_comm {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsFiniteMeasure π] (h : κ.IsReversible π)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x * ∫⁻ y, g y ∂κ x ∂π = ∫⁻ x, g x * ∫⁻ y, f y ∂κ x ∂π := by
  have hρ : (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ := by
    refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
        Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB, h hB hA]
    · rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ,
        ← Set.univ_prod_univ, Measure.compProd_apply_prod .univ .univ]
  have key : ∀ f g : E → ℝ≥0∞, Measurable f → Measurable g →
      ∫⁻ x, f x * ∫⁻ y, g y ∂κ x ∂π = ∫⁻ p, f p.1 * g p.2 ∂(π ⊗ₘ κ) := by
    intro f g hf hg
    rw [Measure.lintegral_compProd (f := fun p : E × E => f p.1 * g p.2)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd))]
    refine lintegral_congr fun x => ?_
    exact (lintegral_const_mul (f x) hg).symm
  rw [key f g hf hg, key g f hg hf]
  have hm : Measurable (fun p : E × E => g p.1 * f p.2) :=
    (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  have e := lintegral_map (μ := π ⊗ₘ κ) hm measurable_swap
  rw [hρ] at e
  rw [e]
  refine lintegral_congr fun p => ?_
  simp [mul_comm]

/-- Multiplication by a function. -/
@[expose] noncomputable def mulOp (f : E → ℝ≥0∞) : (E → ℝ≥0∞) → (E → ℝ≥0∞) := fun v x => f x * v x

/-- Averaging against a kernel. -/
@[expose] noncomputable def kerOp (κ : Kernel E E) : (E → ℝ≥0∞) → (E → ℝ≥0∞) := fun v x => ∫⁻ y, v y ∂κ x

/-- An operator on measurable functions that is symmetric for `π`. -/
def IsSymOp (π : Measure E) (X : (E → ℝ≥0∞) → (E → ℝ≥0∞)) : Prop :=
  (∀ u, Measurable u → Measurable (X u)) ∧
    ∀ u v, Measurable u → Measurable v → ∫⁻ x, u x * X v x ∂π = ∫⁻ x, X u x * v x ∂π

theorem isSymOp_mulOp (π : Measure E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    IsSymOp π (mulOp f) := by
  refine ⟨fun u hu => hf.mul hu, fun u v _ _ => ?_⟩
  refine lintegral_congr fun x => ?_
  simp only [mulOp]
  ring

theorem isSymOp_kerOp {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsFiniteMeasure π]
    (h : κ.IsReversible π) : IsSymOp π (kerOp κ) := by
  refine ⟨fun u hu => hu.lintegral_kernel, fun u v hu hv => ?_⟩
  have := lintegral_mul_kernel_comm h hv hu
  simp only [kerOp]
  rw [← this]
  exact (lintegral_congr fun x => mul_comm _ _)

/-- Transposition of a product of symmetric operators. -/
theorem lintegral_foldr_eq_foldl {π : Measure E} :
    ∀ (ops : List ((E → ℝ≥0∞) → (E → ℝ≥0∞))), (∀ X ∈ ops, IsSymOp π X) →
      ∀ u v : E → ℝ≥0∞, Measurable u → Measurable v →
        ∫⁻ x, u x * ops.foldr (fun X w => X w) v x ∂π =
          ∫⁻ x, ops.foldl (fun w X => X w) u x * v x ∂π
  | [], _, u, v, _, _ => by simp
  | X :: ops, hops, u, v, hu, hv => by
    have hX := hops X (by simp)
    have hrest : ∀ Y ∈ ops, IsSymOp π Y := fun Y hY => hops Y (by simp [hY])
    have hfold : ∀ (l : List ((E → ℝ≥0∞) → (E → ℝ≥0∞))), (∀ Y ∈ l, IsSymOp π Y) →
        ∀ w, Measurable w → Measurable (l.foldr (fun Y z => Y z) w) := by
      intro l
      induction l with
      | nil => intro _ w hw; simpa using hw
      | cons Y l ih =>
        intro hl w hw
        exact (hl Y (by simp)).1 _ (ih (fun Z hZ => hl Z (by simp [hZ])) w hw)
    have hmf := hfold ops hrest v hv
    simp only [List.foldr_cons, List.foldl_cons]
    rw [hX.2 u _ hu hmf]
    exact lintegral_foldr_eq_foldl ops hrest (X u) v (hX.1 u hu) hv

/-- A chain datum: a time and a test function. -/
abbrev Item (E : Type*) := ℝ≥0 × (E → ℝ≥0∞)

/-- The operator word of the chain at the timed test functions `items`. -/
@[expose] noncomputable def itemOps (κ : ℝ≥0 → Kernel E E) :
    List (Item E) → List ((E → ℝ≥0∞) → (E → ℝ≥0∞))
  | [] => []
  | [p] => [mulOp p.2]
  | p :: q :: r => mulOp p.2 :: kerOp (κ (q.1 - p.1)) :: itemOps κ (q :: r)

theorem itemOps_append_two (κ : ℝ≥0 → Kernel E E) (L : List (Item E)) (p q : Item E) :
    itemOps κ (L ++ [p, q]) = itemOps κ (L ++ [p]) ++ [kerOp (κ (q.1 - p.1)), mulOp q.2] := by
  induction L with
  | nil => simp [itemOps]
  | cons a L ih =>
    cases L with
    | nil => simp [itemOps]
    | cons b L =>
      simp only [List.cons_append, itemOps] at ih ⊢
      rw [ih]

/-- Reflection of the times of a chain in `[0, d]`. -/
@[expose] def reflect (d : ℝ≥0) (items : List (Item E)) : List (Item E) :=
  (items.map fun p => (d - p.1, p.2)).reverse

omit [MeasurableSpace E] in
theorem mem_reflect {d : ℝ≥0} {items : List (Item E)} {p : Item E} :
    p ∈ reflect d items ↔ ∃ q ∈ items, p = (d - q.1, q.2) := by
  simp only [reflect, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩

omit [MeasurableSpace E] in
theorem pairwise_reflect {d : ℝ≥0} {items : List (Item E)}
    (h : items.Pairwise (fun p q => p.1 ≤ q.1)) :
    (reflect d items).Pairwise (fun p q => p.1 ≤ q.1) := by
  unfold reflect
  rw [List.pairwise_reverse, List.pairwise_map]
  exact h.imp fun hab => tsub_le_tsub_left hab d

theorem itemOps_reflect (κ : ℝ≥0 → Kernel E E) (d : ℝ≥0) :
    ∀ items : List (Item E), items.Pairwise (fun p q => p.1 ≤ q.1) → (∀ p ∈ items, p.1 ≤ d) →
      itemOps κ (reflect d items) = (itemOps κ items).reverse
  | [], _, _ => by simp [itemOps, reflect]
  | [p], _, _ => by simp [itemOps, reflect]
  | p :: q :: r, hs, hd => by
    have hpq : p.1 ≤ q.1 := (List.pairwise_cons.mp hs).1 q (by simp)
    have hq : q.1 ≤ d := hd q (by simp)
    have hp : p.1 ≤ d := hd p (by simp)
    have ih := itemOps_reflect κ d (q :: r) (List.pairwise_cons.mp hs).2
      (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    have e1 : reflect d (p :: q :: r) =
        (reflect d r) ++ [(d - q.1, q.2), (d - p.1, p.2)] := by
      simp [reflect]
    have e2 : reflect d (q :: r) = reflect d r ++ [(d - q.1, q.2)] := by
      simp [reflect]
    rw [e2] at ih
    rw [e1, itemOps_append_two, ih]
    have e3 : d - p.1 - (d - q.1) = q.1 - p.1 := by
      apply NNReal.eq
      rw [NNReal.coe_sub (tsub_le_tsub_left hpq d), NNReal.coe_sub hp, NNReal.coe_sub hq,
        NNReal.coe_sub hpq]
      ring
    simp [itemOps, e3]

theorem itemOps_snoc_eq (κ : ℝ≥0 → Kernel E E) :
    ∀ (L : List (Item E)) (t : ℝ≥0), ∃ pre : List ((E → ℝ≥0∞) → (E → ℝ≥0∞)),
      ∀ g, itemOps κ (L ++ [(t, g)]) = pre ++ [mulOp g]
  | [], t => ⟨[], fun g => by simp [itemOps]⟩
  | [a], t => ⟨[mulOp a.2, kerOp (κ (t - a.1))], fun g => by simp [itemOps]⟩
  | a :: b :: L, t => by
    obtain ⟨pre, hpre⟩ := itemOps_snoc_eq κ (b :: L) t
    exact ⟨mulOp a.2 :: kerOp (κ (b.1 - a.1)) :: pre, fun g => by
      simp only [List.cons_append] at hpre ⊢
      simp [itemOps, hpre]⟩

theorem lintegral_itemOps_reflect (κ : ℝ≥0 → Kernel E E) [∀ δ, IsMarkovKernel (κ δ)]
    {π : Measure E} [IsFiniteMeasure π] (hrev : ∀ δ, (κ δ).IsReversible π)
    (d : ℝ≥0) (items : List (Item E)) (hm : ∀ p ∈ items, Measurable p.2)
    (hs : items.Pairwise (fun p q => p.1 ≤ q.1)) (hd : ∀ p ∈ items, p.1 ≤ d) :
    ∫⁻ x, (itemOps κ items).foldr (fun X w => X w) 1 x ∂π =
      ∫⁻ x, (itemOps κ (reflect d items)).foldr (fun X w => X w) 1 x ∂π := by
  have hsym : ∀ items : List (Item E), (∀ p ∈ items, Measurable p.2) →
      ∀ X ∈ itemOps κ items, IsSymOp π X := by
    intro items
    induction items using itemOps.induct with
    | case1 => simp [itemOps]
    | case2 p => intro hm; simp [itemOps, isSymOp_mulOp π (hm p (by simp))]
    | case3 p q r ih =>
      intro hm X hX
      simp only [itemOps, List.mem_cons] at hX
      rcases hX with rfl | rfl | hX
      · exact isSymOp_mulOp π (hm p (by simp))
      · exact isSymOp_kerOp (hrev _)
      · exact ih (fun a ha => hm a (List.mem_cons_of_mem _ ha)) X hX
  have h1 := lintegral_foldr_eq_foldl (π := π) (itemOps κ items) (hsym items hm) 1 1
    measurable_const measurable_const
  simp only [Pi.one_apply, one_mul, mul_one] at h1
  rw [h1, itemOps_reflect κ d items hs hd, List.foldr_reverse]

end Phi44Eps.Proofs.Reversible.PathLaw
