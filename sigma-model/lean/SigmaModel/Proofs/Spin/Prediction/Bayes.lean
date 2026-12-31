module

public import SigmaModel.Proofs.Spin.Prediction.Defect
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Spin.Prediction.Telescope

/-!
# Bayes operators on bounded measurable tests
L3516–L3517. Restrict the reverse integral to a vector space where it is
linear pointwise and the moment estimates hold on the literal kernels.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The bounded strongly measurable functions form a real vector subspace. -/
@[expose] def boundedTests (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    Submodule ℝ (Ω → E) where
  carrier := {f | StronglyMeasurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C}
  zero_mem' := ⟨stronglyMeasurable_zero, 0, le_rfl, fun _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨hf, A, hA, hfa⟩ := hf
    obtain ⟨hg, B, hB, hgb⟩ := hg
    exact ⟨hf.add hg, A+B, add_nonneg hA hB, fun x =>
      (norm_add_le _ _).trans (add_le_add (hfa x) (hgb x))⟩
  smul_mem' := by
    intro a f hf
    obtain ⟨hf, A, hA, hfa⟩ := hf
    exact ⟨hf.const_smul a, |a| * A, by positivity, fun x => by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hfa x) (abs_nonneg _)⟩

theorem bounded_integrable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) [IsFiniteMeasure μ] (f : boundedTests Ω E) :
    Integrable (f : Ω → E) μ := by
  obtain ⟨hf,C,hC,hbound⟩ := f.property
  exact Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (ae_of_all _ hbound)

@[expose] noncomputable def kernelMap {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    boundedTests Y E →ₗ[ℝ] boundedTests X E where
  toFun f := by
    refine ⟨fun x => ∫ y, f.val y ∂κ x, ?_⟩
    obtain ⟨hf,C,hC,hbound⟩ := f.property
    refine ⟨hf.integral_kernel (κ := κ), C, hC, fun x => ?_⟩
    exact (norm_integral_le_of_norm_le_const (ae_of_all (κ x) hbound)).trans_eq (by simp)
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact integral_add (bounded_integrable (κ x) f) (bounded_integrable (κ x) g)
  map_smul' a f := by
    apply Subtype.ext
    funext x
    exact integral_smul a _

theorem kernelMap_lp {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (ν : Measure Y) (hν : (μ ⊗ₘ κ).map Prod.snd = ν)
    (p : ℝ≥0) (hp : 1 ≤ p) (f : boundedTests Y E) (A : ℝ) (hA : 0 ≤ A)
    (h : SpinLpLe ν p f.val A) :
    SpinLpLe μ p (kernelMap κ f).val A := by
  have hmap : MeasurePreserving (Prod.snd : X × Y → Y) (μ ⊗ₘ κ) ν :=
    ⟨measurable_snd,hν⟩
  have hLp : SpinLpLe (μ ⊗ₘ κ) p (f.val ∘ Prod.snd) A := by
    refine ⟨h.1.comp_measurable measurable_snd, ?_⟩
    rw [eLpNorm_comp_measurePreserving h.1.aestronglyMeasurable hmap]
    exact h.2
  exact conditional_lp μ κ p hp _ hLp.1 (fun x => bounded_integrable (κ x) f) A hA hLp

/-- The output-input Bayes kernel has the input marginal as its second marginal. -/
theorem bayes_input_marginal {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {A : ℕ → ℝ} {β : ℝ} {b : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J) :
    ((X.locMarginal (n := n) g b β (i+1)) ⊗ₘ LocHistoryProof.bayesKernel X g b β i).map Prod.snd =
      X.locMarginal g b β i := by
  have h := Tools.history_adjacent_measurePreserving (β := β) hn hcomp hr i
  rw [← h.map_eq]
  exact (Measure.map_map measurable_snd h.measurable).trans
    (Tools.history_level_measurePreserving (β := β) hn hcomp hr i.castSucc).map_eq

theorem below_iter_bounded {n k J : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {A : ℕ → ℝ} {β : ℝ} {b : ℕ → ℝ}
    (hn : 3 ≤ n) (_hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : boundedTests (Config (X.Grp k) n) E) (m : ℕ) (hm : k+m ≤ J) :
    X.spinBelowIter g b β k f.val m ∈ boundedTests (Config (X.Grp (k+m)) n) E := by
  induction m with
  | zero => exact f.property
  | succ m ih =>
    let i := k+m
    let B := LocHistoryProof.bayesKernel (n := n) X g b β i
    have hi : i < J := by omega
    let : IsMarkovKernel B :=
      LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i hi
    let fm : boundedTests (Config (X.Grp i) n) E :=
      ⟨X.spinBelowIter g b β k f.val m, ih (by omega)⟩
    have he : X.spinBelowIter g b β k f.val (m+1) = (kernelMap B fm).val := by
      funext V
      rw [TorusChain.spinBelowIter]
      change (∫ q, fm.val q ∂X.locBelow g b β i V) = ∫ q, fm.val q ∂B V
      rw [LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i hi]
    exact he ▸ (kernelMap B fm).property

theorem bayes_telescope {n l k J h : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {A : ℕ → ℝ} {β : ℝ} {b : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (hh : k+h ≤ J) (p : ℝ≥0) (hp : 1 ≤ p)
    (D : SpinPredictionData n l g b k) (x : Lattice)
    (hF : ∀ m ≤ h, D.eval (X.per (k+m)) m x ∈ boundedTests (Config (X.Grp (k+m)) n) (Tensor n l))
    (aPos : ∀ m < h, 0 ≤ D.factor m x)
    (d : ℕ → ℝ) (hd : ∀ m < h, 0 ≤ d m)
    (hdef : ∀ m < h, SpinLpLe (X.locMarginal g b β (k+m+1)) p
      (fun V => ∫ q, D.defect X m x q V ∂X.locBelow g b β (k+m) V) (d m)) :
    ∀ m ≤ h,
      SpinLpLe (X.locMarginal g b β (k+m)) p
        (fun V => X.spinBelowIter g b β k (D.eval (X.per k) 0 x) m V -
          D.amplitude m x • D.eval (X.per (k+m)) m x V)
        (∑ t ∈ Finset.range m, D.amplitude t x * d t) := by
  have hZ (m : ℕ) (hm : m ≤ h) : 0 ≤ D.amplitude m x :=
    Finset.prod_nonneg fun t ht => aPos t (by have := Finset.mem_range.mp ht; omega)
  let f : boundedTests (Config (X.Grp k) n) (Tensor n l) := ⟨D.eval (X.per k) 0 x,hF 0 (by omega)⟩
  intro m hm
  induction m with
  | zero =>
    change SpinLpLe _ p (fun V => D.eval (X.per k) 0 x V - 1 • D.eval (X.per k) 0 x V) 0
    simp [SpinLpLe]
    exact stronglyMeasurable_zero
  | succ m ih =>
    let i := k+m
    let B := LocHistoryProof.bayesKernel (n := n) X g b β i
    have hi : i < J := by omega
    let : IsMarkovKernel B :=
      LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i hi
    let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (i+1)) :=
      (LocHistoryMarginals.proof n hn g A b β J X hcomp hr).2 ⟨i+1,by omega⟩ |>.2.2.1
    let Fm : boundedTests (Config (X.Grp i) n) (Tensor n l) :=
      ⟨D.eval (X.per i) m x,hF m (by omega)⟩
    let Fn : boundedTests (Config (X.Grp (i+1)) n) (Tensor n l) :=
      ⟨D.eval (X.per (i+1)) (m+1) x,hF (m+1) hm⟩
    let Im : boundedTests (Config (X.Grp i) n) (Tensor n l) :=
      ⟨X.spinBelowIter g b β k f.val m,below_iter_bounded hn hcomp hr f m (by omega)⟩
    let Em := Im - D.amplitude m x • Fm
    have hsum : 0 ≤ ∑ t ∈ Finset.range m, D.amplitude t x * d t :=
      Finset.sum_nonneg fun t ht => mul_nonneg (hZ t (by have := Finset.mem_range.mp ht; omega))
        (hd t (by have := Finset.mem_range.mp ht; omega))
    have hEm := kernelMap_lp (X.locMarginal g b β (i+1)) B _
      (bayes_input_marginal hn hcomp hr ⟨i,hi⟩)
      p hp Em _ hsum (ih (by omega))
    have hEq (V : Config (X.Grp (i+1)) n) : (kernelMap B Fm).val V - D.factor m x • Fn.val V =
        ∫ q, D.defect X m x q V ∂X.locBelow g b β i V := by
      rw [← LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i hi]
      change (∫ q, Fm.val q ∂B V) - D.factor m x • Fn.val V =
        ∫ q, Fm.val q - D.factor m x • Fn.val V ∂B V
      rw [integral_sub (bounded_integrable (B V) Fm) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    have hdef' : SpinLpLe (X.locMarginal g b β (i+1)) p
        ((kernelMap B Fm).val - D.factor m x • Fn.val) (d m) := by
      rw [show ((kernelMap B Fm).val - D.factor m x • Fn.val) = _ from funext hEq]
      exact hdef m (by omega)
    have H := lp_sub_triangle hp hsum (mul_nonneg (hZ m (by omega)) (hd m (by omega)))
      hEm (lp_scale (hZ m (by omega)) hdef')
    have hI : (kernelMap B Im).val = X.spinBelowIter g b β k f.val (m+1) := by
      funext V
      change (∫ q, Im.val q ∂B V) = _
      rw [TorusChain.spinBelowIter,
        LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i hi]
    have hsum' : (kernelMap B Em).val + D.amplitude m x •
          ((kernelMap B Fm).val - D.factor m x • Fn.val) =
        X.spinBelowIter g b β k f.val (m+1) - D.amplitude (m+1) x • Fn.val := by
      rw [show kernelMap B Em = kernelMap B Im - D.amplitude m x • kernelMap B Fm by
        simp [Em, map_sub, map_smul]]
      change (kernelMap B Im).val - D.amplitude m x • (kernelMap B Fm).val +
        D.amplitude m x • ((kernelMap B Fm).val - D.factor m x • Fn.val) = _
      have hprod : D.amplitude (m+1) x = D.amplitude m x * D.factor m x :=
        Finset.prod_range_succ (fun h => D.factor h x) m
      rw [hI,hprod,mul_smul,smul_sub]
      abel
    rw [hsum'] at H
    rw [Finset.sum_range_succ]
    exact H

end SigmaModel.SpinPredictionBounds
