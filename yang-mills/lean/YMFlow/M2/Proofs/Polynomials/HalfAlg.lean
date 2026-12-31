module

public import YMFlow.M2.Proofs.Polynomials.RGlob
public import YMFlow.Lib.Poly.PA1
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Paper.Defs.S9
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: the recombination of (e.halfway), Minkowski for finite sums, `InterpHyp` of polynomials

The identity behind the induction step of (e.halfway): with `⟨f⟩_0 = E f` and (e.formalrec)
`⟨f⟩_{j+1} = -Σ_{i=0}^{j} ⟨Q_{i+1}⟩_{j-i}` (`Q_i = 𝓜_{Y_i} f`),
`⟨f⟩ - Σ_{j≤n} s^j⟨f⟩_j + ⟨𝓜_𝓡 f⟩ = Ψ + (⟨1⟩-1)E f - Σ_{i=1}^n s^i Φ_{n-i}(Q_i) + Σ_{i=1}^n s^i ⟨𝓜_𝓡 Q_i⟩`,
`Ψ = ⟨f⟩ - ⟨1⟩E f + Σ_i s^i⟨Q_i⟩ + ⟨𝓜_𝓡 f⟩` the argument of (e.onerecursion).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory YMFlow
open scoped ENNReal

theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, g i = ∑ i ∈ Finset.range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The double sum of (e.formalrec). -/
theorem sum_formal_rec (n : ℕ) (s E : ℝ) (fa : ℕ → ℝ) (qk : ℕ → ℕ → ℝ) (h0 : fa 0 = E)
    (hrec : ∀ j, j < n → fa (j + 1) = -∑ i ∈ Finset.range (j + 1), qk (i + 1) (j - i)) :
    ∑ j ∈ Finset.range (n + 1), s ^ j * fa j =
      E - ∑ i ∈ Finset.range n, s ^ (i + 1) * ∑ k ∈ Finset.range (n - i), s ^ k * qk (i + 1) k := by
  rw [Finset.sum_range_succ', pow_zero, one_mul, h0, add_comm, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_congr rfl fun j hj => by rw [hrec j (Finset.mem_range.1 hj)]]
  simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun i => Finset.Ico i n)
    (fun j i => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel_left, ← mul_assoc, ← pow_add]
  ring_nf

/-- **The recombination of (e.halfway).** -/
theorem half_algebra (n : ℕ) (s a one E mR : ℝ) (fa q mRq : ℕ → ℝ) (qk : ℕ → ℕ → ℝ) (h0 : fa 0 = E)
    (hrec : ∀ j, j < n → fa (j + 1) = -∑ i ∈ Finset.range (j + 1), qk (i + 1) (j - i)) :
    a - ∑ j ∈ Finset.range (n + 1), s ^ j * fa j + mR =
      (a - one * E + (∑ i ∈ Finset.Icc 1 n, s ^ i * q i + mR)) + (one - 1) * E -
        ∑ i ∈ Finset.Icc 1 n, s ^ i * (q i - ∑ k ∈ Finset.range (n - i + 1), s ^ k * qk i k + mRq i) +
        ∑ i ∈ Finset.Icc 1 n, s ^ i * mRq i := by
  rw [sum_formal_rec n s E fa qk h0 hrec]
  simp only [sum_Icc_one]
  have e1 : ∀ i ∈ Finset.range n, n - (i + 1) + 1 = n - i := fun i hi => by
    rw [Finset.mem_range] at hi; omega
  have e2 : ∑ i ∈ Finset.range n, s ^ (i + 1) * (q (i + 1) -
      ∑ k ∈ Finset.range (n - (i + 1) + 1), s ^ k * qk (i + 1) k + mRq (i + 1)) =
      ∑ i ∈ Finset.range n, s ^ (i + 1) * (q (i + 1) -
      ∑ k ∈ Finset.range (n - i), s ^ k * qk (i + 1) k + mRq (i + 1)) :=
    Finset.sum_congr rfl fun i hi => by rw [e1 i hi]
  rw [e2]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **Minkowski's inequality for finite sums** in `‖·‖_{p,𝒰}`. -/
theorem normPU_sum_le {X ι : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} {p : ℝ} (hp : 1 ≤ p)
    (s : Finset ι) (g : ι → X → ℝ) (hg : ∀ i ∈ s, AEMeasurable (g i) (P.restrict 𝒰)) :
    normPU P 𝒰 p (fun V => ∑ i ∈ s, g i V) ≤ ∑ i ∈ s, normPU P 𝒰 p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold normPU
    simp only [enorm_zero]
    rw [ENNReal.zero_rpow_of_pos (by linarith), lintegral_zero, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 (by linarith))]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hgi := hg i (Finset.mem_insert_self i s)
    have hgs : ∀ j ∈ s, AEMeasurable (g j) (P.restrict 𝒰) := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    refine (Lib.OneStep.normPU_add_le hp hgi (Finset.aemeasurable_fun_sum s hgs)).trans ?_
    exact add_le_add le_rfl (ih hgs)

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **(e.interpolation) applies to polynomials**: `InterpHyp` for `(A, B) ↦ P(A, B)`. -/
theorem interpHyp_polyFn (F : Flow K) (m : ℕ)
    (P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N) (d : ℕ) :
    InterpHyp F m (M2.PolyBridge.polyFn P d) := by
  intro B
  set Z := YMFlow.Lib.Taylor.ztCLM N K.b (F.side m)
  let c : YMFlow.Lib.Poly.Sl (F.side (m + 1)) (F.side m) N → Field (Torus (F.side m)) (Lie N) → ℝ :=
    fun v A => YMFlow.Lib.Poly.cW (Z A) B v
  have hc : ∀ v, Function.HasTemperateGrowth (c v) := by
    rintro ⟨e | f, α⟩
    · have : c (Sum.inl e, α) = ⇑((innerSL ℝ (lieBasis N α)).comp
          ((ContinuousLinearMap.proj e : Field (Torus (F.side m)) (Lie N) →L[ℝ] Lie N).comp Z)) := by
        funext A; rfl
      rw [this]
      exact ContinuousLinearMap.hasTemperateGrowth _
    · exact Function.HasTemperateGrowth.const (E := Field (Torus (F.side m)) (Lie N))
        (inner ℝ (lieBasis N α) (B f))
  have hg : (fun A : Field (Torus (F.side m)) (Lie N) => M2.PolyBridge.polyFn P d (zeroTree K.b A) B) =
      fun A => MvPolynomial.eval (fun v => c v A) (YMFlow.Lib.Gaussian.polyF P d) := by
    funext A
    rw [YMFlow.Lib.Poly.polyFn_eq]
    simp only [c, Z, YMFlow.Lib.Taylor.ztCLM_apply]
  have hT := YMFlow.Lib.Poly.interp_of_temperate _ (YMFlow.Lib.Poly.temperate_eval c hc
    (YMFlow.Lib.Gaussian.polyF P d))
  refine ⟨by rw [hg]; exact hT.1, ?_⟩
  obtain ⟨C, q, h⟩ := hT.2
  refine ⟨C, q, fun A hA => ?_⟩
  have hz : zeroTree K.b A = A := funext fun e => by
    unfold zeroTree
    split_ifs with h
    · exact (hA e h).symm
    · rfl
  have e : M2.PolyBridge.polyFn P d A B = MvPolynomial.eval (fun v => c v A) (YMFlow.Lib.Gaussian.polyF P d) := by
    have := congrFun hg A
    simp only [hz] at this
    exact this
  rw [e, hg]
  exact h A

end YMFlow.M2.Proofs.Polynomials
