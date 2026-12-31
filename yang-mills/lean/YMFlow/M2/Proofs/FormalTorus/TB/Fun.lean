module

public import YMFlow.M2.Proofs.FormalTorus.TB.Vertex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import YMFlow.Lib.Gaussian.Gaussian03
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.M2.Statements.Heat
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Poly.Poly02
public import Mathlib.RingTheory.PowerSeries.Inverse
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Torus.Torus07
import YMFlow.Lib.Torus.Torus10
import YMFlow.Lib.Torus.Torus12

/-!
# x.formaltorus, helper: the functions on the torus

The paper's functions `torusYj` and `A ↦ f(periodic A)` agree, for fields `A` which vanish on the tree, with the
functions of the kernels `YT` and `q_* f`; `J B + Z` vanishes on the tree almost surely, so `formalAvgT` and
`FormalIntegrable` are those of the kernels. `ae_tree_zero`, `gammaT_tree`, `jmapT_tree` are copied from the M2 proof of
x.heatgauss (`HeatGauss/Torus.lean`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.FormalTorus.TB

open YMFlow YMFlow.M2 FZ PU

variable {N : ℕ} {ε : ℝ}

/-! ## Replacing the functions off the tree -/

section Replace

variable {Lc Lf : ℕ+} (b : ℕ) {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {Y Y' : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
  {f f' : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ} {B : Field (Torus Lc) (Lie N)}

/-- `J B + Z` vanishes on the tree almost surely. -/
theorem ae_free (hΓ : CovPSDT N Γ) (h0 : ∀ e, inTreeT b e → Γ e e = 0) (hJ : ∀ e f, inTreeT b e → J e f = 0)
    (B : Field (Torus Lc) (Lie N)) :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)), ∀ e, inTreeT b e →
      (applyJT J B + fieldOfCoord x) e = 0 := by
  filter_upwards [Lib.Torus.ae_tree_zero b Γ hΓ h0] with x hx e he
  simp [applyJT, hJ e _ he, hx e he]

theorem formalNum_congr (hΓ : CovPSDT N Γ) (h0 : ∀ e, inTreeT b e → Γ e e = 0)
    (hJ : ∀ e f, inTreeT b e → J e f = 0)
    (hY : ∀ j, 1 ≤ j → ∀ A, (∀ e, inTreeT b e → A e = 0) → Y j A B = Y' j A B)
    (hf : ∀ A, (∀ e, inTreeT b e → A e = 0) → f A B = f' A B) (k : ℕ) :
    formalNum Γ J Y f k B = formalNum Γ J Y' f' k B := by
  unfold formalNum
  refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
  unfold sumCompositions
  refine Finset.sum_congr rfl fun js _ => ?_
  split_ifs with h
  · unfold gaussExpT
    refine integral_congr_ae ?_
    filter_upwards [ae_free b hΓ h0 hJ B] with x hx
    rw [hf _ hx, Finset.prod_congr rfl fun i _ => hY _ (h.1 i) _ hx]
  · rfl

theorem formalAvgT_congr (hΓ : CovPSDT N Γ) (h0 : ∀ e, inTreeT b e → Γ e e = 0)
    (hJ : ∀ e f, inTreeT b e → J e f = 0)
    (hY : ∀ j, 1 ≤ j → ∀ A, (∀ e, inTreeT b e → A e = 0) → Y j A B = Y' j A B)
    (hf : ∀ A, (∀ e, inTreeT b e → A e = 0) → f A B = f' A B) (k : ℕ) :
    formalAvgT Γ J Y f k B = formalAvgT Γ J Y' f' k B := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rw [formalAvgT, formalAvgT]
  beta_reduce
  rw [formalNum_congr b hΓ h0 hJ hY hf k]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [ih i i.2, formalNum_congr (f := fun _ _ => 1) (f' := fun _ _ => 1) b hΓ h0 hJ hY (fun _ _ => rfl)]

theorem formalIntegrable_congr (hΓ : CovPSDT N Γ) (h0 : ∀ e, inTreeT b e → Γ e e = 0)
    (hJ : ∀ e f, inTreeT b e → J e f = 0)
    (hY : ∀ j, 1 ≤ j → ∀ A, (∀ e, inTreeT b e → A e = 0) → Y j A B = Y' j A B)
    (hf : ∀ A, (∀ e, inTreeT b e → A e = 0) → f A B = f' A B) {k : ℕ}
    (h : FormalIntegrable Γ J Y' f' k B) : FormalIntegrable Γ J Y f k B := by
  intro v hv js h1 hs
  obtain ⟨i1, i2⟩ := h v hv js h1 hs
  refine ⟨i1.congr ?_, i2.congr ?_⟩
  · filter_upwards [ae_free b hΓ h0 hJ B] with x hx
    rw [hf _ hx, Finset.prod_congr rfl fun i _ => hY _ (h1 i) _ hx]
  · filter_upwards [ae_free b hΓ h0 hJ B] with x hx
    rw [Finset.prod_congr rfl fun i _ => hY _ (h1 i) _ hx]

end Replace

/-! ## The values of push-forwards -/

/-- The value of a push-forward on a torus is the sum over the slots of `ℤ⁴`. -/
theorem kernEvalT_PG {X X' : Type} [Fintype X'] (q : X → X') {d : ℕ} {F : (Fin d → X × LieIdx N) → ℝ}
    (hF : Summable F) (V : X' → Lie N) :
    kernEvalT (PG q fun _ : Unit => F) V =
      ∑' s : Fin d → X × LieIdx N, F s * ∏ i, inner ℝ (lieBasis N (s i).2) (V (q (s i).1)) := by
  have hF' : Summable fun p : Unit × (Fin d → X × LieIdx N) => F p.2 :=
    (Equiv.punitProd (Fin d → X × LieIdx N)).summable_iff.2 hF
  have h := psh_pair (fun p : Unit × (Fin d → X × LieIdx N) => fun i => ((q (p.2 i).1, (p.2 i).2) : X' × LieIdx N))
    hF' fun t => ∏ i, inner ℝ (lieBasis N (t i).2) (V (t i).1)
  unfold kernEvalT PG
  refine (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans (h.trans ?_)
  refine ((Equiv.punitProd (Fin d → X × LieIdx N)).tsum_eq fun s : Fin d → X × LieIdx N =>
    (∏ i, inner ℝ (lieBasis N (s i).2) (V (q (s i).1))) * F s).trans ?_
  exact tsum_congr fun s => mul_comm _ _

theorem eval_summable {X X' : Type} [Finite X'] (q : X → X') {d : ℕ} {F : (Fin d → X × LieIdx N) → ℝ}
    (hF : Summable F) (V : X' → Lie N) :
    Summable fun s : Fin d → X × LieIdx N => F s * ∏ i, inner ℝ (lieBasis N (s i).2) (V (q (s i).1)) :=
  (summable_bdd_mul (fun (s : Fin d → X × LieIdx N) i => ((q (s i).1, (s i).2) : X' × LieIdx N)) hF
    fun t => ∏ i, inner ℝ (lieBasis N (t i).2) (V (t i).1)).congr fun _ => mul_comm _ _

/-- **The output**: the polynomial on the torus of the push-forward is the value at the periodic extension. -/
theorem polyEvalT_push {Lc : ℕ+} (P : ZPoly N) {D : ℕ} (hP : P.DegLE D) (hs : ∀ d, Summable (P d))
    (B : Field (Torus Lc) (Lie N)) :
    polyEvalT (fun d => PG (projLink Lc) fun _ : Unit => P d) D B = P.eval (periodic Lc B) := by
  rw [Lib.OneStep.eval_eq_sum P hP]
  exact Finset.sum_congr rfl fun d _ => kernEvalT_PG (projLink Lc) (hs d) B

/-! ## The input polynomial and the vertices -/

theorem toFine_tsum (b : ℕ) (f : ZPoly N) (d : ℕ) (V : FineZ b ⊕ Link ℤ → Lie N) (A : Field ℤ (Lie N))
    (hV : ∀ x : FineZ b, V (Sum.inl x) = A x.1) (hA : ∀ e, inTree b e → A e = 0) :
    ∑' s : Fin d → MSlot (FineZ b) (Link ℤ) N, ZPoly.toFine b f d s * ∏ i, inner ℝ (lieBasis N (s i).2) (V (s i).1) =
      ∑' s : Fin d → Link ℤ × LieIdx N, f d s * ∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1) := by
  let φ : (Fin d → FineZ b × LieIdx N) → (Fin d → MSlot (FineZ b) (Link ℤ) N) :=
    fun t i => (Sum.inl (t i).1, (t i).2)
  have hφ : Injective φ := fun t t' h => funext fun i => by
    have := congrFun h i
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at this
    exact Prod.ext this.1 this.2
  let ψ : (Fin d → FineZ b × LieIdx N) → (Fin d → Link ℤ × LieIdx N) := fun t i => ((t i).1.1, (t i).2)
  have hψ : Injective ψ := fun t t' h => funext fun i => by
    have := congrFun h i
    simp only [ψ, Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  rw [← hφ.tsum_eq, ← hψ.tsum_eq]
  · refine tsum_congr fun t => ?_
    have h1 : ∀ i, ((φ t i).1).isLeft = true := fun i => rfl
    simp only [ZPoly.toFine, fineSlots, dif_pos h1]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    exact congrArg _ (hV (t i).1)
  · intro s hs
    by_cases h : ∀ i, ¬ inTree b (s i).1
    · exact ⟨fun i => (⟨(s i).1, h i⟩, (s i).2), rfl⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine absurd ?_ hs
      show f d s * ∏ i, inner ℝ (lieBasis N (s i).2) (A (s i).1) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hA _ hi, inner_zero_right]), mul_zero]
  · intro s hs
    by_cases h : ∀ i, (s i).1.isLeft = true
    · refine ⟨fun i => ((s i).1.getLeft (h i), (s i).2), funext fun i => ?_⟩
      simp only [φ, Sum.inl_getLeft]
    · refine absurd ?_ hs
      show ZPoly.toFine b f d s * _ = 0
      simp [ZPoly.toFine, fineSlots, h]

/-- **The input**: for `A` vanishing on the tree, the function of `q_* f` is `f(periodic A)`. -/
theorem polyFn_input {b : ℕ} {Lc Lf : ℕ+} (hb : b ∣ (Lf : ℕ)) (f : ZPoly N) {D : ℕ} (hf : f.DegLE D)
    (hs : ∀ d, Summable (f.toFine b d)) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) :
    PolyBridge.polyFn (PF (qFi b Lf) (projLink Lc) (f.toFine b)) D A B = f.eval (periodic Lf A) := by
  rw [Lib.OneStep.eval_eq_sum f hf]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine (kernEvalT_PG (Sum.map (qFi b Lf) (projLink Lc)) (hs d) (Sum.elim A B)).trans ?_
  exact toFine_tsum b f d (fun p => Sum.elim A B (Sum.map (qFi b Lf) (projLink Lc) p)) (periodic Lf A)
    (fun x => rfl) fun e he => hA _ ((Lib.Torus.inTree_iff_inTreeT hb e).1 he)

theorem kernEvalT_extT (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (F : MKern (FreeT b Lf) (Link (Torus Lc)) N d)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    kernEvalT (extT b Lc Lf F) (Sum.elim A B) = kernEvalT F (Sum.elim (fun x => A x.1) B) := by
  classical
  have hi : Injective fun (t0 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) k => inc b Lc Lf (t0 k) :=
    fun t t' h => funext fun k => inc_injective b Lc Lf (congrFun h k)
  unfold kernEvalT
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun
    (t0 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) k => inc b Lc Lf (t0 k))), Finset.sum_image
      fun t _ t' _ h => hi h]
  · refine Finset.sum_congr rfl fun t0 _ => ?_
    rw [extT_inc]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
    rcases ht : t0 k with ⟨x | c, α⟩ <;> simp [inc, ht]
  · intro t _ ht
    rw [extT_neg _ _ _ _ fun ⟨t0, h0⟩ => ht (Finset.mem_image.2 ⟨t0, Finset.mem_univ _, h0⟩), zero_mul]

/-- The vertex functions `torusYj` are the functions of the kernels `YT`, for `A` vanishing on the tree. -/
theorem polyFn_YT (hD : DerivNorm.Stmt N) (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) {j : ℕ}
    (hj : 1 ≤ j) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    torusYj K W H j A B = PolyBridge.polyFn (YT K H q (actionForms W) Lc Lf j) (j + 2) A B := by
  rw [Lib.Torus.partTorus hD K c Cj q W H Lc Lf hL j hj A B hA]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold YT
  rw [if_neg (by omega), kernEvalT_extT]

theorem YT_deg (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) (Lc Lf : ℕ+) (j : ℕ) :
    (YT K H q G Lc Lf j).DegLE (j + 2) := by
  intro d hd
  unfold YT
  split_ifs with hj
  · rfl
  · funext t
    have h0 : seedT K H q G Lc Lf j d = 0 := (Lib.Gaussian.partDeg K H q G).2 Lc Lf j (by omega) d (Or.inl (by omega))
    rw [h0]
    by_cases h : ∃ t0 : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N, (fun k => inc K.b Lc Lf (t0 k)) = t
    · obtain ⟨t0, rfl⟩ := h
      rw [extT_inc]; rfl
    · rw [extT_neg _ _ _ _ h]; rfl

end YMFlow.M2.Proofs.FormalTorus.TB
