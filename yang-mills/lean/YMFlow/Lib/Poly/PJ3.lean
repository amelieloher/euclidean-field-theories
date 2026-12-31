module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Topology.MetricSpace.Thickening
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Poly.PJ1
public import YMFlow.Lib.Poly.PJ2
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Group
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Main
public import YMFlow.Paper.Defs.S12

/-!
# YMFlow.Lib.Poly.PJ3

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.LocalCoeff.TP`: `TPF`, `lie_subsingleton`, `lieIdx_empty`, `kern_succ_eq`, `eval_small`, `tkz_zero`, `compW_small`, `compWPoly_small_zero`, `isSymm_small`, `nonConst_small`, `wnorm_small`, `toForm_succ_small`, …
- `YMFlow.M2.Proofs.LocalCoeff.Add`: `Good`, `zero`, `mono`, `add`, `smul`, `neg`, `sub`, `sum`, `cs`, `summable_fin`, `eval_add_of`, `eval_add_fin`, …
- `YMFlow.M2.Proofs.LocalCoeff.Init`: `iteratedFDeriv_comp_clm_at`, `wX`, `LX`, `LX_apply`, `LX_single`, `phi_eq`, `tk_eq`, `tk_symm`, `tk_off`, `P0`, `P0_degLE`, `P0_symm`, …
- `YMFlow.M2.Proofs.LocalCoeff.StepB`: `a_bound`, `parity_congr`, `parity_zero`, `parity_add`, `parity_sum`, `common`, `dsc`, `good_compWPoly`, `avg_zero`, `good_avg`, `avg_add`, `avg_compW_add`, …
- `YMFlow.M2.Proofs.LocalCoeff.Chain`: `vanish_smul`, `vanish_deg0`, `le_of_forall_delta`, `wnorm_toZ_le`, `chainT`, `chainT_zero_steps`, `chainT_succ`, `Tm_good`, `Tm_add`, `Tm_zero`, `chainT_good`, `Tm_const`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow M2

variable {N : ℕ}

/-- The clauses of l.treepoly (i). -/
def TPF (N : ℕ) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ d k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ZPoly N, P.DegLE d → P.IsSymm →
    ZPoly.wnorm ν P ≠ ⊤ →
      (∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite →
        AnalyticAt ℝ (fun s => P.eval (Wfill s A)) 0 ∧ compW P k A = (compWPoly P k).eval A) ∧
      (compWPoly P k).DegLE (d + k) ∧ (compWPoly P k).IsSymm ∧
      ZPoly.wnorm (ν / 2) (compWPoly P k) ≤ ENNReal.ofReal C * ZPoly.wnorm ν P ∧
      (∀ j : ℕ, YMFlow.M2.ZPolyParity P j → YMFlow.M2.ZPolyParity (compWPoly P k) (j + k)) ∧
      (∀ l : ℕ, (CKern.toForm (compWPoly P 0 l)).VanishesOnGrad) ∧
      ((∀ l : ℕ, (CKern.toForm (P l)).VanishesOnGrad) → compWPoly P 0 = P) ∧
      (P.DegLE 0 → 1 ≤ k → compWPoly P k = 0)

/-! ## `N ≤ 1` -/

theorem lie_subsingleton (hN : N ≤ 1) : Subsingleton (Lie N) := by
  refine ⟨fun X Y => ?_⟩
  have h0 : ∀ Z : Lie N, Z.mat = 0 := by
    intro Z
    have ht : Z.mat.trace = 0 := (Z : ↥(lieSub N)).2.2
    have hsub : ∀ i j : Fin N, i = j := fun i j => by
      apply Fin.ext; have := i.2; have := j.2; omega
    ext i j
    rw [hsub i j]
    rw [Matrix.trace, Finset.sum_eq_single j (fun b _ hb => absurd (hsub b j) hb)
      (fun h => absurd (Finset.mem_univ j) h)] at ht
    simpa using ht
  exact Subtype.ext ((h0 X).trans (h0 Y).symm)

theorem lieIdx_empty (hN : N ≤ 1) : IsEmpty (LieIdx N) := by
  haveI := lie_subsingleton hN
  have h : Module.finrank ℝ (Lie N) = 0 := Module.finrank_zero_of_subsingleton
  unfold LieIdx
  rw [h]
  infer_instance

section Small

variable (hN : N ≤ 1)
include hN

theorem kern_succ_eq {d : ℕ} (F G : CKern (Link ℤ) N (d + 1)) : F = G := by
  haveI := lieIdx_empty hN
  funext x
  exact isEmptyElim (x 0).2

theorem eval_small (P : ZPoly N) (A : Field ℤ (Lie N)) : P.eval A = P 0 Fin.elim0 := by
  haveI := lieIdx_empty hN
  unfold ZPoly.eval
  rw [tsum_eq_single 0 fun d hd => ?_]
  · rw [tsum_eq_single (Fin.elim0 : Fin 0 → YMFlow.Lib.Taylor.Slot N) fun b hb => absurd (fin0_eq b) hb]
    simp
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    haveI : IsEmpty (Fin (d' + 1) → YMFlow.Lib.Taylor.Slot N) := ⟨fun x => isEmptyElim (x 0).2⟩
    exact tsum_empty

omit hN in
theorem tkz_zero (g : Field ℤ (Lie N) → ℝ) (s : Fin 0 → Link ℤ × LieIdx N) : taylorKernelZ g 0 s = g 0 := by
  unfold taylorKernelZ
  simp

theorem compW_small (P : ZPoly N) (k : ℕ) (A : Field ℤ (Lie N)) :
    compW P k A = if k = 0 then P 0 Fin.elim0 else 0 := by
  unfold compW
  simp only [eval_small hN]
  exact YMFlow.Lib.Misc.tc_const _ k

theorem compWPoly_small_zero (P : ZPoly N) (k : ℕ) (s : Fin 0 → Link ℤ × LieIdx N) :
    compWPoly P k 0 s = if k = 0 then P 0 Fin.elim0 else 0 := by
  unfold compWPoly
  rw [tkz_zero, compW_small hN]

theorem isSymm_small (P : ZPoly N) : P.IsSymm := by
  intro d s σ
  cases d with
  | zero => rw [fin0_eq (s ∘ σ), fin0_eq s]
  | succ d => rw [kern_succ_eq hN (P (d + 1)) 0]; rfl

theorem nonConst_small (P : ZPoly N) : YMFlow.M2.nonConst P = 0 := by
  funext d
  cases d with
  | zero => rfl
  | succ d => rw [nonConst_succ]; exact kern_succ_eq hN _ _

theorem wnorm_small (ν : ℝ) (P : ZPoly N) : ZPoly.wnorm ν P = ENNReal.ofReal |YMFlow.M2.constTerm P| := by
  rw [wnorm_split, nonConst_small hN, wnorm_zero, add_zero]

theorem toForm_succ_small {d : ℕ} (F : CKern (Link ℤ) N (d + 1)) : CKern.toForm F = 0 := by
  haveI := lieIdx_empty hN
  funext es
  haveI : IsEmpty (Fin (d + 1) → LieIdx N) := ⟨fun x => isEmptyElim (x 0)⟩
  simp [CKern.toForm]

theorem vanish_small {l : ℕ} (F : CKern (Link ℤ) N l) : (CKern.toForm F).VanishesOnGrad := by
  intro A i φ
  cases l with
  | zero => exact i.elim0
  | succ l =>
    rw [toForm_succ_small hN F]
    simp [Form.evalFin]

theorem tpf_of_le_one : TPF N := by
  intro ν _ d k
  refine ⟨1, zero_le_one, fun P _ _ _ => ?_⟩
  have hc : ∀ s : Fin 0 → Link ℤ × LieIdx N, s = Fin.elim0 := fin0_eq
  refine ⟨fun A _ => ⟨?_, ?_⟩, ?_, isSymm_small hN _, ?_, ?_, fun l => vanish_small hN _, ?_, ?_⟩
  · simp only [eval_small hN]
    exact analyticAt_const
  · rw [compW_small hN, eval_small hN, compWPoly_small_zero hN]
  · intro d' hd'
    obtain ⟨d'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d' ≠ 0)
    exact kern_succ_eq hN _ _
  · rw [wnorm_small hN, wnorm_small hN, ENNReal.ofReal_one, one_mul, YMFlow.M2.constTerm, YMFlow.M2.constTerm,
      compWPoly_small_zero hN]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs <;> simp
  · intro j hj l hl
    cases l with
    | zero =>
      funext s
      rw [compWPoly_small_zero hN]
      split_ifs with hk
      · subst hk
        rw [hc s] at *
        have := hj 0 (by simpa using hl)
        rw [this]
      · rfl
    | succ l => exact kern_succ_eq hN _ _
  · intro _
    funext l s
    cases l with
    | zero => rw [compWPoly_small_zero hN, if_pos rfl, hc s]
    | succ l => exact congrFun (kern_succ_eq hN _ _) s
  · intro _ hk
    funext l s
    cases l with
    | zero => rw [compWPoly_small_zero hN, if_neg (by omega)]; rfl
    | succ l => exact congrFun (kern_succ_eq hN _ _) s

end Small

theorem tpf (hTP : YMFlow.M2.TreePolyN.Stmt N) : TPF N := by
  by_cases hN : 2 ≤ N
  · exact (hTP hN).1
  · exact tpf_of_le_one (by omega)

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset Filter M2
open scoped Topology ContDiff

variable {N : ℕ}

/-- A polynomial of degree at most `D` with symmetric kernels and a finite norm with a positive rate. -/
def Good (P : ZPoly N) (D : ℕ) : Prop :=
  P.DegLE D ∧ P.IsSymm ∧ ∃ ν : ℝ, 0 < ν ∧ ZPoly.wnorm ν P ≠ ⊤

theorem Good.zero (D : ℕ) : Good (0 : ZPoly N) D :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, 1, one_pos, by rw [wnorm_zero]; exact ENNReal.zero_ne_top⟩

theorem Good.mono {P : ZPoly N} {D D' : ℕ} (h : Good P D) (hD : D ≤ D') : Good P D' :=
  ⟨fun d hd => h.1 d (by omega), h.2.1, h.2.2⟩

theorem Good.add {P Q : ZPoly N} {D : ℕ} (hP : Good P D) (hQ : Good Q D) : Good (P + Q) D := by
  obtain ⟨hPD, hPS, ν, hν, hPn⟩ := hP
  obtain ⟨hQD, hQS, ν', hν', hQn⟩ := hQ
  refine ⟨fun d hd => by simp [hPD d hd, hQD d hd], fun d s σ => by simp [hPS d s σ, hQS d s σ],
    min ν ν', lt_min hν hν', ?_⟩
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hPn, hQn⟩) ((wnorm_add_le _ P Q).trans ?_)
  exact add_le_add (wnorm_mono (min_le_left _ _) P) (wnorm_mono (min_le_right _ _) Q)

theorem Good.smul {P : ZPoly N} {D : ℕ} (hP : Good P D) (c : ℝ) : Good (c • P) D := by
  obtain ⟨hPD, hPS, ν, hν, hPn⟩ := hP
  refine ⟨fun d hd => by simp [hPD d hd], fun d s σ => by simp [hPS d s σ], ν, hν, ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hPn) (wnorm_smul_le ν c P)

theorem Good.neg {P : ZPoly N} {D : ℕ} (hP : Good P D) : Good (-P) D := by
  have := hP.smul (-1)
  rwa [neg_one_smul] at this

theorem Good.sub {P Q : ZPoly N} {D : ℕ} (hP : Good P D) (hQ : Good Q D) : Good (P - Q) D := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem Good.sum {ι : Type} (s : Finset ι) {f : ι → ZPoly N} {D : ℕ} (h : ∀ i ∈ s, Good (f i) D) :
    Good (∑ i ∈ s, f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## Values -/

theorem summable_fin (R : ZPoly N) {A : Field ℤ (Lie N)} (hA : {e | A e ≠ 0}.Finite) (d : ℕ) :
    Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N => R d x * ∏ i, inner ℝ (lieBasis N (x i).2) (A (x i).1) := by
  classical
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ => hA.toFinset ×ˢ Finset.univ)
    fun x hx => ?_
  rw [Fintype.mem_piFinset] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have h0 : A (x i).1 = 0 := by
    by_contra h
    exact hi (Finset.mem_product.2 ⟨hA.mem_toFinset.2 h, Finset.mem_univ _⟩)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, inner_zero_right]), mul_zero]

theorem eval_add_of (P Q : ZPoly N) (A : Field ℤ (Lie N)) {D : ℕ} (hP : P.DegLE D) (hQ : Q.DegLE D)
    (hsP : ∀ d, Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N => P d x * ∏ i, inner ℝ (lieBasis N (x i).2) (A (x i).1))
    (hsQ : ∀ d, Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N => Q d x * ∏ i, inner ℝ (lieBasis N (x i).2) (A (x i).1)) :
    (P + Q).eval A = P.eval A + Q.eval A := by
  unfold ZPoly.eval
  have hz : ∀ R : ZPoly N, R.DegLE D → ∀ d ∉ Finset.range (D + 1),
      ∑' x : Fin d → YMFlow.Lib.Taylor.Slot N, R d x * ∏ i, inner ℝ (lieBasis N (x i).2) (A (x i).1) = 0 := by
    intro R hR d hd
    rw [hR d (by simpa using hd)]
    simp
  have hPQ : (P + Q).DegLE D := fun d hd => by simp [hP d hd, hQ d hd]
  rw [tsum_eq_sum (hz _ hPQ), tsum_eq_sum (hz _ hP), tsum_eq_sum (hz _ hQ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← (hsP d).tsum_add (hsQ d)]
  exact tsum_congr fun x => by simp only [Pi.add_apply, add_mul]

theorem eval_add_fin (P Q : ZPoly N) {A : Field ℤ (Lie N)} (hA : {e | A e ≠ 0}.Finite) {D : ℕ}
    (hP : P.DegLE D) (hQ : Q.DegLE D) : (P + Q).eval A = P.eval A + Q.eval A :=
  eval_add_of P Q A hP hQ (summable_fin P hA) (summable_fin Q hA)

theorem eval_smul_LocalCoeff (c : ℝ) (P : ZPoly N) (A : Field ℤ (Lie N)) : (c • P).eval A = c * P.eval A := by
  unfold ZPoly.eval
  rw [← tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- A finitely supported field is a field `A_t`. -/
theorem exists_At (A : Field ℤ (Lie N)) (hA : {e | A e ≠ 0}.Finite) :
    ∃ (d : ℕ) (sl : Fin d → YMFlow.Lib.Taylor.Slot N) (t₀ : Fin d → ℝ), At sl t₀ = A := by
  classical
  set S := hA.toFinset
  set Z : Finset (YMFlow.Lib.Taylor.Slot N) := S ×ˢ Finset.univ
  let eqv := Z.equivFin
  refine ⟨Z.card, fun i => (eqv.symm i).1, fun i => YMFlow.Lib.Taylor.coord A (eqv.symm i).1, ?_⟩
  funext e
  have h1 : ∀ f : YMFlow.Lib.Taylor.Slot N → Lie N, ∑ i, f (eqv.symm i).1 = ∑ z ∈ Z, f z := fun f => by
    rw [← Finset.sum_coe_sort Z]
    exact Equiv.sum_comp eqv.symm (fun z => f z.1)
  rw [At, Finset.sum_apply]
  simp only [Pi.smul_apply]
  rw [h1 fun z => YMFlow.Lib.Taylor.coord A z • (Pi.single z.1 (lieBasis N z.2) : Field ℤ (Lie N)) e, Finset.sum_product]
  simp only [Pi.single_apply, smul_ite, smul_zero]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => S) (fun _ _ => by simp)]
  by_cases he : e ∈ S
  · simp only [Finset.sum_ite_eq, if_pos he, YMFlow.Lib.Taylor.coord]
    exact (lieBasis N).sum_repr' (A e)
  · have hAe : A e = 0 := by
      by_contra h
      exact he (hA.mem_toFinset.2 h)
    simp only [Finset.sum_ite_eq, if_neg he, Finset.sum_const_zero, hAe]

/-! ## Linearity of the compositions -/

theorem curve_tendsto {d : ℕ} (t₀ : Fin d → ℝ) :
    Tendsto (fun s : ℝ => (t₀, s)) (𝓝 0) (𝓝 (t₀, (0 : ℝ))) :=
  (continuous_const.prodMk continuous_id).tendsto 0

theorem compW_add {P Q : ZPoly N} {D : ℕ} (hPD : P.DegLE D) (hQD : Q.DegLE D)
    (hPc : ∀ d, Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N => |P d x|)
    (hQc : ∀ d, Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N => |Q d x|) (k : ℕ) {A : Field ℤ (Lie N)}
    (hA : {e | A e ≠ 0}.Finite) : compW (P + Q) k A = compW P k A + compW Q k A := by
  obtain ⟨d, sl, t₀, rfl⟩ := exists_At A hA
  have hev : (fun s => (P + Q).eval (Wfill s (At sl t₀))) =ᶠ[𝓝 0]
      fun s => P.eval (Wfill s (At sl t₀)) + Q.eval (Wfill s (At sl t₀)) := by
    filter_upwards [(curve_tendsto t₀).eventually (summable_near sl t₀ P hPc),
      (curve_tendsto t₀).eventually (summable_near sl t₀ Q hQc)] with s h1 h2
    exact eval_add_of P Q _ hPD hQD (fun d => (h1 d).of_abs) (fun d => (h2 d).of_abs)
  have hsm : ∀ R : ZPoly N, R.DegLE D → (∀ d, Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N => |R d x|) →
      Sm fun s => R.eval (Wfill s (At sl t₀)) := fun R hR hRc =>
    (eval_contDiffAt sl t₀ R hR hRc).comp (0 : ℝ) ((contDiff_const.prodMk contDiff_id).contDiffAt)
  unfold compW
  rw [taylorCoeff, hev.iteratedDeriv_eq k, ← taylorCoeff, tc_add (hsm P hPD hPc) (hsm Q hQD hQc)]

theorem compWPoly_add (hT : TPF N) {P Q : ZPoly N} {D : ℕ} (hP : Good P D) (hQ : Good Q D) (k : ℕ) :
    compWPoly (P + Q) k = compWPoly P k + compWPoly Q k := by
  obtain ⟨hPD, hPS, νP, hνP, hPn⟩ := hP
  obtain ⟨hQD, hQS, νQ, hνQ, hQn⟩ := hQ
  obtain ⟨_, -, hTP⟩ := hT νP hνP D k
  obtain ⟨_, -, hTQ⟩ := hT νQ hνQ D k
  have tP := hTP P hPD hPS hPn
  have tQ := hTQ Q hQD hQS hQn
  funext l
  refine tk_eq_of_eval (R := compWPoly P k + compWPoly Q k) (d := D + k)
    (fun d hd => by simp [tP.2.1 d hd, tQ.2.1 d hd])
    (fun d s σ => by simp [tP.2.2.1 d s σ, tQ.2.2.1 d s σ]) (fun A hA => ?_) l
  rw [compW_add hPD hQD (summable_coef hνP.le hPn) (summable_coef hνQ.le hQn) k hA,
    (tP.1 A hA).2, (tQ.1 A hA).2, eval_add_fin _ _ hA tP.2.1 tQ.2.1]

theorem compWPoly_smul (hT : TPF N) {P : ZPoly N} {D : ℕ} (hP : Good P D) (c : ℝ) (k : ℕ) :
    compWPoly (c • P) k = c • compWPoly P k := by
  obtain ⟨hPD, hPS, νP, hνP, hPn⟩ := hP
  obtain ⟨_, -, hTP⟩ := hT νP hνP D k
  have tP := hTP P hPD hPS hPn
  funext l
  refine tk_eq_of_eval (R := c • compWPoly P k) (d := D + k)
    (fun d hd => by simp [tP.2.1 d hd]) (fun d s σ => by simp [tP.2.2.1 d s σ]) (fun A hA => ?_) l
  rw [YMFlow.Lib.Poly.eval_smul_LocalCoeff, ← (tP.1 A hA).2]
  unfold compW
  simp only [YMFlow.Lib.Poly.eval_smul_LocalCoeff]
  exact YMFlow.Lib.Taylor.taylorCoeff_const_mul c _ k

theorem compWPoly_zero' (hT : TPF N) (k : ℕ) : compWPoly (0 : ZPoly N) k = 0 := by
  have h := compWPoly_smul hT (Good.zero 0) 0 k
  rwa [zero_smul, zero_smul] at h

theorem compWPoly_sub (hT : TPF N) {P Q : ZPoly N} {D : ℕ} (hP : Good P D) (hQ : Good Q D) (k : ℕ) :
    compWPoly (P - Q) k = compWPoly P k - compWPoly Q k := by
  rw [sub_eq_add_neg, compWPoly_add hT hP hQ.neg, ← neg_one_smul ℝ Q, compWPoly_smul hT hQ,
    neg_one_smul, sub_eq_add_neg]

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset
open scoped ENNReal ContDiff

variable {N : ℕ}

/-- The iterated derivative of `f∘L` at `x` for `f` of class `C^i` near `Lx`. -/
theorem iteratedFDeriv_comp_clm_at {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : G →L[ℝ] E)
    {f : E → F} {x : G} {i : ℕ} (hf : ContDiffAt ℝ (i : WithTop ℕ∞) f (L x)) :
    iteratedFDeriv ℝ i (f ∘ L) x = (iteratedFDeriv ℝ i f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  have hv' : IsOpen (L ⁻¹' v) := hv.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen i hv' (show x ∈ L ⁻¹' v from hxv),
    ← iteratedFDerivWithin_of_isOpen i hv hxv]
  exact L.iteratedFDerivWithin_comp_right (hfu.mono hvu) hv.uniqueDiffOn hv'.uniqueDiffOn hxv le_rfl

variable (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))

/-- The direction `δ_e u_α` on the links of `X`. -/
def wX (z : YMFlow.Lib.Taylor.Slot N) : X → Lie N := fun x => (Pi.single z.1 (lieBasis N z.2) : Field ℤ (Lie N)) x.1

/-- `t ↦ (Σ_i t_iδ_{e_i}u_{α_i})|_X`. -/
def LX {d : ℕ} (s : Fin d → YMFlow.Lib.Taylor.Slot N) : (Fin d → ℝ) →L[ℝ] (X → Lie N) :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight (wX X (s i))

theorem LX_apply {d : ℕ} (s : Fin d → YMFlow.Lib.Taylor.Slot N) (t : Fin d → ℝ) (x : X) :
    LX X s t x = At s t x.1 := by
  simp [LX, wX, At, Finset.sum_apply]

theorem LX_single {d : ℕ} (s : Fin d → YMFlow.Lib.Taylor.Slot N) (k : Fin d) : LX X s (Pi.single k 1) = wX X (s k) := by
  simp [LX, Pi.single_apply]

theorem phi_eq (hDep : DependsOn F (X : Set (Link ℤ))) {d : ℕ} (s : Fin d → YMFlow.Lib.Taylor.Slot N) :
    (fun t => F (expField (At s t))) = chart F X 1 ∘ LX X s := by
  funext t
  simp only [Function.comp, chart]
  refine hDep _ _ fun e he => ?_
  have he' : e ∈ X := he
  simp only [expField, expMul, extendZero, dif_pos he', LX_apply, Pi.one_apply, mul_one]

theorem tk_eq (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (d : ℕ)
    (s : Fin d → YMFlow.Lib.Taylor.Slot N) : taylorKernelZ (fun A => F (expField A)) d s =
      (d.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ d (chart F X 1) 0 (fun k => wX X (s k)) := by
  unfold taylorKernelZ
  have e1 : (fun t : Fin d → ℝ => F (expField (∑ i, t i • Pi.single (s i).1 (lieBasis N (s i).2)))) =
      chart F X 1 ∘ LX X s := phi_eq F X hDep s
  rw [e1, iteratedFDeriv_comp_clm_at (LX X s) (by
    rw [map_zero]; exact (hCk 1).of_le (by exact_mod_cast le_top))]
  simp [LX_single]

theorem tk_symm (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (d : ℕ) (s : Fin d → YMFlow.Lib.Taylor.Slot N) (σ : Equiv.Perm (Fin d)) :
    taylorKernelZ (fun A => F (expField A)) d (s ∘ σ) = taylorKernelZ (fun A => F (expField A)) d s := by
  rw [tk_eq F X hDep hCk, tk_eq F X hDep hCk]
  congr 1
  exact YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm d (chart F X 1) 0 ((hCk 1).of_le (by exact_mod_cast le_top)) σ
    (fun k => wX X (s k))

theorem tk_off (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (d : ℕ) (s : Fin d → YMFlow.Lib.Taylor.Slot N) (k : Fin d) (hk : (s k).1 ∉ X) :
    taylorKernelZ (fun A => F (expField A)) d s = 0 := by
  rw [tk_eq F X hDep hCk]
  have hw : wX X (s k) = 0 := by
    funext x
    have hne : x.1 ≠ (s k).1 := fun h => hk (h ▸ x.2)
    simp [wX, hne]
  rw [(iteratedFDeriv ℝ d (chart F X 1) 0).map_coord_zero k hw, mul_zero]

/-! ## `P_{0,j}` -/

/-- `P_{0,j}`: the Taylor kernel of degree `j` of `A ↦ F(exp A)`, zero in the other degrees. -/
def P0 (j : ℕ) : ZPoly N := fun d => if d = j then taylorKernelZ (fun A => F (expField A)) d else 0

theorem P0_degLE (j : ℕ) : (P0 F j).DegLE j := fun d hd => by
  simp [P0, show d ≠ j by omega]

theorem P0_symm (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (j : ℕ) : (P0 F j).IsSymm := fun d s σ => by
  unfold P0
  split_ifs
  · exact tk_symm F X hDep hCk d s σ
  · rfl

theorem P0_parity (j : ℕ) : YMFlow.M2.ZPolyParity (P0 F j) j := fun l hl => by
  have hlj : l ≠ j := by
    rintro rfl
    rw [Nat.odd_iff] at hl
    omega
  simp [P0, hlj]

theorem toForm_eq_zero_of {l : ℕ} (K : CKern (Link ℤ) N l) (es : Fin l → Link ℤ)
    (h : ∀ α : Fin l → LieIdx N, K (fun i => (es i, α i)) = 0) : CKern.toForm K es = 0 := by
  unfold CKern.toForm
  simp [h]

theorem P0_wnorm_ne_top (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (j : ℕ) (ν : ℝ) : ZPoly.wnorm ν (P0 F j) ≠ ⊤ := by
  classical
  unfold ZPoly.wnorm
  rw [tsum_eq_single j fun d hd => by
    simp [P0, hd, YMFlow.Lib.Taylor.toForm_zero, nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ)]]
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ => X) fun es hes => ?_]
  · exact ENNReal.sum_ne_top.2 fun es _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  · rw [Fintype.mem_piFinset, not_forall] at hes
    obtain ⟨k, hk⟩ := hes
    rw [toForm_eq_zero_of _ es fun α => by
      simp only [P0]
      exact tk_off F X hDep hCk j _ k hk]
    simp [nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin j => Lie N) ℝ)]

theorem P0_good (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (j : ℕ) : Good (P0 F j) j :=
  ⟨P0_degLE F j, P0_symm F X hDep hCk j, 1, one_pos, P0_wnorm_ne_top F X hDep hCk j 1⟩

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset Filter M2
open scoped ENNReal Topology

variable {N : ℕ} {ε : ℝ}

/-! ## The numbers `a_{m,h}` -/

theorem a_bound {K : Construction N ε} {n : ℕ} (Fd : YMFlow.M2.PertFlow K n) :
    ∃ A : ℝ, ∀ m h, h ∈ Icc 1 n → |Fd.a m h| ≤ A := by
  obtain ⟨c', -, hc', -, ⟨C, hC⟩, -⟩ := Fd.isLimit
  refine ⟨|C| + ∑ h ∈ Icc 1 n, |Fd.ainf h|, fun m h hh => ?_⟩
  have h1 := hC m h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2
  have h2 : C * Real.exp (-(c' * m)) ≤ |C| := by
    calc C * Real.exp (-(c' * m)) ≤ |C| * Real.exp (-(c' * m)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
      _ = |C| := mul_one _
  have h3 : |Fd.ainf h| ≤ ∑ h ∈ Icc 1 n, |Fd.ainf h| :=
    single_le_sum (f := fun h => |Fd.ainf h|) (fun _ _ => abs_nonneg _) hh
  calc |Fd.a m h| = |(Fd.a m h - Fd.ainf h) + Fd.ainf h| := by ring_nf
    _ ≤ |Fd.a m h - Fd.ainf h| + |Fd.ainf h| := abs_add_le _ _
    _ ≤ _ := add_le_add (h1.trans h2) h3

/-! ## Parities -/

theorem parity_congr {R : ZPoly N} {q q' : ℕ} (h : YMFlow.M2.ZPolyParity R q) (he : Even (q + q')) :
    YMFlow.M2.ZPolyParity R q' := by
  intro l hl
  refine h l ?_
  rw [Nat.odd_iff] at hl ⊢
  rw [Nat.even_iff] at he
  omega

theorem parity_zero (q : ℕ) : YMFlow.M2.ZPolyParity (0 : ZPoly N) q := fun _ _ => rfl

theorem parity_add {R R' : ZPoly N} {q : ℕ} (h : YMFlow.M2.ZPolyParity R q) (h' : YMFlow.M2.ZPolyParity R' q) :
    YMFlow.M2.ZPolyParity (R + R') q := fun l hl => by simp [h l hl, h' l hl]

theorem parity_sum {ι : Type} (s : Finset ι) {f : ι → ZPoly N} {q : ℕ}
    (h : ∀ x ∈ s, YMFlow.M2.ZPolyParity (f x) q) : YMFlow.M2.ZPolyParity (∑ x ∈ s, f x) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using parity_zero q
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact parity_add (h a (mem_insert_self a s)) (ih fun x hx => h x (mem_insert_of_mem hx))

/-! ## Goodness -/

theorem Good.common {P Q : ZPoly N} {D D' : ℕ} (hP : Good P D) (hQ : Good Q D') :
    ∃ ν : ℝ, 0 < ν ∧ ZPoly.wnorm ν P ≠ ⊤ ∧ ZPoly.wnorm ν Q ≠ ⊤ := by
  obtain ⟨-, -, ν, hν, hPn⟩ := hP
  obtain ⟨-, -, ν', hν', hQn⟩ := hQ
  exact ⟨min ν ν', lt_min hν hν', ne_top_of_le_ne_top hPn (wnorm_mono (min_le_left _ _) P),
    ne_top_of_le_ne_top hQn (wnorm_mono (min_le_right _ _) Q)⟩

theorem Good.dsc {R : ZPoly N} {D : ℕ} (hR : Good R D) (f : ℕ → ℝ) : Good (dsc f R) D := by
  obtain ⟨hD, hS, ν, hν, hn⟩ := hR
  refine ⟨dsc_degLE hD, dsc_symm hS, ν, hν, ne_top_of_le_ne_top ?_ (wnorm_dsc_le hD
    (B := ∑ d ∈ range (D + 1), |f d|) (fun d hd => single_le_sum (f := fun d => |f d|)
      (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))) ν)⟩
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn

theorem good_compWPoly (hT : TPF N) {G : ZPoly N} {D : ℕ} (hG : Good G D) (k : ℕ) :
    Good (compWPoly G k) (D + k) := by
  obtain ⟨hD, hS, ν, hν, hn⟩ := hG
  obtain ⟨C, -, hC⟩ := hT ν hν D k
  obtain ⟨-, h1, h2, h3, -⟩ := hC G hD hS hn
  exact ⟨h1, h2, ν / 2, half_pos hν, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) h3⟩

variable (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : YMFlow.M2.PertFlow K n)

theorem avg_zero (hL : YMFlow.M2.FormalZ.PartLin K) (m' j : ℕ) : avgLevel K H n Fd.W m' 0 j = 0 := by
  have hz : ZPoly.wnorm 1 (0 : ZPoly N) ≠ ⊤ := by rw [wnorm_zero]; exact ENNReal.zero_ne_top
  have h := hL n Fd H m' 0 0 0 j 1 one_pos (fun _ _ => rfl) (fun _ _ => rfl) hz hz
  rw [add_zero] at h
  simpa using h

theorem good_avg (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) {f : ZPoly N} {D : ℕ}
    (hf : Good f D) (m' j : ℕ) : Good (avgLevel K H n Fd.W m' f j) (D + j) := by
  obtain ⟨hD, -, ν, hν, hn⟩ := hf
  obtain ⟨ν', C, hν', hC⟩ := hB n Fd D j ν hν
  have hA' := hA Fd.c Fd.Cj n Fd.W H m' f D j
  exact ⟨hA'.1 hD, hA'.2.2.2, ν', hν',
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) (hC H m' f hD)⟩

theorem avg_add (hL : YMFlow.M2.FormalZ.PartLin K) {f g : ZPoly N} {D : ℕ} (hf : Good f D) (hg : Good g D)
    (m' j : ℕ) : avgLevel K H n Fd.W m' (f + g) j =
      avgLevel K H n Fd.W m' f j + avgLevel K H n Fd.W m' g j := by
  obtain ⟨ν, hν, h1, h2⟩ := hf.common hg
  exact hL n Fd H m' f g D j ν hν hf.1 hg.1 h1 h2

theorem avg_compW_add (hT : TPF N) (hL : YMFlow.M2.FormalZ.PartLin K) {G G' : ZPoly N} {D : ℕ} (hG : Good G D)
    (hG' : Good G' D) (m' k j : ℕ) : avgLevel K H n Fd.W m' (compWPoly (G + G') k) j =
      avgLevel K H n Fd.W m' (compWPoly G k) j + avgLevel K H n Fd.W m' (compWPoly G' k) j := by
  rw [compWPoly_add hT hG hG', avg_add K H Fd hL (good_compWPoly hT hG k) (good_compWPoly hT hG' k)]

theorem dsc_zero_fun (R : ZPoly N) : dsc (fun _ => 0) R = 0 := by
  funext d x; simp [dsc]

/-! ## The step -/

theorem stepCoeff_add (hT : TPF N) (hL : YMFlow.M2.FormalZ.PartLin K) {G G' : ZPoly N} {D : ℕ} (hG : Good G D)
    (hG' : Good G' D) (m i J : ℕ) :
    stepCoeff K H n Fd.W Fd.a m i J (G + G') =
      stepCoeff K H n Fd.W Fd.a m i J G + stepCoeff K H n Fd.W Fd.a m i J G' := by
  simp only [stepCoeff_eq, avg_compW_add K H Fd hT hL hG hG', dsc_add, sum_add_distrib]

theorem stepCoeff_zero' (hT : TPF N) (hL : YMFlow.M2.FormalZ.PartLin K) (m i J : ℕ) :
    stepCoeff K H n Fd.W Fd.a m i J 0 = 0 := by
  simp only [stepCoeff_eq, compWPoly_zero' hT, avg_zero K H Fd hL, dsc_zero, sum_const_zero]

theorem stepCoeff_good (hT : TPF N) (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) {G : ZPoly N}
    {D : ℕ} (hG : Good G D) (m i J : ℕ) : Good (stepCoeff K H n Fd.W Fd.a m i J G) (D + J) := by
  rw [stepCoeff_eq]
  refine Good.sum _ fun k _ => Good.sum _ fun j _ => ?_
  by_cases hkj : k + j ≤ J
  · exact ((good_avg K H Fd hB hA (good_compWPoly hT hG k) (m + i) j).dsc _).mono (by omega)
  · have e : (fun d => tau Fd.a m n i J (k + j) d) = fun _ => 0 :=
      funext fun d => tau_lt _ _ _ _ _ (by omega)
    rw [e, dsc_zero_fun]
    exact Good.zero _

theorem stepCoeff_parity (hT : TPF N) (hA : YMFlow.M2.FormalZ.PartAlg K) {G : ZPoly N} {D p : ℕ} (hG : Good G D)
    (hp : YMFlow.M2.ZPolyParity G p) (m i J : ℕ) : YMFlow.M2.ZPolyParity (stepCoeff K H n Fd.W Fd.a m i J G) (p + J) := by
  rw [stepCoeff_eq]
  refine parity_sum _ fun k _ => parity_sum _ fun j _ => ?_
  by_cases ho : Odd (J + (k + j))
  · have e : (fun d => tau Fd.a m n i J (k + j) d) = fun _ => 0 :=
      funext fun d => tau_odd _ _ _ _ _ ho
    rw [e, dsc_zero_fun]
    exact parity_zero _
  · obtain ⟨hD, hS, ν, hν, hn⟩ := hG
    obtain ⟨C, -, hC⟩ := hT ν hν D k
    have h1 := (hC G hD hS hn).2.2.2.2.1 p hp
    have h2 := (hA Fd.c Fd.Cj n Fd.W H (m + i) (compWPoly G k) (D + k) j).2.1 _ h1
    refine parity_congr (dsc_parity h2) ?_
    rw [Nat.not_odd_iff_even, Nat.even_iff] at ho
    rw [Nat.even_iff]
    omega

theorem tau_00 (a : ℕ → ℕ → ℝ) (m n i J : ℕ) (hJ : 1 ≤ J) : tau a m n i J 0 0 = 0 := by
  unfold tau sr
  simp only [pow_zero, mul_one]
  rw [YMFlow.Lib.Misc.tc_const, if_neg (by omega)]

theorem stepCoeff_const (hT : TPF N) (hA : YMFlow.M2.FormalZ.PartAlg K) (hL : YMFlow.M2.FormalZ.PartLin K) {G : ZPoly N}
    (hG : Good G 0) (m i J : ℕ) (hJ : 1 ≤ J) : stepCoeff K H n Fd.W Fd.a m i J G = 0 := by
  obtain ⟨hD, hS, ν, hν, hn⟩ := hG
  rw [stepCoeff_eq]
  refine sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
  obtain ⟨C, -, hC⟩ := hT ν hν 0 k
  have tk := hC G hD hS hn
  by_cases hk : 1 ≤ k
  · rw [tk.2.2.2.2.2.2.2 hD hk, avg_zero K H Fd hL, dsc_zero]
  · have hk0 : k = 0 := by omega
    subst hk0
    have hA' := hA Fd.c Fd.Cj n Fd.W H (m + i) (compWPoly G 0) 0 j
    by_cases hj : 1 ≤ j
    · rw [hA'.2.2.1 tk.2.1 hj, dsc_zero]
    · have hj0 : j = 0 := by omega
      subst hj0
      have hR := hA'.1 tk.2.1
      funext d x
      simp only [dsc, Pi.zero_apply]
      by_cases hd : d = 0
      · subst hd; rw [zero_add, tau_00 _ _ _ _ _ hJ, zero_mul]
      · rw [hR d (by omega)]; simp

/-! ## The bound (e.sbound) -/

theorem stepCoeff_bound (hT : TPF N) (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) {ν : ℝ}
    (hν : 0 < ν) (D : ℕ) :
    ∃ ν' C : ℝ, ∃ M : ℕ, 0 < ν' ∧ ν' ≤ ν ∧ 0 ≤ C ∧ ∀ m i J, J ≤ n → ∀ G : ZPoly N, G.DegLE D →
      G.IsSymm → ZPoly.wnorm ν G ≠ ⊤ → ZPoly.wnorm ν' (stepCoeff K H n Fd.W Fd.a m i J G) ≤
        ENNReal.ofReal (C * (1 + (i : ℝ)) ^ M) * ZPoly.wnorm ν G := by
  obtain ⟨Aa, hAa⟩ := a_bound Fd
  obtain ⟨Cτ, M, hCτ, hτ⟩ := tau_bound hAa n n (D + 2 * n)
  obtain ⟨ν₁, C₁, hν₁, hC₁, hU⟩ := exists_uniform (range (n + 1) ×ˢ range (n + 1))
    (fun kj ν' C => (∀ G : ZPoly N, G.DegLE D → G.IsSymm → ZPoly.wnorm ν G ≠ ⊤ →
        ZPoly.wnorm (ν / 2) (compWPoly G kj.1) ≤ ENNReal.ofReal C * ZPoly.wnorm ν G) ∧
      ∀ m' (f : ZPoly N), f.DegLE (D + kj.1) →
        ZPoly.wnorm ν' (avgLevel K H n Fd.W m' f kj.2) ≤ ENNReal.ofReal C * ZPoly.wnorm (ν / 2) f)
    (fun x ν₁ ν₂ C₁ C₂ _ hνle hCle hQ => ⟨fun G h1 h2 h3 => (hQ.1 G h1 h2 h3).trans (by gcongr),
      fun m' f hf => (wnorm_mono hνle _).trans ((hQ.2 m' f hf).trans (by gcongr))⟩)
    (fun kj _ => by
      obtain ⟨CT, hCT, hTk⟩ := hT ν hν D kj.1
      obtain ⟨ν', C', hν', hC'⟩ := hB n Fd (D + kj.1) kj.2 (ν / 2) (half_pos hν)
      refine ⟨ν', max CT (max C' 0), hν', le_max_of_le_left hCT, fun G h1 h2 h3 => ?_,
        fun m' f hf => (hC' H m' f hf).trans (by gcongr; exact le_max_of_le_right (le_max_left _ _))⟩
      exact (hTk G h1 h2 h3).2.2.2.1.trans (by gcongr; exact le_max_left _ _))
  set a : ℝ := Cτ * C₁ * C₁
  refine ⟨min ν₁ ν, ∑ k ∈ range (n + 1), ∑ _j ∈ range (n + 1 - k), a, M, lt_min hν₁ hν, min_le_right _ _,
    by positivity, ?_⟩
  intro m i J hJ G hD hS hn
  have hterm : ∀ k ∈ range (n + 1), ∀ j ∈ range (n + 1 - k),
      ZPoly.wnorm (min ν₁ ν) (dsc (fun d => tau Fd.a m n i J (k + j) d)
        (avgLevel K H n Fd.W (m + i) (compWPoly G k) j)) ≤
        ENNReal.ofReal (a * (1 + (i : ℝ)) ^ M) * ZPoly.wnorm ν G := by
    intro k hk j hj
    rw [mem_range] at hk hj
    obtain ⟨CT, -, hTk⟩ := hT ν hν D k
    have hcD := (hTk G hD hS hn).2.1
    have hU' := hU (k, j) (mem_product.2 ⟨mem_range.2 hk, mem_range.2 (by omega)⟩)
    have hR := (hA Fd.c Fd.Cj n Fd.W H (m + i) (compWPoly G k) (D + k) j).1 hcD
    refine (wnorm_dsc_le hR (B := Cτ * (1 + (i : ℝ)) ^ M) (fun d hd => hτ J hJ (k + j) (by omega) d
      (by omega) m i) _).trans ?_
    calc ENNReal.ofReal (Cτ * (1 + (i : ℝ)) ^ M) *
          ZPoly.wnorm (min ν₁ ν) (avgLevel K H n Fd.W (m + i) (compWPoly G k) j)
        ≤ ENNReal.ofReal (Cτ * (1 + (i : ℝ)) ^ M) * (ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₁ * ZPoly.wnorm ν G)) := by
          gcongr
          exact (wnorm_mono (min_le_left _ _) _).trans ((hU'.2 (m + i) _ hcD).trans
            (by gcongr; exact hU'.1 G hD hS hn))
      _ = ENNReal.ofReal (a * (1 + (i : ℝ)) ^ M) * ZPoly.wnorm ν G := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  rw [stepCoeff_eq]
  refine (wnorm_sum_le _ _ _).trans ((sum_le_sum fun k _ => wnorm_sum_le _ _ _).trans
    ((sum_le_sum fun k hk => sum_le_sum fun j hj => hterm k hk j hj).trans (le_of_eq ?_)))
  have ha : 0 ≤ a := by positivity
  rw [sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (sum_nonneg fun _ _ => ha)
    (by positivity)), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), sum_mul]

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

theorem vanish_smul {l : ℕ} {F : Form N l} (hF : F.VanishesOnGrad) (c : ℝ) : (c • F).VanishesOnGrad := by
  intro A i φ
  have h := hF A i φ
  unfold Form.evalFin at h ⊢
  simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, ← mul_sum, h, mul_zero]

theorem vanish_deg0 {G : ZPoly N} (hG : G.DegLE 0) (l : ℕ) : (CKern.toForm (G l)).VanishesOnGrad := by
  rcases l with _ | l
  · intro A i; exact i.elim0
  · rw [hG (l + 1) (by omega), YMFlow.Lib.Taylor.toForm_zero]
    intro A i φ
    simp [Form.evalFin]

theorem le_of_forall_delta {x : ℝ≥0∞} {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ ENNReal.ofReal (a + b * δ)) : x ≤ ENNReal.ofReal a := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη' : (0 : ℝ) < η := hη
  have hd : 0 < (η : ℝ) / (b + 1) := div_pos hη' (by linarith)
  refine (h _ hd).trans ((ENNReal.ofReal_add_le).trans (add_le_add le_rfl ?_))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

theorem wnorm_toZ_le {d : ℕ} (Q : Poly N d) (ν : ℝ) {C c : ℝ} (h1 : |Q.const| ≤ C) (h2 : Q.wnormNC ν ≤ ENNReal.ofReal c)
    (hc : 0 ≤ c) : ZPoly.wnorm ν Q.toZ ≤ ENNReal.ofReal (C + c) := by
  refine wnorm_le_split (by rwa [constTerm_toZ]) hc ?_
  rwa [wnorm_nonConst_toZ]

variable (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : YMFlow.M2.PertFlow K n)

/-- `T_{m'+k-1}⋯T_{m'}G`. -/
def chainT (m' : ℕ) : ℕ → ZPoly N → ZPoly N
  | 0, G => G
  | k + 1, G => Tm K H n Fd.W (m' + k) (chainT m' k G)

theorem chainT_zero_steps (m' : ℕ) (G : ZPoly N) : chainT K H Fd m' 0 G = G := rfl

theorem chainT_succ (m' k : ℕ) (G : ZPoly N) :
    chainT K H Fd m' (k + 1) G = Tm K H n Fd.W (m' + k) (chainT K H Fd m' k G) := rfl

theorem Tm_good (hT : TPF N) (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) {G : ZPoly N} {D : ℕ}
    (hG : Good G D) (m' : ℕ) : Good (Tm K H n Fd.W m' G) D :=
  good_avg K H Fd hB hA (good_compWPoly hT hG 0) m' 0

theorem Tm_add (hT : TPF N) (hL : YMFlow.M2.FormalZ.PartLin K) {G G' : ZPoly N} {D : ℕ} (hG : Good G D)
    (hG' : Good G' D) (m' : ℕ) :
    Tm K H n Fd.W m' (G + G') = Tm K H n Fd.W m' G + Tm K H n Fd.W m' G' :=
  avg_compW_add K H Fd hT hL hG hG' m' 0 0

theorem Tm_zero (hT : TPF N) (hL : YMFlow.M2.FormalZ.PartLin K) (m' : ℕ) : Tm K H n Fd.W m' (0 : ZPoly N) = 0 := by
  unfold Tm; rw [compWPoly_zero' hT, avg_zero K H Fd hL]

theorem chainT_good (hT : TPF N) (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) {G : ZPoly N}
    {D : ℕ} (hG : Good G D) (m' k : ℕ) : Good (chainT K H Fd m' k G) D := by
  induction k with
  | zero => exact hG
  | succ k ih => exact Tm_good K H Fd hT hB hA ih _

/-! ## Constants -/

theorem Tm_const (hT : TPF N) (hA : YMFlow.M2.FormalZ.PartAlg K) (hW : YMFlow.M2.FormalZ.PartWick K) {G : ZPoly N}
    (hG : Good G 0) (m' : ℕ) : Tm K H n Fd.W m' G = G := by
  obtain ⟨hD, hS, ν, hν, hn⟩ := hG
  obtain ⟨C, -, hC⟩ := hT ν hν 0 0
  have tk := hC G hD hS hn
  unfold Tm
  rw [tk.2.2.2.2.2.2.1 (vanish_deg0 hD)]
  have hR := hA Fd.c Fd.Cj n Fd.W H m' G 0 0
  have hPz : (YMFlow.Lib.Taylor.toPoly G hD hS).toZ = G := toZ_toPoly G hD hS
  have hPn : (YMFlow.Lib.Taylor.toPoly G hD hS).wnorm ν ≠ ⊤ := ne_top_of_le_ne_top hn (YMFlow.Lib.Taylor.wnorm_toPoly G hD hS ν)
  have key : ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite →
      (avgLevel K H n Fd.W m' (YMFlow.Lib.Taylor.toPoly G hD hS).toZ 0).eval A = (YMFlow.Lib.Taylor.toPoly G hD hS).toZ.eval A := by
    intro A hA
    rw [(hW Fd.c Fd.Cj n Fd.W H m' 0 _ ν hν hPn A (growsPoly_of_fin hA)).2, Jexp_deg0,
      eval_toZ _ hν.le hPn hA, YMFlow.Lib.Poly.eval_deg0]
  rw [hPz] at key
  exact eq_of_eval_fin (hR.1 hD) hR.2.2.2 hD hS key

end YMFlow.Lib.Poly
end
end
