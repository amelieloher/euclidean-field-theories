module

public import YMFlow.M1.Proofs.Fluctuation.Gamma
public import YMFlow.M1.Proofs.Fluctuation.Kalg
public import YMFlow.M1.Proofs.Fluctuation.Decay
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart03

/-!
# The data of one Gaussian step and its operators on `ℓ²` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem l2sq_eq (A : Field ℤ ℝ) (hA : Memℓ2 A) : l2sq A = ‖Lib.Misc.ofF A hA‖ ^ 2 := by
  rw [Lib.Misc.L2.norm_sq]; rfl

/-- The adjoint of a Schur operator is the operator of the transposed kernel. -/
theorem kop_adj {ι : Type} (X : ι → ι → ℝ) {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') (hX : Lib.Misc.RowB X S)
    (hX' : Lib.Misc.RowB (Lib.Misc.ktr X) S') (x y : Lib.Misc.L2 ι) :
    inner ℝ (Lib.Misc.kop X hS hS' hX hX' x) y = inner ℝ x (Lib.Misc.kop (Lib.Misc.ktr X) hS' hS hX' hX y) := by
  rw [real_inner_comm, Lib.Misc.inner_kop, Lib.Misc.inner_kop]
  obtain ⟨-, -, h⟩ := Lib.Misc.pair_swap hX hX' (Lib.Misc.L2.summable_sq x) (Lib.Misc.L2.summable_sq y)
  rw [h]
  exact tsum_congr fun j => mul_comm _ _

/-- The data of the step for one kernel `K`: `Γ = M⁻¹` on the free links and the bounds. -/
structure Setup (p : BlockParams) (K : Kern) where
  c : ℝ
  a : ℝ
  SK : ℝ
  Γ : Kern
  hc : 0 < c
  ha : 0 < a
  hb : 1 ≤ p.b
  hSK : 0 ≤ SK
  Krow : Lib.Misc.RowB K SK
  Kcol : Lib.Misc.RowB (Lib.Misc.ktr K) SK
  Ksymm : K.IsSymm
  Γtree : ∀ e e', inTree p.b e ∨ inTree p.b e' → Γ e e' = 0
  Γsymm : ∀ e e', Γ e e' = Γ e' e
  Γdecay : ∀ e e', |Γ e e'| ≤ 2 * c⁻¹ * Real.exp (-(a * ldist e e'))
  MΓ : ∀ e e'', ¬ inTree p.b e → ¬ inTree p.b e'' →
    ∑' e', Mker p K e e' * Γ e' e'' = if e = e'' then 1 else 0
  coer : ∀ x : Field ℤ ℝ, Memℓ2 x → (∀ e, inTree p.b e → x e = 0) →
    c * ∑' e, x e ^ 2 ≤ ∑' e, x e * Lib.Misc.kact (Mker p K) x e

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

/-- The Schur constant of `Γ`. -/
def SΓ : ℝ := 2 * D.c⁻¹ * (4 * Lib.SUChart.expSum D.a)

theorem Γdecay' (e e' : Link ℤ) : |D.Γ e e'| ≤ 2 * D.c⁻¹ * Real.exp (-D.a * ldist e e') := by
  rw [neg_mul]; exact D.Γdecay e e'

theorem Γrow : Lib.Misc.RowB D.Γ D.SΓ := rowB_of_decay D.ha D.Γdecay'

theorem Γcol : Lib.Misc.RowB (Lib.Misc.ktr D.Γ) D.SΓ := colB_of_decay D.ha D.Γdecay'

theorem SΓ_nonneg : 0 ≤ D.SΓ := by
  unfold SΓ; have := D.hc; have := Lib.SUChart.expSum_nonneg D.a; positivity

/-- The Schur constant of `M`. -/
def SM : ℝ := D.SK + SttB p

theorem SM_nonneg : 0 ≤ D.SM := add_nonneg D.hSK (SttB_nonneg p)

theorem Mrow : Lib.Misc.RowB (Mker p K) D.SM := by rw [Mker_eq]; exact (YMFlow.M1.Fluctuation.RowB.add D.Krow) (ttk_row p D.hb)

theorem Mcol : Lib.Misc.RowB (Lib.Misc.ktr (Mker p K)) D.SM := by rw [Mker_eq]; exact (YMFlow.M1.Fluctuation.RowB.add D.Kcol) (ttk_col p D.hb)

theorem ST_nonneg (p : BlockParams) : 0 ≤ (readCard p : ℝ) * Lib.Resolvent.Ct p :=
  mul_nonneg (Nat.cast_nonneg _) (Lib.Resolvent.Ct_nonneg p)

theorem SC_nonneg (p : BlockParams) : 0 ≤ (colCard p : ℝ) * Lib.Resolvent.Ct p :=
  mul_nonneg (Nat.cast_nonneg _) (Lib.Resolvent.Ct_nonneg p)

/-- The operators. -/
def Mop : Lib.Misc.LL →L[ℝ] Lib.Misc.LL := Lib.Misc.kop (Mker p K) D.SM_nonneg D.SM_nonneg D.Mrow D.Mcol
def Γop : Lib.Misc.LL →L[ℝ] Lib.Misc.LL := Lib.Misc.kop D.Γ D.SΓ_nonneg D.SΓ_nonneg D.Γrow D.Γcol
def Kop : Lib.Misc.LL →L[ℝ] Lib.Misc.LL := Lib.Misc.kop K D.hSK D.hSK D.Krow D.Kcol
def Top : Lib.Misc.LL →L[ℝ] Lib.Misc.LL := Lib.Misc.kop p.TbKern (ST_nonneg p) (SC_nonneg p) (TbKern_row p) (TbKern_col p D.hb)
def Tad : Lib.Misc.LL →L[ℝ] Lib.Misc.LL := Lib.Misc.kop (Lib.Misc.ktr p.TbKern) (SC_nonneg p) (ST_nonneg p) (TbKern_col p D.hb) (TbKern_row p)

theorem Mop_apply (x : Lib.Misc.LL) (e : Link ℤ) : D.Mop x e = Lib.Misc.kact (Mker p K) x e := rfl
theorem Γop_apply (x : Lib.Misc.LL) (e : Link ℤ) : D.Γop x e = Lib.Misc.kact D.Γ x e := rfl
theorem Kop_apply (x : Lib.Misc.LL) (e : Link ℤ) : D.Kop x e = Lib.Misc.kact K x e := rfl
theorem Top_apply (x : Lib.Misc.LL) (e : Link ℤ) : D.Top x e = Lib.Misc.kact p.TbKern x e := rfl
theorem Tad_apply (x : Lib.Misc.LL) (e : Link ℤ) : D.Tad x e = Lib.Misc.kact (Lib.Misc.ktr p.TbKern) x e := rfl

theorem Top_adj (x y : Lib.Misc.LL) : inner ℝ (D.Top x) y = inner ℝ x (D.Tad y) :=
  kop_adj p.TbKern _ _ _ _ x y

theorem Mop_symm (x y : Lib.Misc.LL) : inner ℝ (D.Mop x) y = inner ℝ x (D.Mop y) :=
  Lib.Misc.kop_symm _ _ _ _ _ (M_symm p D.Ksymm) x y

theorem Γop_symm (x y : Lib.Misc.LL) : inner ℝ (D.Γop x) y = inner ℝ x (D.Γop y) :=
  Lib.Misc.kop_symm _ _ _ _ _ D.Γsymm x y

/-- `MΓ = 1` on the rows of the free links. -/
theorem MΓ_row (e : Link ℤ) (he : ¬ inTree p.b e) :
    kmul (Mker p K) D.Γ e = fun e'' => if e = e'' then 1 else 0 := by
  funext e''
  by_cases he'' : inTree p.b e''
  · have h1 : kmul (Mker p K) D.Γ e e'' = 0 := by
      unfold kmul
      exact (tsum_congr fun e' => by rw [D.Γtree e' e'' (Or.inr he''), mul_zero]).trans tsum_zero
    rw [h1, if_neg]
    rintro rfl; exact he he''
  · exact D.MΓ e e'' he he''

/-- `Γg` vanishes on the tree. -/
theorem Γop_tree (g : Lib.Misc.LL) (e : Link ℤ) (he : inTree p.b e) : D.Γop g e = 0 := by
  rw [Γop_apply, Lib.Misc.kact]
  exact (tsum_congr fun e' => by rw [D.Γtree e e' (Or.inl he), zero_mul]).trans tsum_zero

/-- `MΓg = g` on the free links. -/
theorem MΓ_apply (g : Lib.Misc.LL) (e : Link ℤ) (he : ¬ inTree p.b e) : D.Mop (D.Γop g) e = g e := by
  rw [Mop_apply]
  have h1 : Lib.Misc.kact (Mker p K) (⇑(D.Γop g)) e = Lib.Misc.kact (kmul (Mker p K) D.Γ) g e :=
    kact_comp D.Mrow D.Γrow (norm_nonneg g) (Lib.Misc.L2.abs_le g) e
  rw [h1]
  have h2 : Lib.Misc.kact (kmul (Mker p K) D.Γ) g e =
      Lib.Misc.kact (fun i j : Link ℤ => if i = j then (1 : ℝ) else 0) g e := by
    unfold Lib.Misc.kact; rw [D.MΓ_row e he]
  rw [h2, kact_delta]

/-- Free vectors. -/
def IsFree (p : BlockParams) (x : Lib.Misc.LL) : Prop := ∀ e, inTree p.b e → x e = 0

theorem Γop_free (g : Lib.Misc.LL) : IsFree p (D.Γop g) := D.Γop_tree g

theorem inner_MΓ (x g : Lib.Misc.LL) (hx : IsFree p x) : inner ℝ x (D.Mop (D.Γop g)) = inner ℝ x g := by
  rw [Lib.Misc.L2.inner_eq, Lib.Misc.L2.inner_eq]
  refine tsum_congr fun e => ?_
  by_cases he : inTree p.b e
  · rw [hx e he, zero_mul, zero_mul]
  · rw [D.MΓ_apply g e he]

theorem coerLL (x : Lib.Misc.LL) (hx : IsFree p x) : D.c * ‖x‖ ^ 2 ≤ inner ℝ x (D.Mop x) := by
  rw [Lib.Misc.L2.norm_sq, Mop, Lib.Misc.inner_kop]
  exact D.coer x (Lib.Misc.memℓ2_coe x) hx

theorem inner_Mop_nonneg (x : Lib.Misc.LL) (hx : IsFree p x) : 0 ≤ inner ℝ x (D.Mop x) :=
  (mul_nonneg D.hc.le (sq_nonneg _)).trans (D.coerLL x hx)

/-- `M = K + T̄*T̄` as operators. -/
theorem Mop_eq (x : Lib.Misc.LL) : D.Mop x = D.Kop x + D.Tad (D.Top x) := by
  ext e
  rw [lp.coeFn_add, Pi.add_apply, Mop_apply, Kop_apply, Tad_apply, Mker_eq]
  rw [kact_add_kernel D.Krow (ttk_row p D.hb) (norm_nonneg x) (Lib.Misc.L2.abs_le x)]
  congr 1
  show Lib.Misc.kact (ttk p) x e = Lib.Misc.kact (Lib.Misc.ktr p.TbKern) (Lib.Misc.kact p.TbKern x) e
  rw [kact_comp (TbKern_col p D.hb) (TbKern_row p) (norm_nonneg x) (Lib.Misc.L2.abs_le x)]
  rfl

theorem inner_Mop (x : Lib.Misc.LL) : inner ℝ x (D.Mop x) = inner ℝ x (D.Kop x) + ‖D.Top x‖ ^ 2 := by
  rw [Mop_eq, inner_add_right, ← Top_adj, real_inner_self_eq_norm_sq]

theorem Tb_eq (A : Field ℤ ℝ) (hA : Memℓ2 A) : p.Tb A = ⇑(D.Top (Lib.Misc.ofF A hA)) := by
  funext f
  rw [Lib.Resolvent.Tb_eq_tsum]; rfl

theorem pair_eq (A : Field ℤ ℝ) (hA : Memℓ2 A) :
    K.pair A A = inner ℝ (Lib.Misc.ofF A hA) (D.Kop (Lib.Misc.ofF A hA)) := by
  rw [Kern.pair, Lib.Misc.Setup.act_eq K D.hSK D.hSK D.Krow D.Kcol A hA, Lib.Misc.l2inner_eq A _ hA (Lib.Misc.memℓ2_coe _)]
  rfl

end Setup

end YMFlow.M1.Fluctuation
