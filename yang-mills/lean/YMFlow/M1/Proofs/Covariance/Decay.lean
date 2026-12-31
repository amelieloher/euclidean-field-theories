module

public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import YMFlow.Lib.Critical.Critical11
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: sums of the decaying kernels `J_m`, `Γ_m`

`S a = Σ_e e^{-a|e|}`; row and column sums of `J_m`, `Γ_m` (Statement 4.14) are at most `R = C S(c)`,
uniformly in `m`; row and column sums of `J_{m,i}` are at most `R^i`.
-/

@[expose] public section

namespace YMFlow.M1.Covariance

open YMFlow

/-- The sum of `e^{-a|e - y|}` over the links is `S a`, for every centre `y`. -/
theorem hasSum_exp_shift {a : ℝ} (ha : 0 < a) (y : Pt ℤ) :
    HasSum (fun e : Link ℤ => Real.exp (-(a * (pdist e.1 y : ℝ)))) (Lib.Misc.S a) := by
  let σ : Link ℤ ≃ Link ℤ := Equiv.prodCongr (Equiv.subRight y) (Equiv.refl _)
  have h := (Lib.Series.summable_exp_link ha).hasSum
  have h2 := σ.hasSum_iff.2 h
  refine h2.congr_fun fun e => ?_
  have := Lib.Taylor.pdist_add_right (e.1 - y) 0 y
  rw [sub_add_cancel, zero_add] at this
  simp only [Function.comp_apply, σ, Equiv.prodCongr_apply, Prod.map, Equiv.subRight_apply,
    Equiv.coe_refl, id_eq]
  rw [this]

theorem tsum_exp_shift {a : ℝ} (ha : 0 < a) (y : Pt ℤ) :
    ∑' e : Link ℤ, Real.exp (-(a * (pdist e.1 y : ℝ))) = Lib.Misc.S a := (hasSum_exp_shift ha y).tsum_eq

/-! ## Row and column sums of kernels -/

theorem RowB.mono {A : Kern} {R R' : ℝ} (h : Lib.Torus.RowB A R) (hR : R ≤ R') : Lib.Torus.RowB A R' :=
  fun e => ⟨(h e).1, (h e).2.trans hR⟩

theorem ColB.mono {A : Kern} {R R' : ℝ} (h : Lib.Torus.ColB A R) (hR : R ≤ R') : Lib.Torus.ColB A R' :=
  RowB.mono h hR

/-! ## The kernels of Statement 4.14 -/

theorem RowB.of_le {A : Kern} {C S0 : ℝ} {e : Link ℤ} (g : Link ℤ → ℝ) (hg : Summable g) (hC : 0 ≤ C)
    (hb : ∀ f, |A e f| ≤ C * g f) (hs : ∑' f, g f ≤ S0) :
    Summable (fun f => |A e f|) ∧ ∑' f, |A e f| ≤ C * S0 := by
  have h1 : Summable fun f => |A e f| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb (hg.mul_left C)
  refine ⟨h1, ?_⟩
  calc ∑' f, |A e f| ≤ ∑' f, C * g f := h1.tsum_le_tsum hb (hg.mul_left C)
    _ = C * ∑' f, g f := tsum_mul_left
    _ ≤ C * S0 := mul_le_mul_of_nonneg_left hs hC

theorem coarse_injective {b : ℕ} (hb : b ≠ 0) :
    Function.Injective (fun f : Link ℤ => ((coarseZ b f.1, f.2) : Link ℤ)) := by
  intro f f' h
  have h1 : coarseZ b f.1 = coarseZ b f'.1 := (Prod.mk.inj h).1
  have h2 : f.2 = f'.2 := (Prod.mk.inj h).2
  refine Prod.ext ?_ h2
  funext i
  have := congrFun h1 i
  simp only [coarseZ] at this
  exact mul_left_cancel₀ (by exact_mod_cast hb) this

theorem pdist_nat_cast_comm (x y : Pt ℤ) : (pdist x y : ℝ) = (pdist y x : ℝ) := by
  rw [Lib.LatticeSym.pdist_comm']

/-- The bounds (e.uniform) give row and column sums of `J_m`, `Γ_m` at most `R`, for every `m`. -/
theorem uniform_rowcol {N : ℕ} {ε : ℝ} {K : Construction N ε} (h : Uniform.Stmt N ε K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ m, Lib.Torus.RowB (Jseq K.params m) R ∧ Lib.Torus.ColB (Jseq K.params m) R ∧
      Lib.Torus.RowB (Gseq K.params m) R ∧ Lib.Torus.ColB (Gseq K.params m) R := by
  obtain ⟨c, C, hc, hC, hall⟩ := h
  have hb : K.params.b ≠ 0 := by
    have := K.three_le_b
    show K.b ≠ 0
    omega
  refine ⟨max 1 (C * Lib.Misc.S c), le_max_left _ _, fun m => ?_⟩
  obtain ⟨hG, hJ, -⟩ := hall m
  have hle : C * Lib.Misc.S c ≤ max 1 (C * Lib.Misc.S c) := le_max_right _ _
  have hSc : ∀ y : Pt ℤ, Summable fun e : Link ℤ => Real.exp (-(c * (pdist e.1 y : ℝ))) :=
    fun y => Lib.Critical.summable_exp_link hc y
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- rows of `J`
    intro e
    have hs0 : Summable fun e' : Link ℤ => Real.exp (-(c * (pdist e.1 e'.1 : ℝ))) :=
      (hSc e.1).congr fun e' => by rw [Lib.LatticeSym.pdist_comm']
    have hs : Summable fun f : Link ℤ => Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) :=
      hs0.comp_injective (i := fun f : Link ℤ => ((coarseZ K.params.b f.1, f.2) : Link ℤ))
        (coarse_injective hb)
    have hs2 : ∑' f : Link ℤ, Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) ≤ Lib.Misc.S c := by
      have := tsum_comp_le_tsum_of_inj hs0 (fun _ => (Real.exp_pos _).le)
        (coarse_injective hb)
      have h3 : ∑' e' : Link ℤ, Real.exp (-(c * (pdist e.1 e'.1 : ℝ))) = Lib.Misc.S c := by
        rw [← tsum_exp_shift hc e.1]
        exact tsum_congr fun e' => by rw [Lib.LatticeSym.pdist_comm']
      rw [h3] at this
      exact this
    obtain ⟨h1, h2⟩ := RowB.of_le (A := Jseq K.params m) (e := e) _ hs hC.le (fun f => hJ e f) hs2
    exact ⟨h1, h2.trans hle⟩
  · -- columns of `J`
    intro e
    have hs : ∑' f : Link ℤ, Real.exp (-(c * (pdist f.1 (coarseZ K.params.b e.1) : ℝ))) = Lib.Misc.S c :=
      tsum_exp_shift hc _
    obtain ⟨h1, h2⟩ := RowB.of_le (A := (Jseq K.params m).transpose) (e := e) _
      (Lib.Critical.summable_exp_link hc (coarseZ K.params.b e.1)) hC.le (fun f => hJ f e) hs.le
    exact ⟨h1, h2.trans hle⟩
  · -- rows of `Γ`
    intro e
    have hs : ∑' f : Link ℤ, Real.exp (-(c * (pdist f.1 e.1 : ℝ))) = Lib.Misc.S c := tsum_exp_shift hc _
    obtain ⟨h1, h2⟩ := RowB.of_le (A := Gseq K.params m) (e := e) _
      (Lib.Critical.summable_exp_link hc e.1) hC.le (fun f => by
        have := hG e f
        simp only [ldist] at this
        rwa [pdist_nat_cast_comm] at this) hs.le
    exact ⟨h1, h2.trans hle⟩
  · -- columns of `Γ`
    intro e
    have hs : ∑' f : Link ℤ, Real.exp (-(c * (pdist f.1 e.1 : ℝ))) = Lib.Misc.S c := tsum_exp_shift hc _
    obtain ⟨h1, h2⟩ := RowB.of_le (A := (Gseq K.params m).transpose) (e := e) _
      (Lib.Critical.summable_exp_link hc e.1) hC.le (fun f => by
        have := hG f e
        simpa [ldist, Kern.transpose] using this) hs.le
    exact ⟨h1, h2.trans hle⟩

/-! ## Iterated kernels `J_{m,i}` -/

theorem jmulti_bounds {p : BlockParams} {R : ℝ} {m : ℕ}
    (hJ : ∀ m, Lib.Torus.RowB (Jseq p m) R ∧ Lib.Torus.ColB (Jseq p m) R) (i : ℕ) :
    Lib.Torus.RowB (Jmulti p m i) (R ^ i) ∧ Lib.Torus.ColB (Jmulti p m i) (R ^ i) := by
  induction i with
  | zero => exact ⟨by simpa [Jmulti] using Lib.Misc.rowB_idK, by simpa [Jmulti] using Lib.Misc.colB_idK⟩
  | succ i ih =>
    refine ⟨?_, ?_⟩
    · have := ih.1.comp (hJ (m + i)).1
      simpa [Jmulti, pow_succ] using this
    · have := ih.2.comp (hJ (m + i)).2
      simpa [Jmulti, pow_succ, mul_comm] using this

/-! ## The transposed action of a composition -/

theorem summable_triple {A B : Kern} {RA RB : ℝ} (hA : Lib.Torus.ColB A RA) (hB : Lib.Torus.ColB B RB) {h : Field ℤ ℝ}
    {H : ℝ} (hh : ∀ e, |h e| ≤ H) (f : Link ℤ) :
    Summable (fun p : Link ℤ × Link ℤ => A p.1 p.2 * B p.2 f * h p.1) := by
  have hH : 0 ≤ H := le_trans (abs_nonneg _) (hh (0, 0))
  have hnn : ∀ p : Link ℤ × Link ℤ, 0 ≤ |A p.2 p.1| * |B p.1 f| :=
    fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h0 : 0 ≤ fun p : Link ℤ × Link ℤ => |A p.2 p.1| * |B p.1 f| := hnn
  have h1 := summable_prod_of_nonneg h0
  have h2 : Summable fun g : Link ℤ => ∑' e : Link ℤ, |A e g| * |B g f| := by
    refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun e => mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) (fun g => ?_) ((hB f).1.mul_left RA)
    rw [tsum_mul_right]
    calc (∑' e : Link ℤ, |A e g|) * |B g f| ≤ RA * |B g f| :=
          mul_le_mul_of_nonneg_right (hA g).2 (abs_nonneg _)
      _ = RA * |B.transpose f g| := rfl
  have h3 : ∀ g : Link ℤ, Summable fun e : Link ℤ => |A e g| * |B g f| :=
    fun g => (hA g).1.mul_right (|B g f|)
  have hT : Summable fun p : Link ℤ × Link ℤ => |A p.2 p.1| * |B p.1 f| := h1.2 ⟨h3, h2⟩
  have hT' : Summable fun p : Link ℤ × Link ℤ => |A p.1 p.2| * |B p.2 f| :=
    (Equiv.prodComm (Link ℤ) (Link ℤ)).summable_iff.2 hT
  refine Summable.of_norm_bounded (hT'.mul_left H) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_left (hh p.1) (mul_nonneg (abs_nonneg (A p.1 p.2)) (abs_nonneg (B p.2 f)))
  nlinarith [this]

theorem act_comp_transpose {A B : Kern} {RA RB : ℝ} (hA : Lib.Torus.ColB A RA) (hB : Lib.Torus.ColB B RB)
    {h : Field ℤ ℝ} {H : ℝ} (hh : ∀ e, |h e| ≤ H) (f : Link ℤ) :
    (A.comp B).transpose.act h f = B.transpose.act (A.transpose.act h) f := by
  have hu := summable_triple hA hB hh f
  have hu1 : ∀ e : Link ℤ, Summable fun g : Link ℤ => A e g * B g f * h e :=
    fun e => hu.prod_factor e
  have hu2 : ∀ g : Link ℤ, Summable fun e : Link ℤ => A e g * B g f * h e := by
    intro g
    exact ((Equiv.prodComm (Link ℤ) (Link ℤ)).summable_iff.2 hu).prod_factor g
  have key := Summable.tsum_comm' (f := fun e g : Link ℤ => A e g * B g f * h e) hu hu1 hu2
  rw [Lib.SUChart.act_def, Lib.SUChart.act_def]
  simp only [Lib.SUChart.act_def, Kern.transpose, Kern.comp]
  calc ∑' e : Link ℤ, (∑' g, A e g * B g f) * h e
      = ∑' e : Link ℤ, ∑' g, A e g * B g f * h e := tsum_congr fun e => tsum_mul_right.symm
    _ = ∑' g : Link ℤ, ∑' e, A e g * B g f * h e := key.symm
    _ = ∑' g : Link ℤ, B g f * ∑' e, A e g * h e := by
        refine tsum_congr fun g => ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun e => by ring

theorem testField_bdd {f : Field ℤ ℝ} (hf : IsTestField f) : ∃ H : ℝ, ∀ e, |f e| ≤ H := by
  obtain ⟨⟨c, C, hc, hC, hb⟩, -⟩ := hf
  refine ⟨C, fun e => (hb e).trans ?_⟩
  have : Real.exp (-c * (ldist e (0, e.2) : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ (ldist e (0, e.2) : ℝ) := Nat.cast_nonneg _
    nlinarith
  nlinarith [Real.exp_pos (-c * (ldist e (0, e.2) : ℝ))]

theorem jmulti_succ_act {p : BlockParams} {R : ℝ} (m i : ℕ)
    (hJ : ∀ m, Lib.Torus.RowB (Jseq p m) R ∧ Lib.Torus.ColB (Jseq p m) R) {h : Field ℤ ℝ} {H : ℝ}
    (hh : ∀ e, |h e| ≤ H) :
    (Jmulti p m (i + 1)).transpose.act h =
      (Jseq p (m + i)).transpose.act ((Jmulti p m i).transpose.act h) := by
  funext f
  exact act_comp_transpose (jmulti_bounds (m := m) hJ i).2 (hJ (m + i)).2 hh f

theorem jmulti_zero_act (p : BlockParams) (m : ℕ) (h : Field ℤ ℝ) :
    (Jmulti p m 0).transpose.act h = h := by
  simp only [Jmulti, Lib.Misc.Kern.idK_transpose]
  exact Lib.Misc.idK_act h

theorem jmulti_testField {p : BlockParams} {R : ℝ} (m : ℕ)
    (hJ : ∀ m, Lib.Torus.RowB (Jseq p m) R ∧ Lib.Torus.ColB (Jseq p m) R)
    (hT : ∀ m g, IsTestField g → IsTestField ((Jseq p m).transpose.act g)) (i : ℕ)
    {f : Field ℤ ℝ} (hf : IsTestField f) : IsTestField ((Jmulti p m i).transpose.act f) := by
  induction i with
  | zero => rw [jmulti_zero_act]; exact hf
  | succ i ih =>
    obtain ⟨H, hH⟩ := testField_bdd hf
    rw [jmulti_succ_act m i hJ hH]
    exact hT _ _ ih

end YMFlow.M1.Covariance
