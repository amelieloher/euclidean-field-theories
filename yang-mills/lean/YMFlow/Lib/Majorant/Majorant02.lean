module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Majorant.Majorant02

Library subject `Majorant`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Maj`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Majorant

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_abs_of_majorant {α P : Type*} (f : α → ℝ) (M : P → α → ℝ) (hM0 : ∀ p a, 0 ≤ M p a)
    (hfin : ∀ p, Summable (M p)) (hs : Summable fun p => ∑' a, M p a) (hf : ∀ a, |f a| ≤ ∑' p, M p a) :
    Summable fun a => |f a| := by
  have h1 : Summable (fun q : P × α => M q.1 q.2) :=
    (summable_prod_of_nonneg (fun q => hM0 q.1 q.2)).2 ⟨hfin, hs⟩
  have h2 : Summable (fun q : α × P => M q.2 q.1) := by
    have := (Equiv.prodComm α P).summable_iff (f := fun q : P × α => M q.1 q.2)
    exact this.2 h1
  have h3 := ((summable_prod_of_nonneg (fun q : α × P => hM0 q.2 q.1)).1 h2).2
  exact Summable.of_nonneg_of_le (fun a => abs_nonneg _) hf h3

theorem tsum_le_of_majorant {α P : Type*} (f : α → ℝ) (M : P → α → ℝ) (hM0 : ∀ p a, 0 ≤ M p a)
    (hfin : ∀ p, Summable (M p)) (hs : Summable fun p => ∑' a, M p a) (hf : ∀ a, |f a| ≤ ∑' p, M p a) :
    ∑' a, |f a| ≤ ∑' p, ∑' a, M p a := by
  have h1 : Summable (fun q : P × α => M q.1 q.2) :=
    (summable_prod_of_nonneg (fun q => hM0 q.1 q.2)).2 ⟨hfin, hs⟩
  have h2 : Summable (fun q : α × P => M q.2 q.1) := by
    have := (Equiv.prodComm α P).summable_iff (f := fun q : P × α => M q.1 q.2)
    exact this.2 h1
  have h3 := ((summable_prod_of_nonneg (fun q : α × P => hM0 q.2 q.1)).1 h2)
  calc ∑' a, |f a| ≤ ∑' a, ∑' p, M p a :=
        Summable.tsum_le_tsum hf (summable_abs_of_majorant f M hM0 hfin hs hf) h3.2
    _ = ∑' q : α × P, M q.2 q.1 := (h2.tsum_prod' h3.1).symm
    _ = ∑' q : P × α, M q.1 q.2 := (Equiv.prodComm α P).tsum_eq (fun q : P × α => M q.1 q.2) ▸ rfl
    _ = ∑' p, ∑' a, M p a := h1.tsum_prod' hfin

theorem one_le_growth (a b : Dir → ℝ) : 1 ≤ 1 + enorm4 a + enorm4 b := by
  have := Real.sqrt_nonneg (esq a); have := Real.sqrt_nonneg (esq b)
  unfold enorm4; linarith

theorem polyGrowth_nat {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.PolyGrowth dS dS') : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ n s s' α β,
      |F n s s' α β| ≤ C * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ⌈C⌉₊, fun n s s' α β => ?_⟩
  have hb := one_le_growth (dS.pos s) (dS'.pos s')
  set b := 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')
  have h1 := hC n s s' α β
  by_cases hC0 : 0 ≤ C
  · have h2 : b ^ C ≤ b ^ (⌈C⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil C)
    rw [Real.rpow_natCast] at h2
    calc |F n s s' α β| ≤ C * b ^ C := h1
      _ ≤ C * b ^ ⌈C⌉₊ := mul_le_mul_of_nonneg_left h2 hC0
      _ ≤ max C 0 * b ^ ⌈C⌉₊ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h3 : C * b ^ C < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hC0) (Real.rpow_pos_of_pos (by linarith) _)
    linarith [abs_nonneg (F n s s' α β)]

theorem abs_kU_le (e : Link ℤ) : |YMFlow.Lib.Misc.kU (ptR e.1) (midpt e)| ≤ 1 + |(e.1 0 : ℝ)| := by
  have h0 : |midpt e 0 - ptR e.1 0| ≤ 1 / 2 := by
    simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [Pi.single_apply]; split_ifs <;> norm_num
  have h1 : |midpt e 1 - ptR e.1 1| ≤ 1 / 2 := by
    simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [Pi.single_apply]; split_ifs <;> norm_num
  have hx : ptR e.1 0 = (e.1 0 : ℝ) := rfl
  unfold YMFlow.Lib.Misc.kU
  rw [abs_mul, abs_mul]
  have h2 : |ptR e.1 0 + midpt e 0| ≤ 2 * |(e.1 0 : ℝ)| + 1 / 2 := by
    have : ptR e.1 0 + midpt e 0 = 2 * ptR e.1 0 + (midpt e 0 - ptR e.1 0) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two, hx]
    rw [hx] at h0
    linarith
  have h3 : 0 ≤ |ptR e.1 0 + midpt e 0| := abs_nonneg _
  have h4 : 0 ≤ |midpt e 1 - ptR e.1 1| := abs_nonneg _
  have h5 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h5]
  nlinarith [abs_nonneg (e.1 0 : ℝ)]

theorem abs_coord_le_of_mem {x : Pt ℤ} {Y : Finset (Link ℤ)} {e f : Link ℤ} (he : e ∈ shiftLinks x Y)
    (hf : f ∈ shiftLinks x Y) (k : Dir) : |(f.1 k : ℝ)| ≤ |(e.1 k : ℝ)| + 2 * (dOrigin Y : ℝ) := by
  rw [YMFlow.Lib.Torus.mem_shiftLinks] at he hf
  have h1 := YMFlow.Lib.Graphs.subset_ballLinks Y he
  have h2 := YMFlow.Lib.Graphs.subset_ballLinks Y hf
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at h1 h2
  have a1 := h1.1 k
  have a2 := h2.1 k
  simp only [Pi.sub_apply] at a1 a2
  have hz : |f.1 k| ≤ |e.1 k| + 2 * (dOrigin Y : ℤ) :=
    abs_le.2 ⟨by linarith [neg_abs_le (e.1 k)], by linarith [le_abs_self (e.1 k)]⟩
  exact_mod_cast hz

end YMFlow.Lib.Majorant
