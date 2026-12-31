module

public import YMFlow.M2.Proofs.Output.Trans
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Lib.Misc.Misc16

/-!
# The torus sum of a local action is invariant under the point symmetries

`W(U) = Σ_{x∈Λ} Σ_X a_X(θ_x U)` on a torus, and on `ℤ⁴` only the differences `W(V) - W(U)` of finitely
different fields are invariant (`LocalAction.symm`). The box argument: cut the periodic field off outside a
cube of side `2kL`; the difference with the flat field is `(2k)⁴ W(U) + O(k³)`, and the same for the pulled
field, whose cut-off is the pull of the cut-off; dividing by `k⁴` gives `W(U^σ) = W(U)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mem_cubeI {R : ℤ} {x : Pt ℤ} : x ∈ Lib.Misc.cubeI R ↔ ∀ i, -R ≤ x i ∧ x i ≤ R := by
  simp [Lib.Misc.cubeI]

theorem cubeI_mono {R R' : ℤ} (h : R ≤ R') : Lib.Misc.cubeI R ⊆ Lib.Misc.cubeI R' := by
  intro x hx
  rw [mem_cubeI] at hx ⊢
  exact fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem card_cubeI {R : ℤ} (hR : 0 ≤ R) : ((Lib.Misc.cubeI R).card : ℝ) = (2 * R + 1) ^ 4 := by
  simp only [Lib.Misc.cubeI, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  have h : (((R + 1 - -R).toNat : ℤ) : ℝ) = 2 * R + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [Nat.cast_pow, ← h]
  norm_cast

theorem card_sdiff_cubeI {R0 R1 : ℤ} (h : R0 ≤ R1) (h1 : 0 ≤ R1) :
    ((Lib.Misc.cubeI R1 \ Lib.Misc.cubeI R0).card : ℝ) ≤ 4 * (2 * R1 + 1) ^ 3 * (2 * (R1 - R0)) := by
  have hs := Finset.card_sdiff_add_card_eq_card (cubeI_mono h)
  have hc : ((Lib.Misc.cubeI R1 \ Lib.Misc.cubeI R0).card : ℝ) = (2 * R1 + 1) ^ 4 - (Lib.Misc.cubeI R0).card := by
    rw [← card_cubeI h1, ← hs]
    push_cast
    ring
  rw [hc]
  have ha : (0 : ℝ) ≤ 2 * R1 + 1 := by positivity
  set a : ℝ := 2 * R1 + 1
  by_cases h0 : 0 ≤ R0
  · rw [card_cubeI h0]
    have hb : (0 : ℝ) ≤ 2 * R0 + 1 := by positivity
    have hab : (2 * (R0 : ℝ) + 1) ≤ a := by simp only [a]; exact_mod_cast (by omega : 2 * R0 + 1 ≤ 2 * R1 + 1)
    set b : ℝ := 2 * R0 + 1
    have e : 2 * ((R1 : ℝ) - R0) = a - b := by simp only [a, b]; ring
    rw [e]
    have h3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb hab 3
    have h2 : b ^ 2 * a ≤ a ^ 3 := by nlinarith [pow_le_pow_left₀ hb hab 2]
    have h2' : b * a ^ 2 ≤ a ^ 3 := by nlinarith
    have e2 : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
    rw [e2]
    have hd : 0 ≤ a - b := by linarith
    nlinarith
  · have hn : (0 : ℝ) ≤ (Lib.Misc.cubeI R0).card := Nat.cast_nonneg _
    have hR : a ≤ 2 * ((R1 : ℝ) - R0) := by
      simp only [a]
      have : (R0 : ℝ) ≤ -1 := by exact_mod_cast (by omega : R0 ≤ -1)
      linarith
    have h3 : 0 ≤ a ^ 3 := pow_nonneg ha 3
    nlinarith

/-! ## Sums over a point and a finite set of links -/

/-- `m X` on the points of `S X`, zero elsewhere. -/
def indM (m : Finset (Link ℤ) → ℝ) (S : Finset (Link ℤ) → Finset (Pt ℤ)) (t : Finset (Link ℤ) × Pt ℤ) : ℝ :=
  if t.2 ∈ S t.1 then m t.1 else 0

theorem hasSum_indM (m : Finset (Link ℤ) → ℝ) (S : Finset (Link ℤ) → Finset (Pt ℤ)) (X : Finset (Link ℤ)) :
    HasSum (fun x => indM m S (X, x)) (m X * (S X).card) := by
  have e : m X * (S X).card = ∑ x ∈ S X, indM m S (X, x) := by
    have h1 : ∀ x ∈ S X, indM m S (X, x) = m X := fun x hx => if_pos hx
    rw [Finset.sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_comm]
  rw [e]
  exact hasSum_sum_of_ne_finset_zero fun x hx => if_neg hx

theorem summable_indM {m : Finset (Link ℤ) → ℝ} (S : Finset (Link ℤ) → Finset (Pt ℤ)) (hm : ∀ X, 0 ≤ m X)
    (hs : Summable fun X => m X * (S X).card) :
    Summable (indM m S) ∧ ∑' t, indM m S t = ∑' X, m X * (S X).card := by
  have hnn : ∀ t, 0 ≤ indM m S t := fun t => by
    unfold indM
    split_ifs
    · exact hm _
    · exact le_rfl
  have hsum : Summable (indM m S) :=
    (summable_prod_of_nonneg hnn).2 ⟨fun X => (hasSum_indM m S X).summable,
      hs.congr fun X => (hasSum_indM m S X).tsum_eq.symm⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' fun X => (hasSum_indM m S X).summable]
  exact tsum_congr fun X => (hasSum_indM m S X).tsum_eq

theorem tsum_bound (f : Pt ℤ × Finset (Link ℤ) → ℝ) (m : Finset (Link ℤ) → ℝ)
    (S : Finset (Link ℤ) → Finset (Pt ℤ)) (hf0 : ∀ x X, x ∉ S X → f (x, X) = 0)
    (hf : ∀ x X, |f (x, X)| ≤ m X) (hs : Summable fun X => m X * (S X).card) :
    Summable f ∧ |∑' t, f t| ≤ ∑' X, m X * (S X).card := by
  have hm : ∀ X, 0 ≤ m X := fun X => (abs_nonneg _).trans (hf 0 X)
  obtain ⟨hsum, htsum⟩ := summable_indM S hm hs
  set e := Equiv.prodComm (Pt ℤ) (Finset (Link ℤ))
  have hsum' : Summable (indM m S ∘ e) := (Equiv.summable_iff e).2 hsum
  have htsum' : ∑' t, (indM m S ∘ e) t = ∑' X, m X * (S X).card := by
    rw [← htsum]
    exact e.tsum_eq (indM m S)
  have hb : ∀ t, ‖f t‖ ≤ (indM m S ∘ e) t := by
    rintro ⟨x, X⟩
    show ‖f (x, X)‖ ≤ indM m S (X, x)
    unfold indM
    split_ifs with hx
    · exact hf x X
    · rw [hf0 x X hx, norm_zero]
  refine ⟨Summable.of_norm_bounded hsum' hb, ?_⟩
  rw [← Real.norm_eq_abs, ← htsum']
  exact tsum_of_norm_bounded hsum'.hasSum hb

/-! ## The main term -/

/-- The cube `[-kL, kL)⁴`, a union of `(2k)⁴` periods. -/
def cubeP (k : ℕ) (L : ℕ+) : Finset (Pt ℤ) := Fintype.piFinset fun _ => Ico (-(k * L : ℤ)) (k * L)

theorem sum_cubeP (L : ℕ+) (k : ℕ) (g : Pt (Torus L) → ℝ) :
    ∑ x ∈ cubeP k L, g (proj L x) = (2 * k) ^ 4 * ∑ y, g y := by
  have hL : (0 : ℤ) < L := by exact_mod_cast L.pos
  set M : Finset (Pt ℤ) := Fintype.piFinset fun _ => Ico (-(k : ℤ)) k
  have e : ∑ x ∈ cubeP k L, g (proj L x) = ∑ p ∈ (univ : Finset (Pt (Torus L))) ×ˢ M, g p.1 := by
    refine Finset.sum_nbij' (fun x => (proj L x, fun j => x j / L))
      (fun p => liftPt p.1 + fun j => (L : ℤ) * p.2 j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [cubeP, Fintype.mem_piFinset, mem_Ico] at hx
      simp only [M, mem_product, mem_univ, true_and, Fintype.mem_piFinset, mem_Ico]
      intro j
      refine ⟨(Int.le_ediv_iff_mul_le hL).2 (by linarith [(hx j).1]), (Int.ediv_lt_iff_lt_mul hL).2 ?_⟩
      linarith [(hx j).2]
    · rintro ⟨y, m⟩ hp
      simp only [M, mem_product, mem_univ, true_and, Fintype.mem_piFinset, mem_Ico] at hp
      simp only [cubeP, Fintype.mem_piFinset, mem_Ico, Pi.add_apply, liftPt]
      intro j
      have h0 : (0 : ℤ) ≤ ((y j).val : ℤ) := Int.natCast_nonneg _
      have h1 : ((y j).val : ℤ) < L := by exact_mod_cast (y j).val_lt
      have h2 : (L : ℤ) * (-(k : ℤ)) ≤ L * m j := mul_le_mul_of_nonneg_left (hp j).1 hL.le
      have h3 : (L : ℤ) * m j ≤ L * (k - 1) := mul_le_mul_of_nonneg_left (by linarith [(hp j).2]) hL.le
      constructor <;> nlinarith
    · intro x _
      funext j
      simp only [Pi.add_apply, liftPt, proj, ZMod.val_intCast]
      exact Int.emod_add_mul_ediv (x j) L
    · rintro ⟨y, m⟩ _
      simp only [Prod.mk.injEq]
      constructor
      · funext j
        simp [proj, liftPt]
      · funext j
        simp only [Pi.add_apply, liftPt]
        rw [Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
          (by exact_mod_cast (y j).val_lt), zero_add]
  rw [e, Finset.sum_product, Finset.sum_comm]
  simp only [sum_const, nsmul_eq_mul]
  congr 1
  simp only [M, Fintype.card_piFinset, Int.card_Ico, prod_const, card_univ, Fintype.card_fin]
  have : ((k : ℤ) - -(k : ℤ)).toNat = 2 * k := by omega
  rw [this]
  push_cast
  ring

end YMFlow.M2.Proofs.Output
