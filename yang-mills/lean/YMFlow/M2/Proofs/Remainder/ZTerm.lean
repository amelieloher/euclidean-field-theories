module

public import YMFlow.M2.Proofs.Remainder.ZDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep04

/-!
# Termwise differentiation of differences which sum to zero

If the differences `f_i(τ) = r_i(A + Σ_l τ_l X_l δ_{e_l}) - r_i(A)` sum to zero for every `τ`, are `C^n`,
and their derivatives of order `≤ n` are bounded uniformly by a summable family, then the derivatives of
order `n ≥ 1` of the terms at `τ = 0` are absolutely summable with the sum `0` (Mathlib
`iteratedFDeriv_tsum`). For a local term `κ a_Y(θ_x exp(sB))` the bounds are those of the copied M1
`termSlice_bound` (order `≥ 1`) and `‖a_Y‖_∞` (order `0`), all at most `|κ| M_k ‖a_Y‖_{C^n}` times the
number of the links `e_l` in the support; the support condition makes them summable over `(x, Y)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ}

theorem norm_single_one {n : ℕ} (l : Fin n) : ‖(Pi.single l (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
  rw [Pi.norm_single, norm_one]

/-- The derivatives of order `n ≥ 1` of terms whose differences sum to zero. -/
theorem zero_of_diff {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) {n : ℕ}
    (hn : 1 ≤ n) (es : Fin n → Link ℤ) (Xs : Fin n → Lie N)
    (hcd : ∀ i, ContDiff ℝ n (fun τ : Fin n → ℝ => r i (A + ∑ l, τ l • atLink (es l) (Xs l))))
    (v : ℕ → ι → ℝ) (hv : ∀ k ≤ n, Summable (v k))
    (hb : ∀ k ≤ n, ∀ i (τ : Fin n → ℝ), ‖iteratedFDeriv ℝ k (fun τ : Fin n → ℝ =>
      r i (A + ∑ l, τ l • atLink (es l) (Xs l)) - r i A) τ‖ ≤ v k i)
    (hsum : ∀ τ : Fin n → ℝ, ∑' i, (r i (A + ∑ l, τ l • atLink (es l) (Xs l)) - r i A) = 0) :
    (Summable fun i => |dirDeriv (r i) A es Xs|) ∧ ∑' i, dirDeriv (r i) A es Xs = 0 := by
  set f : ι → (Fin n → ℝ) → ℝ := fun i τ => r i (A + ∑ l, τ l • atLink (es l) (Xs l)) - r i A
    with hf
  have hfd : ∀ i, ContDiff ℝ n (f i) := fun i => (hcd i).sub contDiff_const
  have hn0 : n ≠ 0 := by omega
  have hD : ∀ i, dirDeriv (r i) A es Xs = iteratedFDeriv ℝ n (f i) 0 (fun l => Pi.single l 1) := by
    intro i
    have e1 : iteratedFDeriv ℝ n (f i) 0 =
        iteratedFDeriv ℝ n (fun τ : Fin n → ℝ => r i (A + ∑ l, τ l • atLink (es l) (Xs l))) 0 -
          iteratedFDeriv ℝ n (fun _ : Fin n → ℝ => r i A) 0 :=
      iteratedFDeriv_sub_apply (hcd i).contDiffAt contDiffAt_const
    rw [e1, iteratedFDeriv_const_of_ne hn0, Pi.zero_apply, sub_zero]
    rfl
  have hw : ∀ i, |iteratedFDeriv ℝ n (f i) 0 (fun l => Pi.single l 1)| ≤ v n i := by
    intro i
    refine ((iteratedFDeriv ℝ n (f i) 0).le_opNorm _).trans ?_
    simp only [norm_single_one, Finset.prod_const_one, mul_one]
    exact hb n le_rfl i 0
  refine ⟨?_, ?_⟩
  · simp only [hD]
    exact Summable.of_nonneg_of_le (fun i => abs_nonneg _) hw (hv n le_rfl)
  have hsM : Summable fun i => iteratedFDeriv ℝ n (f i) 0 :=
    Summable.of_norm_bounded (hv n le_rfl) fun i => hb n le_rfl i 0
  have h1 := iteratedFDeriv_tsum (𝕜 := ℝ) (N := (n : ℕ∞)) (f := f) (v := v)
    (fun i => by exact_mod_cast hfd i) (fun k hk => hv k (by exact_mod_cast hk))
    (fun k i x hk => hb k (by exact_mod_cast hk) i x) (k := n) le_rfl
  have h2 : (fun y => ∑' i, f i y) = fun _ => (0 : ℝ) := funext hsum
  rw [h2, iteratedFDeriv_const_of_ne hn0] at h1
  have h3 := congrFun h1 0
  have h4 := ContinuousMultilinearMap.tsum_eval hsM (fun l => Pi.single l 1)
  simp only [hD]
  rw [← h4, ← h3]
  rfl

/-! ## The bounds for a local term -/

/-- The number of the links `e_l` in `Y + x`. -/
def indS {n : ℕ} (x : Pt ℤ) (Y : Finset (Link ℤ)) (es : Fin n → Link ℤ) : ℝ :=
  ∑ l, if es l ∈ shiftLinks x Y then (1 : ℝ) else 0

theorem indS_nonneg {n : ℕ} (x : Pt ℤ) (Y : Finset (Link ℤ)) (es : Fin n → Link ℤ) :
    0 ≤ indS x Y es :=
  Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num

theorem one_le_indS {n : ℕ} {x : Pt ℤ} {Y : Finset (Link ℤ)} {es : Fin n → Link ℤ}
    (h : ∃ l, es l ∈ shiftLinks x Y) : 1 ≤ indS x Y es := by
  obtain ⟨l, hl⟩ := h
  refine le_trans (le_of_eq (if_pos hl).symm) (Finset.single_le_sum
    (f := fun l => if es l ∈ shiftLinks x Y then (1 : ℝ) else 0)
    (fun l _ => by split_ifs <;> norm_num) (Finset.mem_univ l))

/-- The constant of the bound of order `k`. -/
def Mk (n : ℕ) (Cm r s : ℝ) (k : ℕ) : ℝ := 2 + k * (k.factorial * (Cm * (n * r) * s) ^ k)

theorem Dsum_le {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (Y : Finset (Link R)) {k n : ℕ} (h : k ≤ n) : Lib.OneStep.Dsum f Y k ≤ k * cNorm f Y n := by
  unfold Lib.OneStep.Dsum
  refine (Finset.sum_le_sum fun l hl => Lib.OneStep.supDeriv_le_cNorm f Y
    (le_trans (Finset.mem_Icc.1 hl).2 h)).trans ?_
  simp

/-- The slice of a local term. -/
def locSlice {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ s : ℝ) (x : Pt ℤ)
    (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) {n : ℕ} (es : Fin n → Link ℤ) (Xs : Fin n → Lie N)
    (τ : Fin n → ℝ) : ℝ :=
  κ * W.a Y (translate x (expField (s • (A + ∑ l, τ l • atLink (es l) (Xs l)))))

theorem locSlice_eq {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ s : ℝ) (x : Pt ℤ)
    (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) {n : ℕ} (es : Fin n → Link ℤ) (Xs : Fin n → Lie N) :
    locSlice W κ s x Y A es Xs = fun τ => κ * Lib.Misc.sliceFn (W.a Y) (Lib.Misc.tl x) s A es Xs τ := rfl

theorem locSlice_const {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ s : ℝ) (x : Pt ℤ)
    (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) {n : ℕ} (es : Fin n → Link ℤ) (Xs : Fin n → Lie N)
    (h : ¬ ∃ l, es l ∈ shiftLinks x Y) (τ : Fin n → ℝ) :
    locSlice W κ s x Y A es Xs τ = locSlice W κ s x Y A es Xs 0 := by
  unfold locSlice
  congr 1
  refine W.dep Y _ _ fun e he => ?_
  have hm : ∀ l, ((e.1 + x, e.2) : Link ℤ) ≠ es l := fun l hl =>
    h ⟨l, hl ▸ Finset.mem_image_of_mem _ (Finset.mem_coe.1 he)⟩
  simp only [translate, expField, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, atLink,
    Pi.single_apply, hm, if_false, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

theorem locSlice_contDiffAt (hS : Facts.SU.Stmt N) {n : ℕ} {Cm : ℝ} (hC : Lib.OneStep.CmProp N n Cm)
    {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2)
    (x : Pt ℤ) (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) (es : Fin n → Link ℤ)
    (Xs : Fin n → Lie N) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (τ : Fin n → ℝ) :
    ContDiffAt ℝ k (locSlice W κ s x Y A es Xs) τ ∧
    ENNReal.ofReal ‖iteratedFDeriv ℝ k (locSlice W κ s x Y A es Xs) τ‖ ≤
      ENNReal.ofReal (|κ| * (k.factorial * (Cm * (n * ∑ l, ‖Xs l‖) * s) ^ k)) *
        Lib.OneStep.Dsum (W.a Y) Y k := by
  rw [locSlice_eq]
  exact Lib.OneStep.termSlice_bound hS hC κ (W.a Y) Y (W.dep Y)
    (fun U => (W.smooth Y U).of_le (by exact_mod_cast le_top)) (Lib.Misc.tl x) hk1 hk hs0 hs1 A
    es Xs (Finset.sum_nonneg fun l _ => norm_nonneg _)
    (fun l => Finset.single_le_sum (f := fun l => ‖Xs l‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ l)) τ

theorem locSlice_contDiff (hS : Facts.SU.Stmt N) {n : ℕ} {Cm : ℝ} (hC : Lib.OneStep.CmProp N n Cm)
    (hn : 1 ≤ n) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ : ℝ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 2) (x : Pt ℤ) (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) (es : Fin n → Link ℤ)
    (Xs : Fin n → Lie N) : ContDiff ℝ n (locSlice W κ s x Y A es Xs) :=
  contDiff_iff_contDiffAt.2 fun τ =>
    (locSlice_contDiffAt hS hC W κ hs0 hs1 x Y A es Xs hn le_rfl τ).1

end YMFlow.M2.Proofs.Remainder
