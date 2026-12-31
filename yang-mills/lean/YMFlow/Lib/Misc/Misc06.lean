module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Pi.Interval
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Misc.Misc09

/-!
# YMFlow.Lib.Misc.Misc06

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Scaling.Aff`
- `YMFlow.M3.Proofs.TwoVertices.Sites`
- `YMFlow.M3.Proofs.Scaling.Trans`
- `YMFlow.M3.Proofs.Scaling.ContR`
- `YMFlow.M3.Proofs.Scaling.Fine`
- `YMFlow.M3.Proofs.Compositions.Sites`
- `YMFlow.M3.Proofs.Scaling.DMat`
- `YMFlow.M3.Proofs.TwoVertices.Bounds`
- `YMFlow.M3.Proofs.Ward.TrG`
- `YMFlow.M3.Proofs.Ward.Stat`
- `YMFlow.M3.Proofs.Ward.OneP`
- `YMFlow.M3.Proofs.Compositions.Assemble`
- `YMFlow.M3.Proofs.PolyGen.Pair`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open Set
open YMFlow

theorem uniform_of_fintype {ι : Type} [Fintype ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i K K', K ≤ K' → P i K → P i K') (h : ∀ i, ∃ K, P i K) : ∃ K, ∀ i, P i K := by
  choose K hK using h
  refine ⟨∑ i, |K i|, fun i => hmono i _ _ ?_ (hK i)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (K j)) (Finset.mem_univ i))

theorem uniform_of_finite {ι : Type} {s : Set ι} (hs : s.Finite) {P : ι → ℝ → Prop}
    (hmono : ∀ i K K', K ≤ K' → P i K → P i K') (h : ∀ i ∈ s, ∃ K, P i K) : ∃ K, ∀ i ∈ s, P i K := by
  haveI := hs.fintype
  obtain ⟨K, hK⟩ := uniform_of_fintype (ι := s) (P := fun i K => P i K) (fun i K K' hKK' => hmono i K K' hKK')
    (fun i => h i i.2)
  exact ⟨K, fun i hi => hK ⟨i, hi⟩⟩

/-- Bounds `|φ R| ≤ K(1 + log R)` are monotone in `K`. -/
theorem logBound_mono {φ : ℝ → ℝ} {K K' : ℝ} (hK : K ≤ K')
    (h : ∀ R : ℝ, 2 ≤ R → |φ R| ≤ K * (1 + Real.log R)) : ∀ R : ℝ, 2 ≤ R → |φ R| ≤ K' * (1 + Real.log R) := by
  intro R hR
  have hl : 0 ≤ 1 + Real.log R := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R); linarith
  exact (h R hR).trans (mul_le_mul_of_nonneg_right hK hl)

theorem esq_nonneg (x : Dir → ℝ) : 0 ≤ esq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem enorm4_nonneg (x : Dir → ℝ) : 0 ≤ enorm4 x := Real.sqrt_nonneg _

theorem abs_le_enorm4 (x : Dir → ℝ) (i : Dir) : |x i| ≤ enorm4 x := by
  rw [enorm4]
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

theorem enorm4_eq_zero {x : Dir → ℝ} (h : enorm4 x = 0) : x = 0 := by
  funext i
  have := abs_le_enorm4 x i
  rw [h] at this
  exact abs_nonpos_iff.mp this

theorem enorm4_ne_zero {x : Dir → ℝ} (h : x ≠ 0) : enorm4 x ≠ 0 := fun h' => h (enorm4_eq_zero h')

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.M3
variable {N : ℕ} {b : ℕ}

theorem ptR_zero : ptR (0 : Pt ℤ) = 0 := by
  funext i
  simp [ptR]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The coefficient of the transport. -/
def kU (x y : Dir → ℝ) : ℝ := (1 / 2 : ℝ) * (x 0 + y 0) * (y 1 - x 1)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {S S' : Type}

theorem commColourX_sub {X : Lie N} {F F' : TKer N S S'} (h : F.CommColourX X) (h' : F'.CommColourX X) :
    (F - F').CommColourX X := by
  intro n s s'
  simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul, h n s s', h' n s s']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open YMFlow
variable {N : ℕ}

theorem esq_pos {x : Dir → ℝ} (hx : x ≠ 0) : 0 < esq x := by
  have h := enorm4_ne_zero hx
  rw [enorm4] at h
  rcases (esq_nonneg x).lt_or_eq with h' | h'
  · exact h'
  · rw [← h', Real.sqrt_zero] at h
    exact absurd rfl h

theorem ptR_add (p q : Pt ℤ) : ptR (p + q) = ptR p + ptR q := by
  funext i
  simp [ptR]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {b : ℕ}

theorem midpt_shift (e : Link ℤ) (v : Pt ℤ) : midpt (e.1 + v, e.2) = midpt e + ptR v := by
  simp only [midpt, ptR_add]
  abel

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open YMFlow
variable {N : ℕ}

theorem ptR_coarseZ (b : ℕ) (u : Pt ℤ) : ptR (coarseZ b u) = (b : ℝ) • ptR u := by
  funext i
  simp [ptR, coarseZ]

theorem matAct_zero (M : LieEnd N) : matAct M 0 = 0 := by
  simp [matAct]

theorem tgt_ne (e : Link ℤ) : e.1 ≠ e.tgt := by
  intro h
  have h1 := congrFun h e.2
  simp [Link.tgt, YMFlow.unit] at h1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.M3
variable {N : ℕ} {b : ℕ}

theorem enorm4_zero : enorm4 (0 : Dir → ℝ) = 0 := by simp [enorm4, esq]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem shL_inj (u : Pt ℤ) {e f : Link ℤ} : YMFlow.Lib.Misc.tl u e = YMFlow.Lib.Misc.tl u f ↔ e = f := by
  constructor
  · intro h
    obtain ⟨e1, e2⟩ := e; obtain ⟨f1, f2⟩ := f
    simp only [YMFlow.Lib.Misc.tl, Prod.mk.injEq, add_left_inj] at h
    rw [h.1, h.2]
  · intro h; rw [h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The linear map `y ↦ Σ y_i r_i`. -/
def sliceL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (r : Fin m → E) :
    (Fin m → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (r i)

theorem sliceL_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (r : Fin m → E)
    (y : Fin m → ℝ) : sliceL r y = ∑ i, y i • r i := by
  simp [sliceL]

theorem sliceL_single {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (r : Fin m → E) (i : Fin m) :
    sliceL r (Pi.single i 1) = r i := by
  rw [sliceL_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `M = Σ_{e∈S}‖A_e‖`. -/
def massS (S : Finset (Link ℤ)) (A : Field ℤ (Lie N)) : ℝ := ∑ e ∈ S, ‖A e‖

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ContDiff
open YMFlow
variable {N : ℕ}

theorem ptR_neg (u : Pt ℤ) : ptR (-u) = -ptR u := by
  funext i
  simp [ptR]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem OmegaM_apply (i j : Dir) :
    OmegaM i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl

end YMFlow.Lib.Misc
