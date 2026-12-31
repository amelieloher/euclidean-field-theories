module

public import YMFlow.M2.Proofs.Omission.Orders
public import YMFlow.M1.Defs.Common
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Symmetry
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import YMFlow.M1.Defs.FlowData
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Torus.Torus01

/-!
# The block norms of `E_X ∘ Θ` (04:30)

A symmetry `Θ` of the torus moves the links by `lkS Θ` (a bijection) and changes distances by at most
one (the links reversed by `Θ` are shifted by a unit vector). The derivative of `V ↦ E_X(Θ.pull V)` at
unit vectors on the links `es` is a derivative of `E_X` at `Θ.pull U` at unit vectors on the links
`(lkS Θ)⁻¹ ∘ es` (M1 `derivX_pull_apply`, `derivX_restrict`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Omission

open YMFlow YMFlow.M2
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

/-! ## Distances -/

/-- The shift of the base point of a reversed link. -/
def shiftOf (Θ : Sym (Torus L)) (e : Link (Torus L)) : Pt (Torus L) :=
  if Θ.flip (Θ.perm e.2) then unit (Θ.perm e.2) else 0

theorem lkS_fst (Θ : Sym (Torus L)) (e : Link (Torus L)) :
    (Lib.Taylor.lkS Θ e).1 = Θ.apply e.1 - shiftOf Θ e := by
  unfold Lib.Taylor.lkS Sym.applyLink shiftOf
  by_cases h : Θ.flip (Θ.perm e.2) = true <;> simp [h]

theorem shiftOf_mem (Θ : Sym (Torus L)) (e : Link (Torus L)) (k : Dir) :
    shiftOf Θ e k = 0 ∨ shiftOf Θ e k = 1 := by
  unfold shiftOf unit
  split_ifs
  · by_cases hk : k = Θ.perm e.2
    · subst hk; right; simp
    · left; simp [hk]
  · left; rfl

theorem cabs_shift_sub_le (Θ : Sym (Torus L)) (x y : Link (Torus L)) (k : Dir) :
    CoordAbs.cabs (-(shiftOf Θ x k - shiftOf Θ y k)) ≤ 1 := by
  rw [Lib.Torus.cabs_torus_neg]
  rcases shiftOf_mem Θ x k with h1 | h1 <;> rcases shiftOf_mem Θ y k with h2 | h2 <;>
    simp only [h1, h2, sub_self, sub_zero, zero_sub, Lib.Torus.cabs_torus_neg, Lib.Misc.cabs_zero] <;>
    first | exact zero_le_one | exact Lib.Misc.cabs_one_le

theorem cabs_sgn_mul (Θ : Sym (Torus L)) (k : Dir) (a : Torus L) :
    CoordAbs.cabs (Θ.sgn k * a) = CoordAbs.cabs a := by
  unfold Sym.sgn
  split_ifs
  · rw [neg_one_mul, Lib.Torus.cabs_torus_neg]
  · rw [one_mul]

/-- `|Θe - Θf| ≤ |e - f| + 1` for the links of the torus. -/
theorem ldist_lkS_le (Θ : Sym (Torus L)) (x y : Link (Torus L)) :
    ldist (Lib.Taylor.lkS Θ x) (Lib.Taylor.lkS Θ y) ≤ ldist x y + 1 := by
  unfold ldist pdist
  refine Finset.sup_le fun k _ => ?_
  rw [lkS_fst, lkS_fst]
  have h : (Θ.apply x.1 - shiftOf Θ x) k - (Θ.apply y.1 - shiftOf Θ y) k =
      Θ.sgn k * (x.1 (Θ.perm.symm k) - y.1 (Θ.perm.symm k)) + -(shiftOf Θ x k - shiftOf Θ y k) := by
    simp only [Pi.sub_apply, Sym.apply]; ring
  rw [h]
  refine (Lib.Taylor.cabs_add_le _ _).trans (add_le_add ?_ (cabs_shift_sub_le Θ x y k))
  rw [cabs_sgn_mul]
  exact Finset.le_sup (f := fun i => CoordAbs.cabs (x.1 i - y.1 i)) (Finset.mem_univ _)

/-! ## `lkS Θ` as a permutation of the links -/

/-- `lkS Θ` as a bijection of the links of the torus. -/
def lkEquiv (Θ : Sym (Torus L)) : Link (Torus L) ≃ Link (Torus L) :=
  Equiv.ofBijective (Lib.Taylor.lkS Θ) ⟨Lib.Taylor.lkS_injective Θ, Finite.injective_iff_surjective.1 (Lib.Taylor.lkS_injective Θ)⟩

theorem lkS_symm (Θ : Sym (Torus L)) (f : Link (Torus L)) : Lib.Taylor.lkS Θ ((lkEquiv Θ).symm f) = f :=
  (lkEquiv Θ).apply_symm_apply f

theorem eq_symm_of_lkS (Θ : Sym (Torus L)) {g f : Link (Torus L)} (h : Lib.Taylor.lkS Θ g = f) :
    g = (lkEquiv Θ).symm f := by
  rw [← h]; exact ((lkEquiv Θ).symm_apply_apply g).symm

/-- The diameter of a tuple changes by at most one under `(lkS Θ)⁻¹`. -/
theorem tupleDiam_le_symm (Θ : Sym (Torus L)) {l : ℕ} (v : Fin l → Link (Torus L)) :
    tupleDiam v ≤ tupleDiam (fun i => (lkEquiv Θ).symm (v i)) + 1 := by
  refine Finset.sup_le fun st _ => ?_
  have h := ldist_lkS_le Θ ((lkEquiv Θ).symm (v st.1)) ((lkEquiv Θ).symm (v st.2))
  rw [lkS_symm, lkS_symm] at h
  refine h.trans (Nat.add_le_add_right ?_ 1)
  exact Finset.le_sup (f := fun st : Fin l × Fin l =>
    ldist ((lkEquiv Θ).symm (v st.1)) ((lkEquiv Θ).symm (v st.2))) (Finset.mem_univ st)

/-! ## Derivatives of `E_X ∘ Θ` at unit vectors -/

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem pullL_single (Θ : Sym (Torus L)) (X : Finset (Link (Torus L))) (U : Field (Torus L) (SU N))
    (f : Link (Torus L)) (hf : f ∈ (Finset.univ : Finset (Link (Torus L)))) (Y : Lie N) :
    Lib.Taylor.pullL Θ X U (Lib.Resolvent.restrictL (Finset.subset_univ _)
      (Pi.single (⟨f, hf⟩ : (Finset.univ : Finset (Link (Torus L)))) Y)) =
      fun g : X => if g.1 = (lkEquiv Θ).symm f then Lib.Taylor.twL Θ U g.1 Y else 0 := by
  funext g
  rw [Lib.Taylor.pullL_apply, Lib.Resolvent.restrictL_apply]
  by_cases hg : g.1 = (lkEquiv Θ).symm f
  · rw [if_pos hg]
    have h1 : Lib.Taylor.lkS Θ g.1 = f := by rw [hg, lkS_symm]
    simp [h1]
  · rw [if_neg hg]
    have h1 : Lib.Taylor.lkS Θ g.1 ≠ f := fun h' => hg (eq_symm_of_lkS Θ h')
    simp [h1]

/-- The derivative of `V ↦ E_X(Θ.pull V)` at unit vectors on the links `es` is at most the block norm
of `D^jE_X(Θ.pull U)` at the links `(lkS Θ)⁻¹ ∘ es`. -/
theorem norm_deriv_pull_le (Θ : Sym (Torus L)) (X : Finset (Link (Torus L))) {j : ℕ} (hj6 : j ≤ 6)
    (es : Fin j → Link (Torus L)) (h : ∀ i, es i ∈ (Finset.univ : Finset (Link (Torus L))))
    (Ys : Fin j → Lie N) (hY : ∀ i, ‖Ys i‖ ≤ 1) (U : Field (Torus L) (SU N)) :
    (‖derivX (fun V => d.E X (Θ.pull V)) Finset.univ U j
        (fun i => Pi.single (⟨es i, h i⟩ : (Finset.univ : Finset (Link (Torus L)))) (Ys i))‖₊ : ℝ≥0∞) ≤
      grpCoef (d.E X) X (Θ.pull U) (fun i => (lkEquiv Θ).symm (es i)) := by
  have hdep := d.E_dep X
  have hX' := Lib.Taylor.dependsOn_pull' Θ hdep
  have hck := Lib.Taylor.isCk_pull' Θ hdep (d.E_smooth X)
  have hcd : ContDiffAt ℝ j (chart (fun V => d.E X (Θ.pull V)) (X.image (Lib.Taylor.lkS Θ)) U) 0 :=
    Lib.Taylor.contDiffAt_nat_of_isCk (k := 6) hck U hj6
  rw [Lib.Resolvent.derivX_restrict (Finset.subset_univ _) hX' U j hcd, Lib.Taylor.derivX_pull_apply Θ hdep U j]
  simp only [pullL_single]
  by_cases hall : ∀ i, (lkEquiv Θ).symm (es i) ∈ X
  · unfold grpCoef
    refine le_iSup_of_le hall (le_iSup_of_le (fun i => Lib.Taylor.twL Θ U ((lkEquiv Θ).symm (es i)) (Ys i))
      (le_iSup_of_le (fun i => by rw [LinearIsometryEquiv.norm_map]; exact hY i) (le_of_eq ?_)))
    congr 3
    funext i g
    by_cases hg : g.1 = (lkEquiv Θ).symm (es i)
    · have hg' : g = ⟨(lkEquiv Θ).symm (es i), hall i⟩ := Subtype.ext hg
      subst hg'
      simp
    · have hg' : g ≠ ⟨(lkEquiv Θ).symm (es i), hall i⟩ := fun h' => hg (congrArg Subtype.val h')
      simp [hg, hg']
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hz : (fun g : X => if g.1 = (lkEquiv Θ).symm (es i) then Lib.Taylor.twL Θ U g.1 (Ys i) else 0) = 0 := by
      funext g
      rw [if_neg fun (hg : g.1 = (lkEquiv Θ).symm (es i)) => hi (hg ▸ g.2)]
      rfl
    rw [ContinuousMultilinearMap.map_coord_zero _ i hz]
    simp

end

end YMFlow.M2.Proofs.Omission
