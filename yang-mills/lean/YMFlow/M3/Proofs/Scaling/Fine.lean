module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Pi.Interval
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Paper.Defs.AppBFun
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Resolvent.RJ2

/-!
# x.scaling, helper: the fine sites in coarse units

The fine links and points of `JSpace.fineL`, `JSpace.fineP` sit at `b⁻¹` times their positions in fine units, and the
coarse shift by `u` is the fine shift by `bu`. So the value in transport frames of `F.fluxScale b` at the fine sites and
`t` is that of `F` at the sites of `ℤ⁴` and `b⁻²t`, and `F.fluxScale b` commutes with the coarse magnetic translations
when `F` commutes with all magnetic translations. A pair of fine sites at bounded distance is the shift of a pair from a
finite set.
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

theorem midpt_add (p q : Pt ℤ) (i : Dir) : midpt (p + q, i) = midpt (p, i) + ptR q := by
  simp only [midpt, Lib.Misc.ptR_add]
  abel

theorem shiftPos_fineLink {b : ℕ} (hb : 1 ≤ b) : Lib.Torus.ShiftPos (fineLinkSites b) := by
  intro u e
  have hb' : (b : ℝ) ≠ 0 := Lib.Resolvent.bne0 hb
  change (b : ℝ)⁻¹ • midpt (e.1 + coarseZ b u, e.2) = (b : ℝ)⁻¹ • midpt e + ptR u
  rw [midpt_add, Lib.Misc.ptR_coarseZ, smul_add, smul_smul, inv_mul_cancel₀ hb', one_smul]

theorem shiftPos_finePt {b : ℕ} (hb : 1 ≤ b) : Lib.Torus.ShiftPos (finePtSites b) := by
  intro u x
  have hb' : (b : ℝ) ≠ 0 := Lib.Resolvent.bne0 hb
  change (b : ℝ)⁻¹ • ptR (x + coarseZ b u) = (b : ℝ)⁻¹ • ptR x + ptR u
  rw [Lib.Misc.ptR_add, Lib.Misc.ptR_coarseZ, smul_add, smul_smul, inv_mul_cancel₀ hb', one_smul]

section Gen

variable {S S' : Type} {b : ℕ} {dS dSf : SiteData S} {dS' dS'f : SiteData S'}

end Gen

/-! ## Representatives of pairs at bounded distance -/

theorem exists_shift_box {b : ℕ} (hb : 1 ≤ b) (p p' : Pt ℤ) (M : ℤ) (h : ∀ i, |p' i - p i| ≤ M) :
    ∃ u : Pt ℤ, p + coarseZ b u ∈ Set.Icc (0 : Pt ℤ) (fun _ => (b : ℤ)) ∧
      p' + coarseZ b u ∈ Set.Icc (fun _ => -M) (fun _ => (b : ℤ) + M) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine ⟨fun i => -(p i / b), ⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩ <;>
    simp only [Pi.add_apply, coarseZ, Pi.zero_apply] <;>
    have h1 := Int.emod_nonneg (p i) hb'.ne' <;>
    have h2 := Int.emod_lt_of_pos (p i) hb' <;>
    have h3 := Int.emod_def (p i) b <;>
    have h4 := h i <;>
    rw [abs_le] at h4 <;>
    nlinarith

theorem finite_box (a c a' c' : Pt ℤ) {T T' : Type} [Finite T] [Finite T'] :
    {pr : (Pt ℤ × T) × (Pt ℤ × T') | pr.1.1 ∈ Set.Icc a c ∧ pr.2.1 ∈ Set.Icc a' c'}.Finite := by
  have h : {pr : (Pt ℤ × T) × (Pt ℤ × T') | pr.1.1 ∈ Set.Icc a c ∧ pr.2.1 ∈ Set.Icc a' c'} =
      (Set.Icc a c ×ˢ Set.univ) ×ˢ (Set.Icc a' c' ×ˢ Set.univ) := by
    ext pr
    simp
  rw [h]
  exact ((Set.finite_Icc a c).prod Set.finite_univ).prod ((Set.finite_Icc a' c').prod Set.finite_univ)

/-- Integer coordinates from a bound on the Euclidean distance of positions within `1/2` of the base points. -/
theorem int_coord_bound {p p' : Pt ℤ} {v v' : Dir → ℝ} {D : ℝ} (hv : ∀ i, |v i| ≤ 1 / 2) (hv' : ∀ i, |v' i| ≤ 1 / 2)
    (hD : enorm4 ((ptR p + v) - (ptR p' + v')) ≤ D) (i : Dir) : ((|p' i - p i| : ℤ) : ℝ) ≤ D + 1 := by
  have h := (Lib.Misc.abs_le_enorm4 _ i).trans hD
  simp only [Pi.sub_apply, Pi.add_apply, ptR] at h
  push_cast
  have h1 := hv i
  have h2 := hv' i
  rw [abs_le] at h h1 h2 ⊢
  constructor <;> linarith

theorem abs_half_single (j i : Dir) : |((1 / 2 : ℝ) • (Pi.single j (1 : ℝ) : Dir → ℝ)) i| ≤ 1 / 2 := by
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

end YMFlow.M3.Proofs.Scaling
