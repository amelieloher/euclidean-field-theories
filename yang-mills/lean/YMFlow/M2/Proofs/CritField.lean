module

public import YMFlow.M2.Proofs.CritField.Inst.ZMain
public import YMFlow.M2.Proofs.CritField.Inst.TMain
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.Flow
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Critical.Critical09
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14

/-!
# x.critfield: the critical field, the second derivative and its inverse

The formal sum `Φ(exp(A)exp(a), exp(B))` is treated once, on an abstract pair of lattices (`Lat`), with constants
which do not depend on the lattice (`Lat/*`); `ℤ⁴` and the tori are the instances `Inst/*`. Here the constants are
chosen and the clauses of the statement are put together.
-/

public section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritField

/-- The kernel of the limit action is in the class of Statement 4.9, so the covariance bounds apply. -/
theorem flat_input {N : ℕ} {ε : ℝ} {K : Construction N ε} (hkm : _root_.YMFlow.M2.KmAll.Stmt N ε K)
    (hfs : _root_.YMFlow.M2.FlowSeries.Stmt N ε K) (hfl : _root_.YMFlow.Fluctuation.Stmt N ε K)
    {q : ℕ} (hq : 1 ≤ q) (Fd : PertFlow K q) :
    ∃ cf Cf : ℝ, 0 < cf ∧ (Fd.Winf 0).kernel.IsSymm ∧
      (∀ e e' X Y, (Fd.Winf 0).hessian e e' X Y = (Fd.Winf 0).kernel e e' * inner ℝ X Y) ∧
      Fluctuation.PartI K.params cf Cf (Fd.Winf 0).kernel ∧ Fluctuation.PartVI K.params cf Cf (Fd.Winf 0).kernel := by
  obtain ⟨hK, hH, -⟩ := (hfs q hq Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit
  obtain ⟨-, -, ck, ν, Ck, h1, h2, h3, -, -, -, ⟨G, hG⟩, h4⟩ := hkm
  have h5 : InClass ck ν (Fd.Winf 0).kernel := (h4 _ G hK hG).1.2.1
  obtain ⟨cf, Cf, h6, h7⟩ := hfl ck ν h1 h2 h3
  obtain ⟨p1, -, -, -, -, p6⟩ := h7 _ h5
  exact ⟨cf, Cf, h6, h5.isSymm, hH _ hK, p1, p6⟩

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Image.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Covariant.Stmt) →
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.M2.CritField.Stmt N ε K := by
  intro N ε K _ hkm _ hfs hfl hsu q hq Fd
  obtain ⟨cf, Cf, hcf, hsy, hH, hI, hVI⟩ := flat_input hkm hfs hfl hq Fd
  obtain ⟨c₁, h⟩ := exists_SUFacts hsu K.two_le_N
  obtain ⟨D⟩ := Lib.Critical.exists_jetC K h
  have hCG : 0 < max Cf 1 := lt_max_of_lt_right one_pos
  have hG : 0 ≤ max Cf 1 * Lib.Misc.S cf := mul_nonneg hCG.le (Lib.Misc.S_nonneg cf)
  obtain ⟨c₀, h1, h2, h3⟩ := exists_rad K (Fd.Winf 0).toLocalTerms D hG (inv_pos.2 hCG)
  refine ⟨c₀, h1, h2, fun r hr hrc => ?_⟩
  obtain ⟨ρB, hrad⟩ := h3 r hr hrc
  refine ⟨ρB / 4, by linarith [hrad.ρB_pos], fun r' hr0 hrs => ?_⟩
  have h4 : 4 * r' ≤ ρB := by linarith
  have PZ0 := Pack.mk (flat_Z (D := D) hH hsy hcf hI) (Lib.Critical.latZ_rows K.b (Lib.Misc.K_b_pos K)) hcf hCG.le (inv_pos.2 hCG) hrad
    (Lib.Critical.phiOf_Z (Fd.Winf 0) D)
  have PT0 := fun (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc) =>
    Pack.mk (flat_T (D := D) (W0 := Fd.Winf 0) hVI hL) (Lib.Critical.latT_rows K.b Lc Lf hL) hcf hCG.le (inv_pos.2 hCG) hrad
      (Lib.Critical.phiOf_T (Fd.Winf 0) D hL)
  refine ⟨(max Cf 1)⁻¹ / 2, half_pos (inv_pos.2 hCG), fun V hV => body_Z PZ0 hr0.le h4 V hV,
    fun Ustar hU V₀ hV e α j => slices_Z PZ0 hr0.le h4 Ustar hU V₀ hV e α j, fun Lc Lf hL =>
    ⟨fun V hV => body_T (PT0 Lc Lf hL) hr0.le h4 V hV,
      fun Ustar hU V₀ hV e α j => slices_T (PT0 Lc Lf hL) hr0.le h4 Ustar hU V₀ hV e α j⟩,
    smooth_Z PZ0 h4, Lib.Critical.lRate K (Fd.Winf 0).toLocalTerms D (max Cf 1 * Lib.Misc.S cf), 4 * (max Cf 1 * Lib.Misc.S cf) + 1,
    (Lib.Critical.lRate_spec K _ D hG).1, by linarith, fun V hV U C' hC p p' => decay_Z PZ0 hr0.le h4 V hV U C' hC p p',
    fun Lc Lf hL V hV U hU p p' => decay_T (PT0 Lc Lf hL) hr0.le h4 V hV U hU p p'⟩

end YMFlow.M2.Proofs.CritField
