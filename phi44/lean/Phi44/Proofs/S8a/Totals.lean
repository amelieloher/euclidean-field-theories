module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.Foundations.S7.ReferenceSmooth
import Phi44.Proofs.S8a.Totals.Periodize
import Phi44.Proofs.S8a.Totals.Row
import Phi44.Proofs.S8a.Totals.Covariance
import Phi44.Proofs.S8a.Totals.Mixed
import Phi44.Proofs.S7.RefZ4Limit.Geometry

/-!
# The reference totals and second moments on the torus

Lemma 8.3, first paragraph (paper lines 1734–1740 and 1745–1758).
The lattice precision periodisation supplies its torus total at each mass
and the stiffness second moment up to an exponentially small error.
-/

open Filter Topology
open scoped Matrix ContDiff

namespace Phi44.Proofs

private theorem differentiable_stiffness {f : ℝ × ℝ → ℝ} {ν t : ℝ}
    (h : ContDiffAt ℝ ∞ f (ν, t)) :
    DifferentiableAt ℝ (fun u => f (u, t)) ν := by
  have hline : DifferentiableAt ℝ (fun u : ℝ => (u, t)) ν :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  exact (h.differentiableAt (by simp)).comp ν hline

/-- Lemma 8.3 on the torus, from the reference bounds and the lattice second moment. -/
public theorem referenceTotalsPartRef_of (h1 : Phi44.GaussianReference.Stmt)
    (h2 : Phi44.GaussianReference.alias.Stmt) (h3 : Phi44.ReferenceSymbols.Stmt)
    (h4 : Phi44.ReferenceTotals.onZ4.Stmt) (h5 : Phi44.GaussianReference.onZ4.Stmt)
    (h6 : Phi44.ReferenceZ4.limit.Stmt) (h7 : Phi44.ReferenceMatrices.contDiff.Stmt) :
    Phi44.ReferenceTotals.partRef.Stmt := by
  obtain ⟨c, hc, A, hA, H⟩ := h1
  obtain ⟨_, _, _, _, Hsym⟩ := h3
  obtain ⟨Ct, hCt, Ht⟩ := h4
  obtain ⟨k, hk, Cz, hCz, Hz⟩ := h5
  let B := Cz * (8 / k ^ 2) * ∑' z : Site, Real.exp (-(k / 4) * siteNorm z)
  let D := (A + 2 * A ^ 2 * (2 * (1 + (c / 4)⁻¹)) ^ 4) *
    ((8 / (c / 4) ^ 2) * (2 * (1 - Real.exp (-((c / 4) / 2)))⁻¹) ^ 4)
  have hB : 0 ≤ B := by
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => Real.exp_nonneg _)
  have hD : 0 ≤ D := by positivity
  refine ⟨k / 8, by positivity, 2 * A + Ct + B + D, by linarith, ?_⟩
  intro b _ hb ho N _ hN m ν hν t ht hir
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have htZ : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨hpos, hdiffInv, hdiffJ, _, _, hdec, hp, hcov, hrow, hmass, _⟩ :=
    (H b hb ho).1 N hN m ν hν t ht
  have hdiffCov (x y : TorusSite N) :
      DifferentiableAt ℝ (fun u => refCov b m N u t x y) ν := by
    exact differentiable_stiffness (((h7 b N m).1 x y).1.contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hνpos, ht.1⟩))
  have hdiffT (x y : TorusSite N) :=
    (hmass x y).differentiableAt
  have hprecision (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
      matrixTotal (refCov b m N ν u)⁻¹ = u * (1 + u * tau b m)⁻¹ := by
    have hl := (Ht b hb ho m ν hν u ⟨hu.1.le, hu.2⟩).2.2.1
    exact (Totals.matrixTotal_periodized_neg _ _ hl.summable
      (fun y => ((h6 b hb ho m ν hν).2.1 N hN u hu).2.1 0 y)).trans hl.tsum_eq
  have hmassTot := Totals.mass_total ht hprecision (hdiffT 0)
  have hquartic := Totals.quartic_total ht.1 hrow hmass hmassTot
  have hkernel (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (z : Site) :
      DifferentiableAt ℝ (fun r => refInvZ4 b m r t z) u ∧
        |refInvDerivNuZ4 b m u t z| ≤ Cz * Real.exp (-k * siteNorm z) := by
    have hz := Hz b hb ho m u hu t htZ
    refine ⟨hz.2.1 z, ?_⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hz.2.2.2.2.1 z))
  have hperiod (y : TorusSite N) := Totals.precision_nu_row_hasSum h6 hk hb ho hN m hν ht hkernel y
    (hdiffInv 0 y)
  obtain ⟨_, _, _, _, hNuSum, _, _, _, _, hNuMoment, _, _, _⟩ := Ht b hb ho m ν hν t htZ
  have hNuTot : matrixTotal (refInvDerivNu b m N ν t) = 0 :=
    (Totals.matrixTotal_periodized _ _ hNuSum.summable hperiod).trans hNuSum.tsum_eq
  have hMomentErr : |secondMoment (refInvDerivNu b m N ν t) -
      secondMomentZ4 (refInvDerivNuZ4 b m ν t)| ≤ B * Real.exp (-(k / 8) * N) :=
    Totals.secondMoment_periodized_le hk hCz.le _ _ (fun z => (hkernel ν hν z).2) hperiod
  have hprofile (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
      |condMean b 0 m N ν t x y| + |deriv (fun u => condMean b 0 m N u t x y) ν| ≤
        A * ((b : ℝ) ^ m)⁻¹ *
          Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m) := by
    have h := hp 0 (Nat.zero_le m) x y
    exact (le_add_of_nonneg_right (by positivity)).trans h
  have hmassDecay (y : TorusSite N) :
      |refInvDerivT b m N ν t 0 y| ≤ A * Real.exp (-c * torusDist 0 y) :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hdec 0 y)
  have hMixed := Totals.mass_moment_bounds m hc hA hνpos ht.1 (hdiffJ 0 (Nat.zero_le m))
    hprofile hmassDecay
  refine ⟨hpos, (fun x y => ⟨hdiffCov x y, hdiffInv x y, hdiffT x y⟩), hMixed.1,
    hprecision t ht, hmassTot, hNuTot, hquartic, ?_, ?_, hMixed.2.trans ?_⟩
  · intro x y
    have hsymbol (q : Fin 4 → ℝ) (hq : q ∈ momentumBox) :
        DifferentiableAt ℝ (fun u => refSymbol b m u t q) ν ∧
          |deriv (fun u => refSymbol b m u t q) ν| ≤ 2 * refSymbol b m ν t q := by
      have hh := (Hsym b hb ho m ν hν).1 t htZ q hq (Or.inl ht.1)
      refine ⟨differentiable_stiffness hh.1, ?_⟩
      have hs := (hh.2.2.1 1 (by simp)).2
      simpa only [iteratedDeriv_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using hs
    have hdiag : refCov b m N ν t x x ≤ A := by
      apply (le_abs_self _).trans
      have Hcov := hcov hir x x
      simpa [torusDist, cdist] using Hcov
    exact (Totals.cov_nu_le h2 hb ho hN m hν ht.1 hsymbol x y (hdiffCov x y)).trans
      ((mul_le_mul_of_nonneg_left hdiag (by norm_num)).trans (by linarith))
  · let d := (1 + t * tau b m)⁻¹
    let a := secondMoment (refInvDerivNu b m N ν t)
    let z := secondMomentZ4 (refInvDerivNuZ4 b m ν t)
    calc
      |a + 2 * d ^ 2| = |(a - z) + (z + 2 * d ^ 2)| := by congr 1; ring
      _ ≤ |a - z| + |z + 2 * d ^ 2| := abs_add_le ..
      _ ≤ B * Real.exp (-(k / 8) * N) + Ct * t ^ 2 := add_le_add hMomentErr hNuMoment
      _ ≤ (2 * A + Ct + B + D) * (t ^ 2 + Real.exp (-(k / 8) * N)) := by
        rw [mul_add, add_comm (B * Real.exp (-(k / 8) * N))]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hA, hB, hD]) (sq_nonneg t))
          (mul_le_mul_of_nonneg_right (by linarith only [hA, hCt, hD]) (Real.exp_nonneg _))
  · change D ≤ 2 * A + Ct + B + D
    linarith

end Phi44.Proofs
