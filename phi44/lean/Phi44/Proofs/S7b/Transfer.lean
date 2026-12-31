module

public import Phi44.Proofs.S7b.Transfer.Existence
import Phi44.Proofs.S7b.Transfer.Diagonal
import Phi44.Proofs.S7b.Transfer.Maximum
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The transfer matrix for a sum of one-site energies is diagonal.
Its diagonal bounds give the spin-link estimate at paper lines 3861 and 3928. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

open TransferRegularity

/-- The diagonal transfer equations give the interval `[0, s/c]` on site
and the value zero between distinct sites. -/
public theorem transferMatrixOneSitePotential_of (_h1 : Phi44.TransferMatrix.ExistsUnique.Stmt)
    (_h2 : Phi44.HSInverse.ExistsUnique.Stmt) (_h3 : Phi44.HSInverse.OfClassical.Stmt)
    (h4 : Phi44.GibbsLaw.ExpMoments.Stmt) : Phi44.TransferMatrix.OneSitePotential.Stmt := by
  intro X _ _ V c s hc hs hW hH
  let W : (X → ℝ) → ℝ := fun z => ∑ x, V x (z x)
  obtain ⟨hD, hP, _⟩ := h4 X W c hc (hW.contDiff.of_le (by simp)) hH
  let := hP
  refine ⟨hD, ?_⟩
  intro J hJ
  have hb (i j : X) (z : X → ℝ) :
      0 ≤ J z i j ∧ J z i j ≤ (if i = j then s else 0) / c := by
    let a (t : X → ℝ) := sitePartial i (sitePartial i W) t
    let u (t : X → ℝ) := J t i j
    let d := if i = j then s else 0
    have hu := hJ.contDiff i j
    have huL := hJ.memLp i j
    have ha := (contDiff_sitePartial i (contDiff_sitePartial i hW.contDiff)).continuous
    have hac : ∀ t, c ≤ a t := fun t => hessianGE_diagonal hH t i
    have hd : 0 ≤ d := by
      change 0 ≤ (if i = j then s else 0)
      split
      · exact hs
      · exact le_rfl
    have hEquation (t : X → ℝ) : scalarGenerator W u t + a t * u t = d := by
      have he := hJ.equation j t (fun _ => i)
      change scalarGenerator W u t +
        ∑ k : Fin 1, ∑ x, sitePartial i (sitePartial x W) t *
          J t (Function.update (fun _ : Fin 1 => i) k x 0) j =
            (s • (1 : Matrix X X ℝ)) i j at he
      rw [Fin.sum_univ_one] at he
      rw [Finset.sum_eq_single i (fun x _ hx => by
        rw [sitePotential_mixed_zero V hW.contDiff i x hx.symm t, zero_mul])
        (fun hn => (hn (Finset.mem_univ _)).elim)] at he
      simpa [a, u, d, Matrix.one_apply] using he
    have hl := scalar_subsolution_nonpos hD hW.contDiff ha hc hac hu.neg huL.neg
      (fun t => by
        rw [scalarGenerator_neg W u t]
        change -scalarGenerator W u t + a t * -u t ≤ 0
        linarith only [hEquation t, hd])
    have hd' : 0 ≤ d / c := div_nonneg hd hc.le
    have hr := scalar_subsolution_nonpos hD hW.contDiff ha hc hac
      (hu.sub (contDiff_const (c := d / c))) (huL.sub (memLp_const (d / c)))
      (fun t => by
        rw [scalarGenerator_sub_const W u (d / c) t]
        have hdc : c * (d / c) = d := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
        have hmul := mul_le_mul_of_nonneg_right (hac t) hd'
        change scalarGenerator W u t + a t * (u t - d / c) ≤ 0
        linarith only [hEquation t, hdc, hmul])
    exact ⟨neg_nonpos.mp (hl z), sub_nonpos.mp (hr z)⟩
  exact ⟨fun z i => by simpa only [ite_true] using hb i i z,
    fun z i j hij => (by simpa only [hij, ite_false, zero_div] using (hb i j z).2 :
      J z i j ≤ 0).antisymm (hb i j z).1⟩

end Phi44.Proofs
