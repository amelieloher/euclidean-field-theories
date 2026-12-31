module

public import Phi44.Proofs.S7b.Shift.Source
public import Phi44.Proofs.S7b.Shift.Resolvent

/-! Applying the transfer inverse bound to the fluctuation equation
(paper lines 1592–1594). -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {Y : Type}

/-- The fluctuation estimate in the (L^4) norm of the shifted conditional
law, given the Hessian envelope and the one-index inverse estimate. -/
theorem shift_transfer_fluctuation_lp (hclassical : HSInverse.OfClassical.Stmt)
    {W : TorusField N → ℝ} {Tadj : TorusSite N → Y → ℝ}
    {J : TorusField N → TorusSite N → Y → ℝ} (hJ : IsTransferMatrix W Tadj J)
    {c : ℝ} (hc : 0 < c) (hW : HasPolyHigherDerivs W) (hess : HessianGE c W)
    {r s ε V C : ℝ} (hr : 0 < r) (hs : r + r < s) (hε : 0 ≤ ε)
    (hV : 0 ≤ V) (hC : 0 ≤ C)
    (x y₀ : TorusSite N) (v g : TorusField N) (y : Y)
    (hv : ∀ i, ∑ j, sitePartial i (sitePartial j W) 0 * v j = Tadj i y)
    (hv' : ∀ j, |v j| ≤ V * shiftKernel (r + r) y₀ j)
    (hz : ∀ k : TorusSite N, MemLp (fun z => z k) 4 (gibbsLaw W))
    (hg : ∀ k : TorusSite N, lpNorm (fun z => z k) 4 (gibbsLaw W) ≤ g k)
    (hD : ∀ i j, AEStronglyMeasurable (fun z => sitePartial i (sitePartial j W) 0 -
      sitePartial i (sitePartial j W) z) (gibbsLaw W))
    (hdom : ∀ z i j, |sitePartial i (sitePartial j W) 0 - sitePartial i (sitePartial j W) z| ≤ ε *
      ∑ k, |z k| * ∑ a, shiftKernel s a k * shiftKernel s a i * shiftKernel s a j)
    (hinv : ∀ F U : TorusField N → (Fin 1 → TorusSite N) → ℝ,
      (∀ I, MemLp (fun z => F z I) 2 (gibbsLaw W)) →
      (∀ I, MemLp (fun z => F z I) 4 (gibbsLaw W)) →
      IsHSInverse W F U → ∀ I : Fin 1 → TorusSite N,
        eLpNorm (fun z => U z I) 4 (gibbsLaw W) ≤ ENNReal.ofReal C *
          ∑ I' : Fin 1 → TorusSite N, ENNReal.ofReal
            (Real.exp (-(r + r) * ∑ j, torusDist (I j) (I' j))) *
            eLpNorm (fun z => F z I') 4 (gibbsLaw W)) :
    MemLp (fun z => J z x y - v x) 4 (gibbsLaw W) ∧
      lpNorm (fun z => J z x y - v x) 4 (gibbsLaw W) ≤
        C * ε * V * coerciveExpMass r ^ 2 * coerciveExpMass (s - (r + r)) *
          ∑ k, g k * (shiftKernel r x k * shiftKernel r y₀ k) := by
  let D := fun z i j => sitePartial i (sitePartial j W) 0 - sitePartial i (sitePartial j W) z
  let F := fun z i => ∑ j, D z i j * v j
  let U := fun z i => J z i y - v i
  have hp : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hF (i) : MemLp (fun z => F z i) 4 (gibbsLaw W) :=
    (shift_fluctuation_datum hp hε hV y₀ v g hv' hz hg D hD hdom i).1
  let := (hclassical (TorusSite N) W c hc hW hess).1.isProbabilityMeasure
  have hF₂ (i) : MemLp (fun z => F z i) 2 (gibbsLaw W) :=
    (hF i).mono_exponent (by norm_num)
  have heq := shift_fluctuation_inverse hclassical hJ hc hW hess v y hv hF₂
  have hi := hinv (fun z I => F z (I 0)) (fun z I => U z (I 0))
    (fun I => hF₂ (I 0)) (fun I => hF (I 0)) heq
  have hm : MemLp (fun z => U z x) 4 (gibbsLaw W) := by
    rw [memLp_iff]
    apply (hi (fun _ => x)).trans_lt
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.sum_lt_top.mpr (fun I _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF (I 0)).eLpNorm_lt_top)
  exact ⟨hm, shift_fluctuation_bound hp hr hs hε hV hC x y₀ v g hv' hz hg D hD hdom
    (shift_inverse_norm_real hC F U hF hi x)⟩

end Phi44.Proofs
