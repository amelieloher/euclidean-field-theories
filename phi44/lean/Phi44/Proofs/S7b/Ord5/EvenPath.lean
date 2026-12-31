module

public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.Parameter
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Interpolation
import Phi44.Proofs.S7b.Ord5.Algebra

/-!
# Comparing the two endpoints of the even path

For the fifth-order instance of (e.even), paper lines 1469–1477
and 1513, first vary the nonlinear interpolation parameter at the
two endpoints and then compare the contributions of the base energy.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Comparison along the even path. The estimate for the base difference
is integrated along the interpolation parameter, and the even increment
is compared with its Gaussian endpoint. -/
public theorem ordFive_even_path
    (hparam : JointCumulant.DerivParameter.Stmt) (hlin : JointCumulant.multilinear.Stmt)
    (hexp : GibbsLaw.ExpMoments.Stmt)
    (W D N E : (X → ℝ) → ℝ) (P : ℝ → ℝ → (X → ℝ) → ℝ)
    (hP : ∀ τ u z, P τ u z = W z + u * D z + τ * (N z + u * E z))
    (hsm : ∀ τ u, ContDiff ℝ ∞ (P τ u))
    (hdir : ∀ u, HasBoundedHigherDerivs (fun z => N z + u * E z))
    (hE : HasBoundedHigherDerivs E) (hN : HasBoundedHigherDerivs N)
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, HessianGE c (P τ u))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → (X → ℝ) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    (hzero : jointCumulant (gibbsLaw (P 0 1)) F = jointCumulant (gibbsLaw (P 0 0)) F)
    {Cb Ce : ℝ}
    (hbase : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |jointCumulant (gibbsLaw (P τ 1)) (Fin.cons N F) -
        jointCumulant (gibbsLaw (P τ 0)) (Fin.cons N F)| ≤ Cb)
    (herror : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |jointCumulant (gibbsLaw (P τ 1))
        (Fin.cons (fun z => N z + E z) (Fin.cons E F))| ≤ Ce) :
    |(-jointCumulant (gibbsLaw (P 1 1)) F + jointCumulant (gibbsLaw (P 1 0)) F) -
      jointCumulant (gibbsLaw (P 0 1)) (Fin.cons E F)| ≤ Cb + Ce := by
  let f (τ u : ℝ) := -jointCumulant (gibbsLaw (P τ u)) F
  let g (τ : ℝ) := jointCumulant (gibbsLaw (P τ 1)) (Fin.cons E F)
  let n (τ u : ℝ) := jointCumulant (gibbsLaw (P τ u)) (Fin.cons N F)
  let G (u : ℝ) (z : X → ℝ) := N z + u * E z
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hPu (τ u : ℝ) : P τ u = fun z => P 0 u z + τ * G u z := by
    funext z
    simp only [hP, zero_mul, add_zero, G]
  have hfd (τ u : ℝ) (ht : τ ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
      HasDerivAt (fun t => f t u)
        (jointCumulant (gibbsLaw (P τ u)) (Fin.cons (G u) F)) τ := by
    have H := ordFive_cumulant_parameter hparam (hsm 0 u) (hdir u)
      (ordFive_hasExpGrowth (hdir u)) hc (hPu τ u ▸ hco τ ht u hu) hl F hF
    change HasDerivAt (fun s => jointCumulant (gibbsLaw (fun x => P 0 u x + s * G u x)) F)
      (-jointCumulant (gibbsLaw (fun x => P 0 u x + τ * G u x)) (Fin.cons (G u) F)) τ at H
    simp_rw [← hPu] at H
    exact H.neg.congr_deriv (neg_neg _)
  have hg (τ : ℝ) (ht : τ ∈ Set.Icc 0 1) :
      HasDerivAt g (-jointCumulant (gibbsLaw (P τ 1)) (Fin.cons (G 1) (Fin.cons E F))) τ := by
    have hF' : ∀ i : Fin (l + 1), HasExpGrowth ((Fin.cons E F : Fin (l + 1) → (X → ℝ) → ℝ) i) :=
      Fin.cases (ordFive_hasExpGrowth hE) hF
    have H := ordFive_cumulant_parameter hparam (hsm 0 1) (hdir 1)
      (ordFive_hasExpGrowth (hdir 1)) hc (hPu τ 1 ▸ hco τ ht 1 I₁) (by omega) _ hF'
    change HasDerivAt (fun s => jointCumulant (gibbsLaw (fun x => P 0 1 x + s * G 1 x)) (Fin.cons E F))
      (-jointCumulant (gibbsLaw (fun x => P 0 1 x + τ * G 1 x)) (Fin.cons (G 1) (Fin.cons E F))) τ at H
    simp_rw [← hPu] at H
    exact H
  have hge (τ : ℝ) (ht : τ ∈ Set.Icc 0 1) : |g τ - g 0| ≤ Ce := by
    let j (v : ℝ) := g (v * τ)
    have hτ (v : ℝ) (hv : v ∈ Set.Icc 0 1) : v * τ ∈ Set.Icc 0 1 :=
      ⟨mul_nonneg hv.1 ht.1, (mul_le_of_le_one_left ht.1 hv.2).trans ht.2⟩
    have hj (v : ℝ) (hv : v ∈ Set.Icc 0 1) :
        HasDerivAt j (-jointCumulant (gibbsLaw (P (v * τ) 1))
          (Fin.cons (G 1) (Fin.cons E F)) * τ) v := by
      simpa only [one_mul, j, Function.comp_def, id_eq] using (hg _ (hτ v hv)).comp v ((hasDerivAt_id v).mul_const τ)
    have hErrNonneg := (abs_nonneg _).trans (herror 0 I₀)
    have hh := ordFive_interpolation hj fun v hv => by
      rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
      apply (mul_le_mul_of_nonneg_right ?_ ht.1).trans
        (mul_le_of_le_one_right hErrNonneg ht.2)
      simpa only [G, one_mul] using herror _ (hτ v hv)
    simpa only [j, one_mul, zero_mul] using hh
  have hsum (τ : ℝ) (ht : τ ∈ Set.Icc 0 1) :
      jointCumulant (gibbsLaw (P τ 1)) (Fin.cons (G 1) F) = g τ + n τ 1 := by
    obtain ⟨hD, _, hm⟩ := hexp X (P τ 1) c hc ((hsm τ 1).of_le (by simp)) (hco τ ht 1 I₁)
    have := hD.isProbabilityMeasure
    have h := ordFive_cumulant_cons_add hlin F E N 1
      (fun i => ordFive_memLp hm (hF i)) (ordFive_memLp hm (ordFive_hasExpGrowth hE))
      (ordFive_memLp hm (ordFive_hasExpGrowth hN))
    simpa only [G, one_mul, add_comm (E _) (N _), g, n] using h
  let H (τ : ℝ) := f τ 1 - f τ 0 - g 0 * τ
  have hH (τ : ℝ) (ht : τ ∈ Set.Icc 0 1) :
      HasDerivAt H (g τ + n τ 1 - n τ 0 - g 0) τ := by
    have h₁ := hfd τ 1 ht I₁
    have h₀ := hfd τ 0 ht I₀
    rw [hsum τ ht] at h₁
    have h₀' : HasDerivAt (fun t => f t 0) (n τ 0) τ := by
      simpa only [G, zero_mul, add_zero, n] using h₀
    simpa only [H, id_eq, mul_one] using
      (h₁.fun_sub h₀').fun_sub ((hasDerivAt_id τ).const_mul (g 0))
  have hb := ordFive_interpolation hH fun τ ht => by
    rw [show g τ + n τ 1 - n τ 0 - g 0 = (n τ 1 - n τ 0) + (g τ - g 0) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hbase τ ht) (hge τ ht))
  have h0 : H 0 = 0 := by simp only [H, f, hzero, sub_self, mul_zero]
  rw [h0, sub_zero] at hb
  simpa only [H, f, g, mul_one, sub_neg_eq_add] using hb

end Phi44.Proofs
