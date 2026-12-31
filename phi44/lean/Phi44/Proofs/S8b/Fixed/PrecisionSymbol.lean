module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.S8a.Symbols.Regularized
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The inverse covariance symbol extends smoothly across zero mass
at a fixed level. The central alias is cleared before differentiating
(paper lines 667–671 and 2424–2428). -/

open Finset Set
open scoped ContDiff

namespace Phi44.Proofs.Fixed

private theorem factor_smooth (s : ℕ) [NeZero s] (hs : Odd s) :
    ContDiff ℝ ∞ (aliasFactor s) := by
  have he (x : ℝ) : aliasFactor s x = (s : ℝ)⁻¹ * ∑ u ∈ Finset.range s,
      Real.cos (((u : ℝ) - (((s : ℤ) - 1) / 2 : ℤ)) * x) := by
    have H := congrArg Complex.re (referenceChainCenteredFactor_ofReal s hs x)
    rw [referenceChainCenteredFactor] at H
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum,
      Complex.ofReal_re] at H
    rw [← H]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    rfl
  change ContDiff ℝ ∞ (fun x => aliasFactor s x)
  simp_rw [he]
  fun_prop

private theorem weight_smooth (s : ℕ) [NeZero s] (hs : Odd s) (k : Fin 4 → Fin s) :
    ContDiff ℝ ∞ (fun q => aliasF s q k) := by
  unfold aliasF
  exact contDiff_prod fun i _ =>
    (factor_smooth s hs).comp (by unfold aliasMomentum; fun_prop)

private theorem alias_smooth (s : ℕ) (k : Fin 4 → Fin s) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (Fin 4 → ℝ) => aliasA s p.1.1 p.1.2 p.2 k) := by
  have hΩ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (Fin 4 → ℝ) => omegaSymbol (aliasMomentum s p.2 k)) := by
    unfold omegaSymbol aliasMomentum
    fun_prop
  have hne (p : (ℝ × ℝ) × (Fin 4 → ℝ)) : 1 - omegaSymbol (aliasMomentum s p.2 k) / 64 ≠ 0 := by
    have hu : omegaSymbol (aliasMomentum s p.2 k) ≤ 16 := calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := sum_le_sum fun i _ =>
        by linarith only [Real.neg_one_le_cos (aliasMomentum s p.2 k i)]
      _ = _ := by norm_num
    intro he
    linarith only [hu, he]
  unfold aliasA
  exact (((contDiff_fst.comp contDiff_fst).mul contDiff_const).mul hΩ).div
    (contDiff_const.sub (hΩ.div_const 64)) hne |>.add (contDiff_snd.comp contDiff_fst)

/-- The regularized precision multiplier, including at the zero mode. -/
@[expose] public noncomputable def precisionSymbol (b m : ℕ) [NeZero b]
    (p : (ℝ × ℝ) × (Fin 4 → ℝ)) : ℝ :=
  aliasA (b ^ m) p.1.1 p.1.2 p.2 0 / refSymbolD b m p.1.1 p.1.2 p.2

/-- Smoothness in stiffness, mass, and momentum on the whole closed
reference domain, including at the central alias. -/
public theorem precisionSymbol_smooth {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    ContDiffAt ℝ ∞ (precisionSymbol b m) ((ν, t), q) := by
  let p := ((ν, t), q)
  let A (k : Fin 4 → Fin (b ^ m)) (p : (ℝ × ℝ) × (Fin 4 → ℝ)) :=
    aliasA (b ^ m) p.1.1 p.1.2 p.2 k
  let f (k : Fin 4 → Fin (b ^ m)) (p : (ℝ × ℝ) × (Fin 4 → ℝ)) := aliasF (b ^ m) p.2 k
  have hA k : ContDiffAt ℝ ∞ (A k) p := (alias_smooth _ _).contDiffAt
  have hf k : ContDiffAt ℝ ∞ (f k) p := ((weight_smooth _ ho.pow k).comp contDiff_snd).contDiffAt
  have hden (k : Fin 4 → Fin (b ^ m)) (hk : k ≠ 0) : 0 < A k p :=
    zero_lt_one.trans_le ((Symbols.signed_sq_ge_one (Symbols.signedIndex_nonzero ho.pow hk)).trans
      (Symbols.noncentral_alias_lower ho.pow hq hν ht hk))
  have hs : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × (Fin 4 → ℝ) => refSymbolD b m p.1.1 p.1.2 p.2) p := by
    unfold refSymbolD
    exact ((contDiffAt_const.mul (hA 0)).add ((hf 0).pow 2)).add
      (ContDiffAt.sum fun k hk => (((hf k).pow 2).mul (hA 0)).div (hA k)
        (hden k (ne_of_mem_erase hk)).ne')
  exact (hA 0).div hs (Symbols.clearedLower_pos.trans_le
    (Symbols.regularized_bounds m hb ho hν ht hq).2.2.1).ne'

public theorem precisionSymbol_inv {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) :
    (refSymbol b m ν t q)⁻¹ = precisionSymbol b m ((ν, t), q) := by
  have hA : 0 < aliasA (b ^ m) ν t q 0 := by
    rw [Symbols.aliasA_affine]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hν (Symbols.stiffness_nonneg ..)) ht
  rw [precisionSymbol, refSymbolD_eq b m ν t q hA.ne', div_mul_cancel_left₀ hA.ne']

end Phi44.Proofs.Fixed
