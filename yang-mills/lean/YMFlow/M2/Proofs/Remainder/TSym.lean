module

public import YMFlow.M2.Proofs.Remainder.Diff
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc32
public import YMFlow.Lib.Misc.PJ3
public import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor09
import YMFlow.Lib.Torus.Torus08

/-!
# The sum of the differences of the terms of `𝓡_m` is invariant under the symmetries of `ℤ⁴`

A symmetry `Θ` is a point symmetry `τ` after the translation by `z` (`sym_pull_eq`). The sum splits
into the three blocks (all three absolutely summable, `summable_rem`, also at the pulled fields, which
differ at finitely many links since the link map of `Θ` is injective):
* the block `β W̃` is `β` times the differences of the normalized family, invariant by `diff_symPull`;
* the blocks `-β^{1-h} W_h` are invariant by the symmetry of the local actions (`LocalAction.symm`);
* the E-block is permuted: the term `(σ, X, e₀, y)` at `V^Θ` is the term `(τσ, X, e₀, y + (τσ)⁻¹z)` at `V`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem finDiff_symPull (Θ : Sym ℤ) {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    FinDiff (Θ.pull U) (Θ.pull V) := by
  refine (hUV.preimage (Lib.Taylor.lkS_injective Θ).injOn).subset fun e he => ?_
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at he ⊢
  intro h
  apply he
  simp only [Sym.pull, Lib.Taylor.lkS] at h ⊢
  rw [h]

/-- The shift `y ↦ y + (ρ⁻¹) z` of the anchors of the E-block. -/
def eShear (F : Flow K) (m : ℕ) (z : Pt ℤ) : Lib.Misc.EIdx F m ≃ Lib.Misc.EIdx F m where
  toFun i := (i.1, (i.2.1, i.2.2 + Lib.LatticeSym.ap (inversePointSym i.1.1) z))
  invFun i := (i.1, (i.2.1, i.2.2 - Lib.LatticeSym.ap (inversePointSym i.1.1) z))
  left_inv i := by simp
  right_inv i := by simp

/-- The permutation of the E-block by a symmetry. -/
def eSymEquiv (F : Flow K) (m : ℕ) (Θ : Sym ℤ) : Lib.Misc.EIdx F m ≃ Lib.Misc.EIdx F m :=
  (Equiv.prodCongr (Equiv.prodCongr (Lib.OneStep.lmulEquiv (Lib.Misc.ptOf Θ)) (Equiv.refl _))
    (Equiv.refl _)).trans (eShear F m Θ.shift)

theorem translate_comp_phiL {L : ℕ+} (w : Pt ℤ) (W : Field ℤ (SU N)) (e₀ : Link (Torus L))
    (y : Pt ℤ) : (translate w W) ∘ Lib.Misc.phiL e₀ y = W ∘ Lib.Misc.phiL e₀ (y + w) := by
  funext e
  simp only [Function.comp_apply, translate, Lib.Misc.phiL, add_assoc]

theorem eG_symPull (F : Flow K) (m : ℕ) (hm : F.Def m) (Θ : Sym ℤ) (i : Lib.Misc.EIdx F m)
    (V : Field ℤ (SU N)) : Lib.Misc.eG F m hm i (Θ.pull V) = Lib.Misc.eG F m hm (eSymEquiv F m Θ i) V := by
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := i
  set τ := Lib.Misc.ptOf Θ
  set ρ := Lib.LatticeSym.mulPS τ σ
  have h1 : (σ.toSym : Sym ℤ).pull (Θ.pull V) =
      translate (Lib.LatticeSym.ap (inversePointSym ρ) Θ.shift) ((ρ.toSym : Sym ℤ).pull V) := by
    rw [Lib.Misc.sym_pull_eq Θ V, ← Lib.LatticeSym.pull_mul, ← Lib.Torus.translate_pull, Lib.LatticeSym.ap_inv_ap]
  show Lib.Misc.eCoef F m ((σ, X), e₀, y) * (F.adm m hm).E X.1 (((σ.toSym : Sym ℤ).pull (Θ.pull V)) ∘
      Lib.Misc.phiL e₀ y) = Lib.Misc.eCoef F m ((ρ, X), e₀, y + Lib.LatticeSym.ap (inversePointSym ρ) Θ.shift) *
      (F.adm m hm).E X.1 (((ρ.toSym : Sym ℤ).pull V) ∘
        Lib.Misc.phiL e₀ (y + Lib.LatticeSym.ap (inversePointSym ρ) Θ.shift))
  rw [h1, translate_comp_phiL]
  rfl

theorem eBlock_symm (F : Flow K) (m : ℕ) (hm : F.Def m) (Θ : Sym ℤ) (U V : Field ℤ (SU N)) :
    ∑' i, (Lib.Misc.eG F m hm i (Θ.pull V) - Lib.Misc.eG F m hm i (Θ.pull U)) =
      ∑' i, (Lib.Misc.eG F m hm i V - Lib.Misc.eG F m hm i U) := by
  simp only [eG_symPull]
  exact (eSymEquiv F m Θ).tsum_eq (fun i => Lib.Misc.eG F m hm i V - Lib.Misc.eG F m hm i U)

theorem wterm_pull (F : Flow K) (m : ℕ) (hm : F.Def m) (τ : PointSym) (Y : Finset (Link ℤ))
    (V : Field ℤ (SU N)) :
    (wLT F m hm).a Y ((τ.toSym : Sym ℤ).pull V) = (wLT F m hm).a (τ.imageSet Y) V := by
  rw [wLT_a]
  cases m with
  | zero => exact Lib.OneStep.normalize_pull _ τ Y V
  | succ m => exact Lib.OneStep.normalize_pull _ τ Y V

theorem remG_inl_diff (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (U V : Field ℤ (SU N)) :
    ∑' t, (remG F m hm q W (Sum.inl t) V - remG F m hm q W (Sum.inl t) U) =
      F.βs m * (wLT F m hm).diff U V := by
  unfold LocalTerms.diff
  rw [wLT_a, ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [mul_sub]
  rfl

theorem remG_inr_inl (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : Lib.Misc.EIdx F m) :
    remG F m hm q W (Sum.inr (Sum.inl i)) = Lib.Misc.eG F m hm i := rfl

theorem remG_inr_inr_diff (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (h : Fin (q + 1)) (U V : Field ℤ (SU N)) :
    ∑' t, (remG F m hm q W (Sum.inr (Sum.inr (h, t))) V -
      remG F m hm q W (Sum.inr (Sum.inr (h, t))) U) =
      -(F.βs m ^ ((1 : ℝ) - h)) * (W h).diff U V := by
  unfold LocalTerms.diff
  rw [← tsum_mul_left]
  refine tsum_congr fun t => ?_
  show -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate t.1 V)) -
    -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate t.1 U)) = _
  ring

/-- The sum of the differences, block by block. -/
theorem rem_diff_eq (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    ∑' i, (remG F m hm q W i V - remG F m hm q W i U) =
      F.βs m * (wLT F m hm).diff U V + ∑' i, (Lib.Misc.eG F m hm i V - Lib.Misc.eG F m hm i U) +
        ∑ h : Fin (q + 1), -(F.βs m ^ ((1 : ℝ) - h)) * (W h).diff U V := by
  have hs := summable_rem F m hm q W hUV
  have h1 : Summable fun t =>
      remG F m hm q W (Sum.inl t) V - remG F m hm q W (Sum.inl t) U :=
    hs.comp_injective Sum.inl_injective
  have h2 : Summable fun i =>
      remG F m hm q W (Sum.inr i) V - remG F m hm q W (Sum.inr i) U :=
    hs.comp_injective Sum.inr_injective
  have h3 : Summable fun i =>
      remG F m hm q W (Sum.inr (Sum.inl i)) V - remG F m hm q W (Sum.inr (Sum.inl i)) U :=
    h2.comp_injective Sum.inl_injective
  have h4 : Summable fun p =>
      remG F m hm q W (Sum.inr (Sum.inr p)) V - remG F m hm q W (Sum.inr (Sum.inr p)) U :=
    h2.comp_injective Sum.inr_injective
  rw [Summable.tsum_sum (f := fun i => remG F m hm q W i V - remG F m hm q W i U) h1 h2,
    Summable.tsum_sum (f := fun i => remG F m hm q W (Sum.inr i) V - remG F m hm q W (Sum.inr i) U)
      h3 h4, h4.tsum_prod, remG_inl_diff]
  simp only [remG_inr_inl, remG_inr_inr_diff, tsum_fintype]
  rw [add_assoc]

theorem rem_symm (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (Θ : Sym ℤ) {U V : Field ℤ (SU N)}
    (hUV : FinDiff U V) :
    ∑' i, (remG F m hm q W i (Θ.pull V) - remG F m hm q W i (Θ.pull U)) =
      ∑' i, (remG F m hm q W i V - remG F m hm q W i U) := by
  rw [rem_diff_eq F m hm q W (finDiff_symPull Θ hUV), rem_diff_eq F m hm q W hUV,
    Lib.Misc.diff_symPull (wLT F m hm) (wterm_pull F m hm) Θ U V, eBlock_symm]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [(W h).symm Θ U V hUV]

/-- **The terms** of x.remainder. -/
theorem terms : M2.Remainder.Terms N ε K := by
  intro q c' Cj' F m hm W
  refine ⟨remG F m hm q W, remTerm_eq F m hm q W, remG_gauge F m hm q W,
    fun i => ⟨remZ F m q i, remG_dep F m hm q W i, remG_ck F m hm q W i⟩,
    fun U V hUV => summable_rem F m hm q W hUV, fun Θ U V hUV => rem_symm F m hm q W Θ hUV⟩

end YMFlow.M2.Proofs.Remainder
