module

public import YMFlow.M2.Proofs.CritCoeff.Lat.SolLoc
public import YMFlow.M2.Proofs.CritCoeff.Lat.Asm
public import YMFlow.M2.Proofs.CritCoeff.Lat.Fix
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical02
import YMFlow.Lib.Critical.Critical05
import YMFlow.Lib.Critical.Critical09
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart07

/-!
# The flat inverse

The lower bound of the second derivative at the flat field (`FlatLow`) gives its inverse `Γ` with exponential decay
(the resolvent at `0`), hence the data `FlatData`, `FlatW`, with constants which do not depend on the lattice.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

section Gen

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {𝔏 ι : Type} [Fintype ι]
  [DecidableEq 𝔏]

open Classical in
/-- Operators whose matrices are inverse to each other. -/
theorem comp_id_of_kmat (u : OrthonormalBasis ι ℝ V) {A B : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞}
    {a b : 𝔏 → 𝔏 → V →L[ℝ] V} {S S' : ℝ} (hA : Lib.Resolvent.Rep A a S) (hS : 0 ≤ S) (hB : Lib.Resolvent.Rep B b S')
    (h : ∀ p p'' : 𝔏 × ι, ∑' p', Lib.Critical.kmat u a p p' * Lib.Critical.kmat u b p' p'' = if p = p'' then 1 else 0) :
    B.comp A = ContinuousLinearMap.id ℝ _ := by
  have hc := hB.comp hA hS
  have e1 := hc.ent_eq
  have e2 : Lib.Resolvent.ent (B.comp A) = fun e e' => if e = e' then ContinuousLinearMap.id ℝ V else 0 := by
    funext e e''
    refine ContinuousLinearMap.coe_injective (u.toBasis.ext fun β => InnerProductSpace.ext_inner_right_basis u.toBasis fun α => ?_)
    rw [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
    have e3 : Lib.Resolvent.ent (B.comp A) e e'' (u β) = ∑' e', b e e' (a e' e'' (u β)) := hB.comp_sg_apply hA e e'' (u β)
    have hs : Summable fun e' => ‖b e e'‖ * ‖a e' e''‖ :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
        (ContinuousLinearMap.opNorm_nonneg _)) (fun e' => mul_le_mul_of_nonneg_left (hA.norm_ent_le e' e'')
        (ContinuousLinearMap.opNorm_nonneg _)) ((hB.summ e).mul_right S)
    have e4 := (Lib.Critical.kmat_mul u a b (e'', β) (e, α) hs).2
    rw [e3]
    refine e4.symm.trans ((h (e'', β) (e, α)).trans ?_)
    by_cases he : e = e''
    · subst he
      by_cases hα : β = α
      · subst hα; simp
      · rw [if_neg fun h => hα (congrArg Prod.snd h), if_pos rfl]
        exact (u.orthonormal.2 hα).symm
    · rw [if_neg fun h => he (congrArg Prod.fst h).symm, if_neg he]
      simp
  rw [← e1, e2] at hc
  exact hc.ext Lib.Resolvent.rep_id

/-- The operator valued kernel with given entries. -/
def kerOf (u : OrthonormalBasis ι ℝ V) (C : 𝔏 × ι → 𝔏 × ι → ℝ) (e e' : 𝔏) : V →L[ℝ] V :=
  ∑ β, ∑ α, C (e', β) (e, α) • (innerSL ℝ (u β)).smulRight (u α)

omit [CompleteSpace V] [DecidableEq 𝔏] in
theorem kmat_kerOf (u : OrthonormalBasis ι ℝ V) (C : 𝔏 × ι → 𝔏 × ι → ℝ) : Lib.Critical.kmat u (kerOf u C) = C := by
  classical
  funext p p'
  obtain ⟨e, β⟩ := p
  obtain ⟨e', α⟩ := p'
  unfold Lib.Critical.kmat kerOf
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, sum_inner, real_inner_smul_left, u.inner_eq_ite]
  simp

omit [CompleteSpace V] [DecidableEq 𝔏] in
theorem norm_kerOf_le (u : OrthonormalBasis ι ℝ V) {C : 𝔏 × ι → 𝔏 × ι → ℝ} {e e' : 𝔏} {b : ℝ}
    (h : ∀ β α, |C (e', β) (e, α)| ≤ b) : ‖kerOf u C e e'‖ ≤ (Fintype.card ι : ℝ) ^ 2 * b := by
  unfold kerOf
  have e0 : ∑ _β : ι, ∑ _α : ι, b = (Fintype.card ι : ℝ) ^ 2 * b := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]; ring
  rw [← e0]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun α _ => ?_))
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, u.norm_eq_one, u.norm_eq_one,
    mul_one, mul_one]
  exact h β α

end Gen

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

/-- The matrix of the second derivative at the flat field. -/
def H0 (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (L : Lib.Critical.Lat R Rc) (p p' : L.FL N) : ℝ :=
  Lib.Critical.kmat (Lib.Critical.bas (Lie N)) ((Lib.Critical.latFam K W D.KJ D.CQ L).hk 0) (L.fl p) (L.fl p')

/-- The lower bound at the flat field. -/
def FlatLow (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (L : Lib.Critical.Lat R Rc) (cM : ℝ) : Prop :=
  ∀ (s : Finset (L.FL N)) (x : L.FL N → ℝ),
    cM * ∑ p ∈ s, x p ^ 2 ≤ ∑ p ∈ s, ∑ q ∈ s, x p * H0 K W D L p q * x q

theorem hdata0 (L : Lib.Critical.Lat R Rc) {Sd : ℝ → ℝ} (hS : Lib.Critical.ExpRows L Sd) {cM : ℝ} (hcM : 0 < cM) (hlow : FlatLow K W D L cM) :
    Lib.Resolvent.HData ((YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N) (SdF N Sd) (H0 K W D L) (Lib.Critical.decM K W D.KJ D.CQ 2) (c / 4) cM (cUp K W D Sd (2 * cM)) where
  hd := (YMFlow.M2.Proofs.CritCoeff.Lat.pdFL L)
  hS := erows_FL L hS
  symm p p' := hk_symm L (Lib.Critical.zero_mem D L) _ _ _ _
  hM := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
  hν := by linarith [W.c_pos]
  dec p q := by
    have hT := Lib.Critical.latFam_good K W D L
    have hD := Lib.Critical.latFam_decay K W D L
    have h1 := (Lib.Critical.abs_kmat_le (Lib.Critical.bas (Lie N)) ((Lib.Critical.latFam K W D.KJ D.CQ L).hk 0) (L.fl p) (L.fl q)).trans
      (hT.norm_hk_le hD (Lib.Critical.zero_mem D L) (L.fl q).1 (L.fl p).1)
    have h2 := (hD.summable_beta hT 2 (L.fl q).1).1.le_tsum (L.fl p).1 fun e _ =>
      mul_nonneg (hT.beta_nonneg 2 _ _) (Real.exp_pos _).le
    have h3 := h2.trans (hD.summable_beta hT 2 (L.fl q).1).2
    rw [show 2 * (c / 4) = c / 2 by ring, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    have e : (YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N p q = L.dF (L.fl q).1 (L.fl p).1 := L.pd.symm _ _
    rw [e]; exact h3
  hc := hcM
  low := hlow
  up := le_max_left _ _
  hcc := le_trans (by linarith) (le_max_right _ _)

/-- The rate of the flat inverse. -/
def l0 (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (Sd : ℝ → ℝ) (cM : ℝ) : ℝ :=
  Lib.Resolvent.rrate (SdF N Sd) (Lib.Critical.decM K W D.KJ D.CQ 2) (c / 4) cM / 2

/-- The bound of the flat inverse. -/
def G0 (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (Sd : ℝ → ℝ) (cM : ℝ) : ℝ :=
  (Fintype.card (Lib.Critical.BIdx (Lie N)) : ℝ) ^ 2 * (4 / cM) * Sd (l0 K W D Sd cM)

/-- The form at the flat field, in terms of fields. -/
theorem flat_pos (L : Lib.Critical.Lat R Rc) {cM : ℝ} (hlow : FlatLow K W D L cM) (s : Finset L.Fr) (A : L.Fr → Lie N) :
    cM * ∑ e ∈ s, ‖A e‖ ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).hk 0 e' e (A e)) (A e') := by
  set u := Lib.Critical.bas (Lie N)
  set x : L.FL N → ℝ := fun p => inner ℝ (u (L.fl p).2) (A (L.fl p).1)
  set t : Finset (L.FL N) := (s ×ˢ Finset.univ).map (L.flE N).symm.toEmbedding
  have hsum : ∀ f : L.FL N → ℝ, ∑ p ∈ t, f p = ∑ e ∈ s, ∑ α, f ((L.flE N).symm (e, α)) := fun f => by
    rw [Finset.sum_map, Finset.sum_product]; rfl
  have hx : ∀ e α, x ((L.flE N).symm (e, α)) = inner ℝ (u α) (A e) := fun _ _ => rfl
  have hA : ∀ e, A e = ∑ α, inner ℝ (u α) (A e) • u α := fun e => (u.sum_repr' (A e)).symm
  have e1 : ∑ p ∈ t, x p ^ 2 = ∑ e ∈ s, ‖A e‖ ^ 2 := by
    rw [hsum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := u.sum_sq_norm_inner_right (A e)
    simp only [hx, Real.norm_eq_abs, sq_abs] at this ⊢
    exact this
  have e2 : ∑ p ∈ t, ∑ q ∈ t, x p * H0 K W D L p q * x q =
      ∑ e ∈ s, ∑ e' ∈ s, inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).hk 0 e' e (A e)) (A e') := by
    rw [hsum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [hx]
    conv_rhs => rw [hA e, hA e']
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun α _ => ?_
    have : H0 K W D L ((L.flE N).symm (e, α)) ((L.flE N).symm (e', α')) =
        inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).hk 0 e' e (u α)) (u α') := rfl
    rw [this]; ring
  have := hlow t x
  rwa [e1, e2] at this

/-- **The flat inverse.** -/
theorem exists_flat (L : Lib.Critical.Lat R Rc) {Sd : ℝ → ℝ} (hS : Lib.Critical.ExpRows L Sd) {cM : ℝ} (hcM : 0 < cM) (hlow : FlatLow K W D L cM) :
    ∃ Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N), FlatData K W D L (G0 K W D Sd cM) cM Γ ∧
      FlatW L (G0 K W D Sd cM) (l0 K W D Sd cM) Γ := by
  classical
  have hH := hdata0 L hS hcM hlow
  set H := H0 K W D L
  set l₁ := Lib.Resolvent.rrate (SdF N Sd) (Lib.Critical.decM K W D.KJ D.CQ 2) (c / 4) cM
  have hl₁ : 0 < l₁ := hH.rrate_pos
  have hl0 : l0 K W D Sd cM = l₁ / 2 := rfl
  obtain ⟨-, k1, -, -, -, k2⟩ := hH.res (z := 0) (by
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [hH.hcc])]; linarith)
  set Rz := Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR H) (0 : ℂ))
  set C : L.FL N → L.FL N → ℝ := fun p q => -(Rz p q).re
  have hCb : ∀ p q, |C p q| ≤ 4 / cM * Real.exp (-(l₁ * (YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N p q)) := fun p q => by
    simp only [C]; rw [abs_neg]; exact (Complex.abs_re_le_norm _).trans (k1 p q)
  have hz0 : ∀ p q, Lib.Resolvent.zH H 0 p q = ((-H p q : ℝ) : ℂ) := fun p q => by
    unfold Lib.Resolvent.zH; rw [ite_self, zero_sub, Complex.ofReal_neg]
  have hzr := Lib.Resolvent.rs_zH hH.rs 0
  have hC1 : ∀ p q, ∑' a, H p a * C a q = if p = q then 1 else 0 := fun p q => by
    have h1 := k2.right p q
    have hs : Summable fun a => Lib.Resolvent.zH H 0 p a * Rz a q := by
      obtain ⟨S, hR⟩ := k2.rs
      refine Summable.of_norm_bounded ((hzr.summ p).mul_right S) fun a => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (((hR.summ a).le_tsum q fun _ _ => norm_nonneg _).trans (hR.rows a)) (norm_nonneg _)
    have h2 := congrArg Complex.re h1
    rw [Complex.re_tsum hs] at h2
    refine (tsum_congr fun a => ?_).trans (h2.trans (by split_ifs <;> simp))
    rw [hz0, Complex.re_ofReal_mul]; simp only [C]; ring
  have hC2 : ∀ p q, ∑' a, C p a * H a q = if p = q then 1 else 0 := fun p q => by
    have h1 := k2.left p q
    have hs : Summable fun a => Rz p a * Lib.Resolvent.zH H 0 a q := by
      obtain ⟨S, hR⟩ := k2.rs
      have hb : ∀ a, ‖Lib.Resolvent.zH H 0 a q‖ ≤ ‖(0 : ℂ)‖ + Lib.Critical.decM K W D.KJ D.CQ 2 * SdF N Sd (2 * (c / 4)) := fun a =>
        ((hzr.summ a).le_tsum q fun _ _ => norm_nonneg _).trans (hzr.rows a)
      refine Summable.of_norm_bounded ((hR.summ p).mul_right (‖(0 : ℂ)‖ + Lib.Critical.decM K W D.KJ D.CQ 2 * SdF N Sd (2 * (c / 4)))) fun a => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb a) (norm_nonneg _)
    have h2 := congrArg Complex.re h1
    rw [Complex.re_tsum hs] at h2
    refine (tsum_congr fun a => ?_).trans (h2.trans (by split_ifs <;> simp))
    rw [hz0, Complex.re_mul_ofReal]; simp only [C]; ring
  set C' : L.Fr × Lib.Critical.BIdx (Lie N) → L.Fr × Lib.Critical.BIdx (Lie N) → ℝ := fun p q => C ((L.flE N).symm p) ((L.flE N).symm q)
  set γ := kerOf (Lib.Critical.bas (Lie N)) C'
  set n2 : ℝ := (Fintype.card (Lib.Critical.BIdx (Lie N)) : ℝ) ^ 2 * (4 / cM)
  have hn2 : 0 ≤ n2 := by positivity
  have hγ : ∀ e e', ‖γ e e'‖ ≤ n2 * Real.exp (-(l₁ * L.dF e e')) := fun e e' => by
    refine (norm_kerOf_le (Lib.Critical.bas (Lie N)) (b := 4 / cM * Real.exp (-(l₁ * L.dF e e'))) fun β α => ?_).trans
      (le_of_eq (by simp only [n2]; ring))
    rw [L.pdF.symm]; exact hCb _ _
  obtain ⟨s0, s1⟩ := hS (l₁ / 2) (by linarith)
  have hw : ∀ e e', ‖γ e e'‖ * Real.exp (l₁ / 2 * L.dF e e') ≤ n2 * Real.exp (-(l₁ / 2 * L.dF e e')) := fun e e' => by
    calc _ ≤ n2 * Real.exp (-(l₁ * L.dF e e')) * Real.exp (l₁ / 2 * L.dF e e') :=
          mul_le_mul_of_nonneg_right (hγ e e') (Real.exp_pos _).le
      _ = n2 * (Real.exp (-(l₁ * L.dF e e')) * Real.exp (l₁ / 2 * L.dF e e')) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hws : ∀ e, Summable fun e' => ‖γ e e'‖ * Real.exp (l₁ / 2 * L.dF e e') := fun e =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Real.exp_pos _).le) (hw e)
      ((s1 e).1.mul_left n2)
  have hG0 : G0 K W D Sd cM = n2 * Sd (l₁ / 2) := rfl
  have hwr : ∀ e, ∑' e', ‖γ e e'‖ * Real.exp (l₁ / 2 * L.dF e e') ≤ G0 K W D Sd cM := fun e => by
    refine ((hws e).tsum_le_tsum (hw e) ((s1 e).1.mul_left n2)).trans ?_
    rw [tsum_mul_left, hG0]; exact mul_le_mul_of_nonneg_left (s1 e).2 hn2
  have hle : ∀ e e', ‖γ e e'‖ ≤ ‖γ e e'‖ * Real.exp (l₁ / 2 * L.dF e e') := fun e e' =>
    le_mul_of_one_le_right (ContinuousLinearMap.opNorm_nonneg _)
      (Real.one_le_exp (mul_nonneg (by linarith) (L.pdF.nonneg _ _)))
  have hγs : ∀ e, Summable fun e' => ‖γ e e'‖ := fun e =>
    Summable.of_nonneg_of_le (fun _ => ContinuousLinearMap.opNorm_nonneg _) (hle e) (hws e)
  have hG : 0 ≤ G0 K W D Sd cM := by rw [hG0]; exact mul_nonneg hn2 s0
  have hRS : Lib.Resolvent.RowSum γ (G0 K W D Sd cM) := ⟨hG, hγs, fun e => ((hγs e).tsum_le_tsum (hle e) (hws e)).trans (hwr e)⟩
  have hrep := hRS.rep
  have hT := Lib.Critical.latFam_good K W D L
  have hHr := hT.rep_hk (Lib.Critical.latFam_decay K W D L) (Lib.Critical.zero_mem D L)
  have hM2 := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
  have hkm : Lib.Critical.kmat (Lib.Critical.bas (Lie N)) γ = C' := kmat_kerOf _ _
  have tr : ∀ f : L.Fr × Lib.Critical.BIdx (Lie N) → ℝ, ∑' p', f p' = ∑' a : L.FL N, f (L.fl a) := fun f => ((L.flE N).tsum_eq f).symm
  have hent : Lib.Resolvent.ent hRS.kop = γ := hrep.ent_eq
  refine ⟨hRS.kop, ⟨Lib.Critical.gradAt_zero, hG, hrep.norm_le' hG, ?_, ?_, flat_pos L hlow⟩, ⟨by rw [hl0]; linarith, ?_, ?_, ?_⟩⟩
  · refine comp_id_of_kmat (Lib.Critical.bas (Lie N)) hHr hM2 hrep fun p p'' => ?_
    rw [tr, hkm]
    refine (hC1 ((L.flE N).symm p) ((L.flE N).symm p'')).trans ?_
    by_cases hpp : p = p''
    · rw [if_pos hpp, if_pos (congrArg _ hpp)]
    · rw [if_neg hpp, if_neg fun h => hpp ((L.flE N).symm.injective h)]
  · refine comp_id_of_kmat (Lib.Critical.bas (Lie N)) hrep hG hHr fun p p'' => ?_
    rw [tr, hkm]
    refine (hC2 ((L.flE N).symm p) ((L.flE N).symm p'')).trans ?_
    by_cases hpp : p = p''
    · rw [if_pos hpp, if_pos (congrArg _ hpp)]
    · rw [if_neg hpp, if_neg fun h => hpp ((L.flE N).symm.injective h)]
  · intro y e; rw [hent]; exact hrep.apply y e
  · intro e; rw [hent]; exact hws e
  · intro e; rw [hent]; exact hwr e

/-- The second derivative of `Ψ` at the flat fields. -/
theorem lcH_flat (L : Lib.Critical.Lat R Rc) {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}
    (hΨ : L.PhiOf K W D.KJ D.CQ D.ρ Ψ) (p p' : L.FL N) : Lib.Critical.lcH L Ψ 1 1 p p' = H0 K W D L p p' := by
  have hz : (0 : L.ZP N) ∈ Metric.ball 0 D.ρ := Lib.Critical.zero_mem D L
  have hU : L.UZ (0 : L.ZP N) = 1 := by
    have h1 := Lib.Critical.UZ_jA (N := N) (L := L) 0
    rw [map_zero] at h1
    rw [h1]; funext g
    have : L.extF (⇑(0 : Lib.Critical.FE L.Fr (Lie N))) g = 0 := by
      by_cases hg : L.tree g
      · exact L.extF_tree _ hg
      · exact L.extF_free _ ⟨g, hg⟩
    unfold expField
    rw [this, Lib.SUChart.expSU_zero']; rfl
  have hV : (fun f : Link Rc => expSU ((0 : L.ZP N).2.2 f)) = 1 := funext fun f => Lib.SUChart.expSU_zero'
  have e := hΨ.iter2 hz p p'
  unfold H0
  rw [← e, hU, hV, Lib.Critical.lcH, dirDeriv]
  congr 2
  funext t
  have h3 := L.UZ_slcU ![(L.fl p).1, (L.fl p').1] ![Lib.Critical.bas (Lie N) p.1.2, Lib.Critical.bas (Lie N) p'.1.2] t 0 0
  have h4 : ((0, ((0 : Lib.Critical.FE L.Fr (Lie N)), (0 : lp (fun _ : Link Rc => Lie N) ∞))) : L.ZP N) = 0 := rfl
  rw [h4, hU] at h3
  rw [h3]
  simp only [Fin.sum_univ_two, zero_add]
  rfl

end YMFlow.M2.Proofs.CritCoeff
