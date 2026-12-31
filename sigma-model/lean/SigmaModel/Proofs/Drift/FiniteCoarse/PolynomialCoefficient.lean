module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Coefficient estimates for bounded-degree polynomials, used at L2467 and L2482.
Restrict to the support of a monomial before estimating its coefficient. -/

public section

open Finset MvPolynomial

namespace SigmaModel.DriftFiniteCoarseAux

noncomputable section

/-- In a fixed finite dimension the evaluations control each linear functional
on the polynomials of bounded degree. -/
theorem polynomial_functional_bound {I : Type} [Finite I] [Fintype I]
    (q r : ℕ) (l : Module.Dual ℝ (restrictTotalDegree I ℝ q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : restrictTotalDegree I ℝ q) (B : ℝ), 0 ≤ B →
      (∀ x : I → ℝ, |(p : MvPolynomial I ℝ).eval x| ≤ B * (1+‖x‖)^r) →
      |l p| ≤ C*B := by
  classical
  let V := restrictTotalDegree I ℝ q
  let E (x : I → ℝ) : Module.Dual ℝ V :=
    (MvPolynomial.aeval x).toLinearMap.comp V.subtype
  let S := Submodule.span ℝ (Set.range E)
  have hS : S.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro p hp
    have hzero : ∀ x : I → ℝ, (p : MvPolynomial I ℝ).eval x = 0 := by
      intro x
      exact ((Submodule.mem_dualCoannihilator p).mp hp) (E x)
        (Submodule.subset_span ⟨x,rfl⟩)
    have he : (p : MvPolynomial I ℝ) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero]
      exact hzero x
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext he)
  have htop : S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), hS]
    simp
  have hl : l ∈ S := htop ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨x,rfl⟩
    refine ⟨(1+‖x‖)^r, by positivity, fun p B _ hB => ?_⟩
    exact (hB x).trans_eq (mul_comm ..)
  · exact ⟨0, le_rfl, by simp⟩
  · intro f g _ _ hf hg
    obtain ⟨C,hC,hf⟩ := hf
    obtain ⟨D,hD,hg⟩ := hg
    refine ⟨C+D, add_nonneg hC hD, fun p B hB hp => ?_⟩
    exact (abs_add_le _ _).trans ((add_le_add (hf p B hB hp) (hg p B hB hp)).trans_eq
      (by ring))
  · intro c f _ hf
    obtain ⟨C,hC,hf⟩ := hf
    refine ⟨|c| * C, by positivity, fun p B hB hp => ?_⟩
    change |c * f p| ≤ |c| * C * B
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf p B hB hp) (abs_nonneg _)

private theorem fixed_dimension_coefficient_bound (k q r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial (Fin k) ℝ, p.totalDegree ≤ q →
      ∀ B : ℝ, 0 ≤ B →
      (∀ x : Fin k → ℝ, |p.eval x| ≤ B * (1+‖x‖)^r) →
      ∀ w, |p.coeff w| ≤ C*B := by
  classical
  let V := restrictTotalDegree (Fin k) ℝ q
  let W := {w : Fin k →₀ ℕ // ∀ i, w i ≤ q}
  let emb : W → (Fin k → Fin (q+1)) := fun w i => ⟨w.val i, Nat.lt_succ_of_le (w.prop i)⟩
  have hinj : Function.Injective emb := by
    intro w v h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  let : Fintype W := Fintype.ofInjective emb hinj
  have h (w : W) := polynomial_functional_bound q r
    ((lcoeff ℝ w.val).comp V.subtype)
  choose C hC hB using h
  refine ⟨∑ w, C w, sum_nonneg fun w _ => hC w, fun p hp B hBn hb w => ?_⟩
  by_cases hw : ∀ i, w i ≤ q
  · let j : W := ⟨w, hw⟩
    let v : V := ⟨p, (mem_restrictTotalDegree _ _ p).mpr hp⟩
    exact (hB j v B hBn hb).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (fun w _ => hC w) (mem_univ j)) hBn)
  · have hz : p.coeff w = 0 := by
      by_contra hne
      have hm := restrictTotalDegree_le_restrictDegree (Fin k) ℝ q
        ((mem_restrictTotalDegree _ _ p).mpr hp)
      exact hw ((mem_restrictDegree _ p q).mp hm w (mem_support_iff.mpr hne))
    rw [hz, abs_zero]
    exact mul_nonneg (sum_nonneg fun i _ => hC i) hBn

private def zeroExtend {I J : Type} (f : J → I) (hf : Function.Injective f)
    (x : J → ℝ) : I → ℝ := by
  classical
  exact fun i => if hi : i ∈ Set.range f then
    x ((Equiv.ofInjective f hf).symm ⟨i,hi⟩) else 0

private theorem eval_killCompl {I J : Type} (f : J → I) (hf : Function.Injective f)
    (p : MvPolynomial I ℝ) (x : J → ℝ) :
    (p.killCompl hf).eval x =
      p.eval (zeroExtend f hf x) := by
  classical
  change MvPolynomial.aeval x (p.killCompl hf) = MvPolynomial.aeval _ p
  rw [killCompl, MvPolynomial.comp_aeval_apply]
  congr 1
  ext i
  simp only [aeval_X]
  unfold zeroExtend
  split_ifs with hi
  · simp
  · simp

theorem coefficient_bound_from_growth (q r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] (p : MvPolynomial I ℝ),
      p.totalDegree ≤ q → ∀ B : ℝ, 0 ≤ B →
      (∀ x : I → ℝ, |p.eval x| ≤ B * (1+‖x‖)^r) →
      ∀ w, |p.coeff w| ≤ C*B := by
  classical
  choose C hC hB using fun k : Fin (q+1) => fixed_dimension_coefficient_bound k.val q r
  refine ⟨∑ k, C k, sum_nonneg fun k _ => hC k, ?_⟩
  intro I _ p hp B hBn hb w
  by_cases hz : p.coeff w = 0
  · rw [hz, abs_zero]
    exact mul_nonneg (sum_nonneg fun i _ => hC i) hBn
  have hw : w ∈ p.support := mem_support_iff.mpr hz
  have hcard : w.support.card ≤ q := by
    refine le_trans ?_ ((le_totalDegree hw).trans hp)
    change w.support.card ≤ ∑ i ∈ w.support, w i
    calc
      w.support.card = ∑ _i ∈ w.support, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  let k : Fin (q+1) := ⟨w.support.card, Nat.lt_succ_of_le hcard⟩
  let e : w.support ≃ Fin k.val := (Fintype.equivFin w.support).trans
    (finCongr (Fintype.card_coe w.support))
  let f (i : Fin k.val) : I := (e.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hsub : (w.support : Set I) ⊆ Set.range f := by
    intro x hx
    exact ⟨e ⟨x,hx⟩, by simp [f]⟩
  let v := w.comapDomain f hf.injOn
  have hv : v.mapDomain f = w := w.mapDomain_comapDomain f hf hsub
  let p' := p.killCompl hf
  have hp' : p'.totalDegree ≤ q := by
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    have he : p'.coeff m = p.coeff (m.mapDomain f) := coeff_killCompl hf
    have hm' : m.mapDomain f ∈ p.support := by
      rw [mem_support_iff, ← he]
      exact mem_support_iff.mp hm
    have hb' := (le_totalDegree hm').trans hp
    rwa [Finsupp.sum_mapDomain_index_inj hf] at hb'
  have hc : ∀ x : Fin k.val → ℝ, |p'.eval x| ≤ B * (1+‖x‖)^r := by
    intro x
    rw [eval_killCompl f hf]
    let z := zeroExtend f hf x
    have hzn : ‖z‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      unfold z zeroExtend
      split_ifs
      · exact norm_le_pi_norm x _
      · simp
    exact (hb z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖) (add_le_add_right hzn 1) r) hBn)
  have hfinal := hB k p' hp' B hBn hc v
  rw [show p'.coeff v = p.coeff w by rw [coeff_killCompl hf, hv]] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (fun k _ => hC k) (mem_univ k)) hBn)

/-- A polynomial of bounded degree has at most polynomially many monomials
in the number of variables. -/
theorem support_card_bound {I : Type} [Fintype I] (p : MvPolynomial I ℝ) (q : ℕ)
    (hp : p.totalDegree ≤ q) :
    p.support.card ≤ (q+1)*(1+Fintype.card I)^q := by
  classical
  let J := (k : Fin (q+1)) × (Fin k.val → I)
  let f (j : J) : I →₀ ℕ := (List.ofFn j.2 : Multiset I).toFinsupp
  have hsub : p.support ⊆ univ.image f := by
    intro w hw
    let l := w.toMultiset.toList
    have hl : l.length ≤ q := by
      rw [show l.length = w.toMultiset.card by simp [l], Finsupp.card_toMultiset]
      exact (le_totalDegree hw).trans hp
    let k : Fin (q+1) := ⟨l.length, Nat.lt_succ_of_le hl⟩
    refine mem_image.mpr ⟨⟨k, fun i => l.get i⟩, mem_univ _, ?_⟩
    change (List.ofFn (fun i : Fin l.length => l.get i) : Multiset I).toFinsupp = w
    rw [List.ofFn_get]
    simp [l]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (q+1), (1+Fintype.card I)^q := by
      apply sum_le_sum
      intro k _
      exact (Nat.pow_le_pow_left (by omega : Fintype.card I ≤ 1+Fintype.card I) _).trans
        (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega))
    _ = _ := by simp

end

end SigmaModel.DriftFiniteCoarseAux
