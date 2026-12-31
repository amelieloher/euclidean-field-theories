module

public import Phi44.Defs.S7b.ModeShift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mixture and the conditional potential identities at the mode
(paper, lines 1412–1420). -/

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem derivative_at_mode {H : TorusField (b * n) → ℝ}
    (hH : Differentiable ℝ H) {p : TorusField n} {q : TorusField (b * n)}
    (hq : IsMode b H p q) (z : TorusField (b * n)) :
    fderiv ℝ H q z = -((blockAvg b n *ᵥ q - p) ⬝ᵥ (blockAvg b n *ᵥ z)) := by
  let L : TorusField (b * n) →L[ℝ] TorusField n := (blockAvg b n).mulVecLin.toContinuousLinearMap
  have hsq (y : TorusSite n) :
      HasFDerivAt (fun x => ((blockAvg b n *ᵥ x) y - p y) ^ 2)
        ((2 * ((blockAvg b n *ᵥ q) y - p y)) • (ContinuousLinearMap.proj y).comp L) q := by
    have hlin : HasFDerivAt (fun x => (blockAvg b n *ᵥ x) y - p y)
        ((ContinuousLinearMap.proj y).comp L) q :=
      (((ContinuousLinearMap.proj y).comp L).hasFDerivAt).sub_const (p y)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul] using hlin.pow 2
  have hsum := (HasFDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => hsq y).const_mul (1 / 2)
  have h := (hH q).hasFDerivAt.add hsum
  change HasFDerivAt (conditionalPotential b H p) _ q at h
  have hmin : IsLocalMin (conditionalPotential b H p) q := Filter.Eventually.of_forall hq
  have hz := DFunLike.congr_fun (h.fderiv.symm.trans hmin.fderiv_eq_zero) z
  simp only [_root_.add_apply, _root_.smul_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, _root_.zero_apply] at hz
  change fderiv ℝ H q z + (1 / 2) *
    (∑ y, (2 * ((blockAvg b n *ᵥ q) y - p y)) * (blockAvg b n *ᵥ z) y) = 0 at hz
  rw [Finset.mul_sum] at hz
  have hsum_eq :
      (∑ y, (1 / 2) * ((2 * ((blockAvg b n *ᵥ q) y - p y)) * (blockAvg b n *ᵥ z) y)) =
        (blockAvg b n *ᵥ q - p) ⬝ᵥ (blockAvg b n *ᵥ z) := by
    unfold dotProduct
    exact Finset.sum_congr rfl fun y _ => by rw [Pi.sub_apply]; ring
  rw [hsum_eq] at hz
  linarith only [hz]

private theorem hasFDerivAt_zero_of_even {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hH : DifferentiableAt ℝ H 0) (he : ∀ x, H (-x) = H x) :
    HasFDerivAt H (0 : E →L[ℝ] ℝ) 0 := by
  have hneg : HasFDerivAt H (-(fderiv ℝ H 0)) 0 := by
    have hbase : HasFDerivAt H (fderiv ℝ H 0) (-(0 : E)) := by simpa only [neg_zero] using hH.hasFDerivAt
    have hc := hbase.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
    simpa only [id_eq, neg_zero, Function.comp_def, he, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id] using hc
  have hd := DFunLike.congr_fun (hH.hasFDerivAt.fderiv.symm.trans hneg.fderiv)
  convert hH.hasFDerivAt using 1
  ext x
  have hx := hd x
  simp only [_root_.neg_apply] at hx
  simpa only [_root_.zero_apply] using (show fderiv ℝ H 0 x = 0 by linarith only [hx]).symm

public theorem modeShift_mixture (K : AdmConstants) (m : ℕ) (ε : ℝ)
    {H : TorusField (b * n) → ℝ} (hH : IsStepAdmissible K b m (b * n) ε H)
    {p : TorusField n} {q : TorusField (b * n)} (hq : IsMode b H p q)
    (s u : ℝ) (hs : |s| ≤ u) (hu : u ≤ 1) :
    IsMixture K b m (b * n) ε (shiftedEnergy H q s u) ∧ fderiv ℝ (shiftedEnergy H q s u) 0 = 0 := by
  classical
  have hdiff := hH.1.2.1.1.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have heven := hH.1.2.1.2.1
  let D := fderiv ℝ H q
  let f := (p - blockAvg b n *ᵥ q) ᵥ* blockAvg b n
  have hf (x : TorusField (b * n)) : f ⬝ᵥ x = D x := by
    dsimp only [f, D]
    rw [← Matrix.dotProduct_mulVec, derivative_at_mode hdiff hq, ← neg_sub, neg_dotProduct]
  let w : Fin 3 → ℝ := ![1 - u, (u + s) / 2, (u - s) / 2]
  let Gplus := fun x => H (q + x) - D x
  let Gminus := fun x => Gplus (-x)
  have hGminus (x : TorusField (b * n)) : Gminus x = H (q - x) + D x := by
    simp only [Gminus, Gplus, sub_eq_add_neg, map_neg, neg_neg]
  have hform : shiftedEnergy H q s u =
      fun x => (1 - u) * H x + (u + s) / 2 * Gplus x + (u - s) / 2 * Gminus x +
        u * (H 0 - H q) := by
    funext x
    simp only [shiftedEnergy, evenIncrement, oddIncrement, Gplus, hGminus, D]
    ring
  constructor
  · refine ⟨u * (H q - H 0), mem_convexHull_of_exists_fintype w ![H, Gplus, Gminus] ?_ ?_ ?_ ?_⟩
    · intro i
      have hh := abs_le.mp hs
      fin_cases i
      · exact sub_nonneg.mpr hu
      · change 0 ≤ (u + s) / 2
        linarith only [hh.1]
      · change 0 ≤ (u - s) / 2
        linarith only [hh.2]
    · rw [Fin.sum_univ_three]
      change (1 - u) + (u + s) / 2 + (u - s) / 2 = 1
      ring
    · intro i
      fin_cases i
      · change IsMixtureComponent K b m (b * n) ε H
        simpa only [add_zero, zero_dotProduct, sub_zero] using
          IsMixtureComponent.shifted H ε 0 0 le_rfl hH
      · change IsMixtureComponent K b m (b * n) ε Gplus
        have h : (fun x => H (x + q) - f ⬝ᵥ x) = Gplus :=
          funext fun x => by rw [hf, add_comm x q]
        rw [← h]
        exact IsMixtureComponent.shifted H ε q f le_rfl hH
      · change IsMixtureComponent K b m (b * n) ε Gminus
        have h : (fun x => H (x + -q) - (-f) ⬝ᵥ x) = Gminus := by
          funext x
          rw [hGminus, neg_dotProduct, hf, ← heven (x + -q)]
          simp only [neg_add, neg_neg, sub_eq_add_neg, add_comm]
        rw [← h]
        exact IsMixtureComponent.shifted H ε (-q) (-f) le_rfl hH
    · funext x
      rw [Fin.sum_univ_three, hform]
      change (1 - u) * H x + (u + s) / 2 * Gplus x + (u - s) / 2 * Gminus x =
        _ + u * (H q - H 0)
      ring
  · have hplus : HasFDerivAt Gplus (0 : TorusField (b * n) →L[ℝ] ℝ) 0 := by
      have hd : HasFDerivAt (fun x => H (q + x)) D 0 := by
        apply (hasFDerivAt_comp_add_left q).mpr
        simpa only [add_zero] using (hdiff q).hasFDerivAt
      have hG : (fun x => H (q + x)) - ⇑D = Gplus := by
        funext x
        rw [Pi.sub_apply]
      rw [← hG]
      simpa only [sub_self] using hd.sub D.hasFDerivAt
    have hminus : HasFDerivAt Gminus (0 : TorusField (b * n) →L[ℝ] ℝ) 0 := by
      have hbase : HasFDerivAt Gplus (0 : TorusField (b * n) →L[ℝ] ℝ) (-(0 : TorusField (b * n))) := by
        simpa only [neg_zero] using hplus
      simpa only [Gminus, Function.comp_def, id_eq, ContinuousLinearMap.zero_comp] using
        hbase.comp 0 (hasFDerivAt_id (0 : TorusField (b * n))).neg
    have hh := hasFDerivAt_zero_of_even (hdiff 0) heven
    rw [hform]
    simpa only [Pi.add_apply, smul_zero, zero_add] using
      ((((hh.const_mul (1 - u)).add (hplus.const_mul ((u + s) / 2))).add
        (hminus.const_mul ((u - s) / 2))).add_const (u * (H 0 - H q))).fderiv

public theorem modeShift_potential_plus {H : TorusField (b * n) → ℝ} (hH : Differentiable ℝ H)
    {p : TorusField n} {q : TorusField (b * n)} (hq : IsMode b H p q)
    (v : TorusField n) (z : TorusField (b * n)) :
    conditionalPotential b H (p + v) (q + z) =
      conditionalPotential b (shiftedEnergy H q 1 1) v z +
        (H q - H 0 + 1 / 2 * ∑ y, ((blockAvg b n *ᵥ q) y - p y) ^ 2 -
          (blockAvg b n *ᵥ q - p) ⬝ᵥ v) := by
  have hsq (a t v : TorusField n) :
      (1 / 2) * ∑ y, (a y + t y - v y) ^ 2 =
        (1 / 2) * (∑ y, (t y - v y) ^ 2) + (1 / 2) * (∑ y, a y ^ 2) +
          a ⬝ᵥ t - a ⬝ᵥ v := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdecomp : blockAvg b n *ᵥ (q + z) - (p + v) =
      (blockAvg b n *ᵥ q - p) + blockAvg b n *ᵥ z - v := by
    rw [Matrix.mulVec_add]
    abel
  simp only [conditionalPotential, shiftedEnergy, evenIncrement, oddIncrement, ← Pi.sub_apply]
  rw [hdecomp]
  simp only [Pi.sub_apply, Pi.add_apply]
  have hexpand := hsq (blockAvg b n *ᵥ q - p) (blockAvg b n *ᵥ z) v
  simp only [Pi.sub_apply] at hexpand
  rw [hexpand]
  simp only [derivative_at_mode hH hq]
  ring

public theorem modeShift_potential_minus {H : TorusField (b * n) → ℝ} (hH : Differentiable ℝ H)
    {p : TorusField n} {q : TorusField (b * n)} (hq : IsMode b H p q)
    (v : TorusField n) (z : TorusField (b * n)) :
    conditionalPotential b H (p - v) (q - z) =
      conditionalPotential b (shiftedEnergy H q (-1) 1) v z +
        (H q - H 0 + 1 / 2 * ∑ y, ((blockAvg b n *ᵥ q) y - p y) ^ 2 +
          (blockAvg b n *ᵥ q - p) ⬝ᵥ v) := by
  have h := modeShift_potential_plus hH hq (-v) (-z)
  have hsq (y : TorusSite n) :
      ((blockAvg b n *ᵥ (-z)) y - (-v) y) ^ 2 = ((blockAvg b n *ᵥ z) y - v y) ^ 2 := by
    rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply]
    ring
  have hshift : shiftedEnergy H q 1 1 (-z) = shiftedEnergy H q (-1) 1 z := by
    simp only [shiftedEnergy, evenIncrement, oddIncrement, sub_neg_eq_add, map_neg, ← sub_eq_add_neg]
    ring
  simpa only [← sub_eq_add_neg, conditionalPotential, hsq, hshift, dotProduct_neg, sub_neg_eq_add] using h

end Phi44.Proofs
