module

public import Phi44Eps.Proofs.S8.Replica.Sums
public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S5.Sources.Decay

/-!
# Four sites

Paper `paper/phi44eps.tex`, lines 2399–2405. `E[φ₊(k) φ₋(l) φ₊(a) φ₋(b)] = G(k,a) G(l,b) - ½ V₂(k,l,a,b)`, where `V₂ ≥ 0` is the signed fourth cumulant (`mean_four`). Hence `𝒯(i) ≤ χ²` (`cluster_pair_le`),
and the right side of the flow equation for two points is a sum of such means (`insertionDeriv_two`). `hasSum_shear` is the change of variables `(z,a,b) ↦ (a - b, -b, z - b)` of the sum.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ReplicaWords

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

theorem mean_four (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (k l a c : Site) :
    mean (freeState g b J 0) [(true, k), (false, l), (true, a), (false, c)] =
      pairMoment (freeState g b J 0) k a * pairMoment (freeState g b J 0) l c - 1 / 2 * signedCumulant (freeState g b J 0) ![k, l, a, c] := by
  have hμ := hasExpMoments_free hgb hJ
  have hm := integral_free_spin hgb hJ
  rw [mean_eq hμ]
  set μ := freeState g b J 0
  have := hμ.1
  have h0 : moment μ [] = 1 := by simp [moment]
  have h1 (x : Site) : moment μ [x] = 0 := by simpa [moment] using hm x
  have h2 (x y : Site) : moment μ [y, x] = pairMoment μ x y := by simp [moment, pairMoment, mul_comm]
  have h4 : ∫ φ, ∏ i, φ ((![k, l, a, c] : Fin 4 → Site) i) ∂μ = moment μ [c, a, l, k] := by
    refine integral_congr_ae (.of_forall fun φ => ?_)
    simp only [Fin.prod_univ_four, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.cons_val]
    ring
  have h : signedCumulant μ ![k, l, a, c] = pairMoment μ k l * pairMoment μ a c + pairMoment μ k a * pairMoment μ l c + pairMoment μ k c * pairMoment μ l a -
      moment μ [c, a, l, k] := by
    rw [← h4]
    exact TwoCurrents.signedCumulant_four μ ![k, l, a, c] fun i => hm _
  have hr : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  rw [h]
  simp only [twoCopy, h0, h1, h2, sgn, div_eq_mul_inv (b := √2), ite_true, Bool.false_eq_true, ite_false]
  linear_combination (2 * moment μ [c, a, l, k] + 2 * pairMoment μ k a * pairMoment μ l c - 2 * pairMoment μ k l * pairMoment μ a c -
    2 * pairMoment μ k c * pairMoment μ l a) * ((√2)⁻¹ * (√2)⁻¹ + 1 / 2) * hr

theorem mean_four_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (k l a c : Site) :
    mean (freeState g b J 0) [(true, k), (false, l), (true, a), (false, c)] ≤ pairMoment (freeState g b J 0) k a * pairMoment (freeState g b J 0) l c := by
  rw [mean_four hgb hJ]
  linarith [FlowEquations.free_nonneg hgb hJ (ι := Fin 4) (by simp; decide) (by simp) ![k, l, a, c]]

/-- `𝒯(i) ≤ χ²` (line 2405). -/
theorem cluster_pair_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (i j : Site) :
    cluster (freeState g b J 0) [(true, i), (false, j)] ≤ (∑' z, twoPoint (freeState g b J 0) z) ^ 2 := by
  have h1 := hasSum_pairMoment hgb hJ hχ i
  have h2 := hasSum_pairMoment hgb hJ hχ j
  have h3 := h1.mul h2 (h1.summable.mul_of_nonneg h2.summable (fun k => Sources.pairMoment_freeState_nonneg hgb hJ k i) fun k => Sources.pairMoment_freeState_nonneg hgb hJ k j)
  rw [pow_two, ← h3.tsum_eq]
  obtain ⟨K, hK⟩ := exists_cluster_le hgb hJ hχ 2
  exact (hK _ (by simp) (by simp [wordSign, sgn])).1.tsum_le_tsum (fun p => mean_four_le hgb hJ p.1 p.2 i j) h3.summable

/-! ### The right side of the flow equation (the proofs are those of `Proofs/S7/Running/Sums.lean`) -/

private theorem pair_of_bijective (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {κ : Type} [Fintype κ] [DecidableEq κ] {e : Fin 2 → κ} (he : Function.Bijective e)
    (v : κ → Site) : signedCumulant (freeState g b J 0) v = pairMoment (freeState g b J 0) (v (e 0)) (v (e 1)) := by
  rw [← FlowEquations.signedCumulant_comp_equiv _ (Equiv.ofBijective e he), FlowEquations.free_pair hgb hJ]
  rfl

private theorem odd_two : ({B : Finset (Fin 2) | Odd #B} : Finset (Finset (Fin 2))) = {{0}, {1}} := by decide

private theorem insertionPairs_two (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x : Fin 2 → Site) (a c : Site) :
    insertionPairs (freeState g b J 0) x a c = pairMoment (freeState g b J 0) (x 0) a * pairMoment (freeState g b J 0) (x 1) c +
      pairMoment (freeState g b J 0) (x 1) a * pairMoment (freeState g b J 0) (x 0) c := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [insertionPairs, odd_two, sum_pair h01,
    pair_of_bijective hgb hJ (e := (![some ⟨0, by decide⟩, none] : Fin 2 → Option ({0} : Finset (Fin 2)))) (by decide),
    pair_of_bijective hgb hJ (e := (![some ⟨1, by decide⟩, none] : Fin 2 → Option (({0} : Finset (Fin 2))ᶜ : Finset (Fin 2)))) (by decide),
    pair_of_bijective hgb hJ (e := (![some ⟨1, by decide⟩, none] : Fin 2 → Option ({1} : Finset (Fin 2)))) (by decide),
    pair_of_bijective hgb hJ (e := (![some ⟨0, by decide⟩, none] : Fin 2 → Option (({1} : Finset (Fin 2))ᶜ : Finset (Fin 2)))) (by decide)]
  rfl

private theorem cumulant_four (μ : Measure Field) (x : Fin 2 → Site) (a c : Site) :
    signedCumulant μ (attachSite (attachSite x a) c) = signedCumulant μ ![x 0, x 1, a, c] := by
  have he : Function.Bijective (![some (some 0), some (some 1), some none, none] : Fin 4 → Option (Option (Fin 2))) := by decide
  rw [← FlowEquations.signedCumulant_comp_equiv μ (Equiv.ofBijective _ he)]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem cumulant_swap (μ : Measure Field) (k l a c : Site) : signedCumulant μ ![l, k, a, c] = signedCumulant μ ![k, l, a, c] := by
  rw [← FlowEquations.signedCumulant_comp_equiv μ (Equiv.swap (0 : Fin 4) 1)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- "`φ(i)φ(j) - φ̃(i)φ̃(j) = φ₊(i)φ₋(j) + φ₋(i)φ₊(j)`" (line 2401), for the right side of the flow equation for the points `0` and `z`. -/
theorem insertionDeriv_two (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (q : Site → ℝ) (z : Site) :
    insertionDeriv (fun a c => q (a - c)) (freeState g b J 0) ![0, z] = ∑' p : Site × Site, 1 / 2 * (q (p.1 - p.2) *
      (mean (freeState g b J 0) [(true, 0), (false, z), (true, p.1), (false, p.2)] + mean (freeState g b J 0) [(true, z), (false, 0), (true, p.1), (false, p.2)])) := by
  rw [insertionDeriv, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [mean_four hgb hJ, mean_four hgb hJ, insertionPairs_two hgb hJ, cumulant_four, cumulant_swap _ 0 z]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### The change of variables -/

private def shearLeft : Site × Site × Site ≃ Site × Site × Site where
  toFun t := (t.2.1 - t.2.2, -t.2.2, t.1 - t.2.2)
  invFun t := (t.2.2 - t.2.1, t.1 - t.2.1, -t.2.1)
  left_inv t := by ext <;> simp
  right_inv t := by ext <;> simp

private def shearRight : Site × Site × Site ≃ Site × Site × Site where
  toFun t := (t.2.1 - t.2.2, t.1 - t.2.2, -t.2.2)
  invFun t := (t.2.1 - t.2.2, t.1 - t.2.2, -t.2.2)
  left_inv t := by ext <;> simp
  right_inv t := by ext <;> simp

/-- For a translation invariant `H ≥ 0`: `½ ∑_{z,a,b} q(a-b) (H(0,z,a,b) + H(z,0,a,b)) = ∑_i q(i) ∑_{k,l} H(k,l,i,0)`. -/
theorem hasSum_shear {H : Site → Site → Site → Site → ℝ} (h0 : ∀ k l a c, 0 ≤ H k l a c) (ht : ∀ k l a c d, H (k - d) (l - d) (a - d) (c - d) = H k l a c)
    (hs : ∀ i, Summable fun p : Site × Site => H p.1 p.2 i 0) {K : ℝ} (hK : ∀ i, ∑' p : Site × Site, H p.1 p.2 i 0 ≤ K) {q : Site → ℝ} (hq : ∀ z, 0 ≤ q z) (hqs : Summable q) :
    Summable (fun i => q i * ∑' p : Site × Site, H p.1 p.2 i 0) ∧
    HasSum (fun t : Site × Site × Site => 1 / 2 * (q (t.2.1 - t.2.2) * (H 0 t.1 t.2.1 t.2.2 + H t.1 0 t.2.1 t.2.2))) (∑' i, q i * ∑' p : Site × Site, H p.1 p.2 i 0) := by
  have h1 : Summable (fun i => q i * ∑' p : Site × Site, H p.1 p.2 i 0) :=
    .of_nonneg_of_le (fun i => mul_nonneg (hq i) (tsum_nonneg fun _ => h0 _ _ _ _)) (fun i => mul_le_mul_of_nonneg_left (hK i) (hq i)) (hqs.mul_right K)
  let F : Site × Site × Site → ℝ := fun t => q t.1 * H t.2.1 t.2.2 t.1 0
  have hF : Summable F := (summable_prod_of_nonneg fun t => mul_nonneg (hq _) (h0 _ _ _ _)).2 ⟨fun i => (hs i).mul_left (q i), h1.congr fun i => tsum_mul_left.symm⟩
  have h2 : HasSum F (∑' i, q i * ∑' p : Site × Site, H p.1 p.2 i 0) := by
    have h3 : ∑' t, F t = ∑' i, q i * ∑' p : Site × Site, H p.1 p.2 i 0 := by
      rw [hF.tsum_prod]
      exact tsum_congr fun i => by simp only [F, tsum_mul_left]
    exact h3 ▸ hF.hasSum
  refine ⟨h1, ?_⟩
  have h4 := ((shearLeft.hasSum_iff.2 h2).add (shearRight.hasSum_iff.2 h2)).mul_left (1 / 2)
  rw [← two_mul, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul] at h4
  rw [one_div]
  refine h4.congr_fun fun t => ?_
  have e1 := ht 0 t.1 t.2.1 t.2.2 t.2.2
  have e2 := ht t.1 0 t.2.1 t.2.2 t.2.2
  rw [zero_sub, sub_self] at e1 e2
  simp only [Function.comp_apply, F, shearLeft, shearRight, Equiv.coe_fn_mk]
  rw [e1, e2, mul_add]

end Phi44Eps.Proofs.ReplicaWords
