module

public import Phi44Eps.Proofs.S17.Junction.Pairing
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S20.Kernels.Weight

/-!
# From the pairing to the cost

Paper `paper/phi44eps.tex`, lines 7371–7384. A general `u` is split into its part at the sites where `h` is large, for which the static growth of the cost is enough, and the positive and negative
parts at the other sites, for which `pairing_sq_le` is used.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Junction

variable {M : ObsModel}

private theorem sq_split_le {a b c A B C : ℝ} (ha : a ^ 2 ≤ A) (hb : b ^ 2 ≤ B) (hc : c ^ 2 ≤ C) : (a + b - c) ^ 2 ≤ 3 * (A + B + C) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c), ha, hb, hc]

/-- The pairing with a function of the form domain is bounded by the cost. -/
private theorem sq_le_of_costOf {R : ℝ} {h v : M.Fld} {B : ℝ} (hB : 0 ≤ B) (hT : M.costOf (.ofReal R) h v ≤ .ofReal B) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld}
    (hψ : M.HasGradient (.ofReal R) h ψ V) (hE : 0 < M.energy (.ofReal R) h V V) : (v ⬝ᵥ M.meanGrad (.ofReal R) ψ h) ^ 2 ≤ B * M.energy (.ofReal R) h V V := by
  have h1 : ENNReal.ofReal ((v ⬝ᵥ M.meanGrad (.ofReal R) ψ h) ^ 2 / M.energy (.ofReal R) h V V) ≤ M.costOf (.ofReal R) h v :=
    le_iSup_of_le ψ (le_iSup_of_le V (le_iSup_of_le hψ (le_iSup_of_le hE le_rfl)))
  exact (div_le_iff₀ hE).1 ((ENNReal.ofReal_le_ofReal_iff hB).1 (h1.trans hT))

/-- **The cost at `R`** (line 7383). `G` is the factor of the static growth from `Λ⁻²R` to `R`. -/
theorem cost_le_of_inputs {J : JunctionConstants} {T κ D S X L G : ℝ} (I : PairingInputs M J T κ D S X L) (hG : 0 ≤ G) (hΛ : 0 < J.Λ)
    (hgrow : ∀ h v : M.Fld, M.costOf (.ofReal (M.farLength J T κ)) h (M.smooth (M.farLength J T κ) *ᵥ v) ≤
      .ofReal (G * S * (M.farLength J T κ ^ (2 * M.α) * ∑ x, (1 + J.Λ⁻¹ * M.size (M.farLength J T κ) x h) * v x ^ 2))) :
    M.cost (M.farLength J T κ) ≤ .ofReal (1800 * D ^ 4 * ((M.farLength J T κ / M.length (.ofReal T) κ) ^ M.α * M.invMob (.ofReal T) κ) +
      (9 * G * J.Λ⁻¹ + 3145728 * D ^ 2 * L ^ 2 * X) * S) := by
  have hM := I.adm
  have hS := I.S_nonneg
  have hX := I.X_nonneg
  have hD := I.D_ge
  have hpa := I.one_le
  have hR0 : 0 < M.farLength J T κ := by linarith [I.two_le]
  have hpair := fun (h : M.Fld) {u : M.Fld} (h1 : 0 ≤ u) h2 {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (h3 : M.HasGradient _ h ψ V) => pairing_sq_le I h h1 h2 h3
  clear I
  set R := M.farLength J T κ
  set P := (R / M.length (.ofReal T) κ) ^ M.α * M.invMob (.ofReal T) κ
  set K := 300 * D ^ 4 * P + 524288 * D ^ 2 * L ^ 2 * X * S with hK
  have hK0 : 0 ≤ K := by positivity
  have hq : 0 < R ^ (2 * M.α) := Real.rpow_pos_of_pos hR0 _
  refine iSup_le fun h => iSup_le fun u => iSup_le fun _ => ENNReal.div_le_of_le_mul ?_
  have hς (x : TorusSite M.N) : 1 ≤ M.size R x h := one_le_obsSize hR0.le x h
  set W := M.sizeNormSq R h u with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => mul_nonneg (zero_le_one.trans (hς x)) (sq_nonneg _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine iSup_le fun ψ => iSup_le fun V => iSup_le fun hψ => iSup_le fun hE => ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hE]
  set E := M.energy (.ofReal R) h V V
  -- the three parts of `u`
  classical
  let big : M.Fld := fun x => if J.Λ / 2 < M.size R x h then u x else 0
  let pos : M.Fld := fun x => if J.Λ / 2 < M.size R x h then 0 else max (u x) 0
  let neg : M.Fld := fun x => if J.Λ / 2 < M.size R x h then 0 else max (-u x) 0
  have hu : u = big + pos - neg := by
    funext x
    simp only [big, pos, neg, Pi.add_apply, Pi.sub_apply]
    split_ifs
    · ring
    · rcases le_total 0 (u x) with h1 | h1
      · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  have p0 : 0 ≤ pos := fun x => by
    simp only [pos, Pi.zero_apply]
    split_ifs
    exacts [le_rfl, le_max_right _ _]
  have n0 : 0 ≤ neg := fun x => by
    simp only [neg, Pi.zero_apply]
    split_ifs
    exacts [le_rfl, le_max_right _ _]
  have p1 (x : TorusSite M.N) (hx : pos x ≠ 0) : M.size R x h ≤ J.Λ / 2 := by
    by_contra h1
    exact hx (by simp only [pos, not_le.1 h1, ↓reduceIte])
  have n1 (x : TorusSite M.N) (hx : neg x ≠ 0) : M.size R x h ≤ J.Λ / 2 := by
    by_contra h1
    exact hx (by simp only [neg, not_le.1 h1, ↓reduceIte])
  have p2 : sqNorm pos ≤ W := Finset.sum_le_sum fun x _ => by
    have h1 : pos x ^ 2 ≤ u x ^ 2 := by
      simp only [pos]
      split_ifs
      · simpa using sq_nonneg (u x)
      · rcases le_total 0 (u x) with h1 | h1
        · rw [max_eq_left h1]
        · rw [max_eq_right h1]; simpa using sq_nonneg (u x)
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) (hς x))
  have n2 : sqNorm neg ≤ W := Finset.sum_le_sum fun x _ => by
    have h1 : neg x ^ 2 ≤ u x ^ 2 := by
      simp only [neg]
      split_ifs
      · simpa using sq_nonneg (u x)
      · rcases le_total 0 (u x) with h1 | h1
        · rw [max_eq_right (by linarith)]; simpa using sq_nonneg (u x)
        · rw [max_eq_left (by linarith), neg_sq]
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) (hς x))
  have b1 : ∑ x, (1 + J.Λ⁻¹ * M.size R x h) * big x ^ 2 ≤ 3 * J.Λ⁻¹ * W := by
    rw [hW, ObsModel.sizeNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [big]
    split_ifs with h1
    · have h2 : 1 ≤ 2 * (J.Λ⁻¹ * M.size R x h) := by
        rw [inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ hΛ]
        linarith
      calc (1 + J.Λ⁻¹ * M.size R x h) * u x ^ 2 ≤ 3 * (J.Λ⁻¹ * M.size R x h) * u x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := by ring
    · have := zero_le_one.trans (hς x)
      rw [zero_pow two_ne_zero, mul_zero]
      positivity
  have q1 := sq_le_of_costOf (mul_nonneg (mul_nonneg hG hS) (mul_nonneg hq.le (Finset.sum_nonneg fun x _ => mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg (inv_pos.2 hΛ).le (zero_le_one.trans (hς x)))) (sq_nonneg _)))) (hgrow h big) hψ hE
  have q1' : ((M.smooth R *ᵥ big) ⬝ᵥ M.meanGrad (.ofReal R) ψ h) ^ 2 ≤ G * S * (3 * J.Λ⁻¹) * (R ^ (2 * M.α) * W * E) := by
    refine q1.trans ?_
    calc _ ≤ G * S * (R ^ (2 * M.α) * (3 * J.Λ⁻¹ * W)) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 hq.le) (mul_nonneg hG hS)) hE.le
      _ = _ := by ring
  have mono {N : ℝ} (hN : N ≤ W) : K * (R ^ (2 * M.α) * N * E) ≤ K * (R ^ (2 * M.α) * W * E) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hq.le) hE.le) hK0
  have q2 := (hpair h p0 p1 hψ).trans (mono p2)
  have q3 := (hpair h n0 n1 hψ).trans (mono n2)
  have e : (M.smooth R *ᵥ u) ⬝ᵥ M.meanGrad (.ofReal R) ψ h =
      (M.smooth R *ᵥ big) ⬝ᵥ M.meanGrad (.ofReal R) ψ h + (M.smooth R *ᵥ pos) ⬝ᵥ M.meanGrad (.ofReal R) ψ h - (M.smooth R *ᵥ neg) ⬝ᵥ M.meanGrad (.ofReal R) ψ h := by
    conv_lhs => rw [hu]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, sub_dotProduct, add_dotProduct]
  rw [e]
  refine (sq_split_le q1' q2 q3).trans_eq ?_
  rw [hK]
  ring

end Phi44Eps.Proofs.Junction
