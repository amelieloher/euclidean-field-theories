module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Grouping

/-! Values and jets of the grouped polynomial exponent (L1642–L1646, L1494–L1496). -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] noncomputable def scale (j : Fin 2) : ℝ :=
  12288 * X.big^6 * X.eps^(2*((j : ℕ)+1))

@[expose] noncomputable def majorant (j : Fin 2) (o : G') (P : Finset G') : ℝ :=
  scale X j * ∑ p ∈ polyOrders.filter (fun p => p.1 = (j : ℕ)+1), grouped X p (o,P)

theorem scale_nonneg (j : Fin 2) : 0 ≤ scale X j := by
  unfold scale StepData.eps
  positivity

private noncomputable def polySummand (s : StepState n G G') (p : ℕ × ℕ)
    (x : G) (P : Finset G') (r : Fin p.2 → Site 0 0 × Site 0 0) : ℝ :=
  if (key X r x).2 = P then X.poly p.1 p.2 r * X.graphMask s (X.polyEdges r x) *
    polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend s.q) else 0

private theorem summand_bound {S : ℕ} {K : ℝ} (hS : X.toStepData.IsLarge S K)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (j : Fin 2) (p : ℕ × ℕ)
    (hp : p ∈ polyOrders) (hj : p.1 = (j : ℕ)+1)
    (o : G') (P : Finset G') (x : G) (hx : x ∈ X.sites {o})
    (r : Fin p.2 → Site 0 0 × Site 0 0) :
    |X.b ^ ((p.2 : ℤ)-p.1)*polySummand X s p x P r| ≤
      scale X j * (if key X r x = (o,P) then charge X.poly p r else 0) := by
  have hk : (key X r x).1 = o := blockOf_mem_sites X hg hc hx
  have he : ((key X r x).2 = P) ↔ key X r x = (o,P) := by
    constructor
    · intro h
      exact Prod.ext hk h
    · intro h
      exact congrArg Prod.snd h
  unfold polySummand
  by_cases h : key X r x = (o,P)
  · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
    have hb : 0 ≤ X.b ^ ((p.2 : ℤ)-p.1) := zpow_nonneg (by
      exact zero_le_one.trans hS.normal.strength) _
    have hm := masked_value X s r x hS.ratioU.1
    rw [mul_assoc, abs_mul, abs_of_nonneg hb, abs_mul]
    calc
      _ ≤ X.b ^ ((p.2 : ℤ)-p.1) *
          (|X.poly p.1 p.2 r| * (3*(4*X.u^2)^p.2*displacementProduct r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) hb
      _ = (X.b ^ ((p.2 : ℤ)-p.1) * (3*(4*X.u^2)^p.2))*charge X.poly p r := by
        unfold charge
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (charge_nonneg _ _ _)
        simpa [scale, hj] using power_bound X.toStepData hS p hp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.mp h'))]
    simp

private theorem summand_tsum {S : ℕ} {K : ℝ} (hS : X.toStepData.IsLarge S K)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (j : Fin 2) (p : ℕ × ℕ)
    (hp : p ∈ polyOrders) (hj : p.1 = (j : ℕ)+1)
    (o : G') (P : Finset G') (x : G) (hx : x ∈ X.sites {o})
    (hs : Summable (charge X.poly p)) :
    |∑' r, X.b ^ ((p.2 : ℤ)-p.1)*polySummand X s p x P r| ≤
      scale X j * ∑' r, if key X r x = (o,P) then charge X.poly p r else 0 := by
  have hc' : Summable (fun r => if key X r x = (o,P) then charge X.poly p r else 0) :=
    hs.of_nonneg_of_le (fun r => by split_ifs <;> simp [charge_nonneg])
      (fun r => by split_ifs <;> simp [charge_nonneg])
  have hf (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    summand_bound X hS hg hc s j p hp hj o P x hx r
  have hs' : Summable fun r => |X.b ^ ((p.2 : ℤ)-p.1)*polySummand X s p x P r| :=
    (hc'.mul_left (scale X j)).of_nonneg_of_le (fun _ => abs_nonneg _) hf
  calc
    _ ≤ ∑' r, |X.b ^ ((p.2 : ℤ)-p.1)*polySummand X s p x P r| := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs')
    _ ≤ _ := by
      rw [← tsum_mul_left]
      exact hs'.tsum_le_tsum hf (hc'.mul_left _)

theorem expo_value {S : ℕ} {K : ℝ} (hS : X.toStepData.IsLarge S K)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {σ : ℕ → ℕ → ℝ} {A : ℝ} (ha : CoefBound X.poly σ A)
    (s : StepState n G G') (j : Fin 2) (o : G') (P : Finset G') :
    ‖X.expo s (.poly j) o P‖ ≤ majorant X j o P := by
  change ‖(X.polyExp s ((j : ℕ)+1) o P : 𝕜)‖ ≤ _
  rw [RCLike.norm_ofReal]
  unfold StepOn.polyExp
  rw [abs_neg]
  change |∑ p ∈ polyOrders.filter (fun p => p.1 = (j : ℕ)+1),
    X.b ^ ((p.2 : ℤ)-p.1)*∑ x ∈ X.sites {o}, ∑' r, polySummand X s p x P r| ≤ _
  unfold majorant
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
  rw [Finset.mul_sum, grouped_eq X p (charge_summable ha p hp) (o,P), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [← tsum_mul_left]
  exact summand_tsum X hS hg hc s j p hp hj o P x hx (charge_summable ha p hp)

private theorem expo_V (s : StepState n G G') (j : Fin 2) (o : G') (P : Finset G')
    (V : Config G' n) : X.expo {s with V := V} (.poly j) o P = X.expo s (.poly j) o P := by
  unfold StepOn.expo StepOn.polyExp StepOn.graphMask
  rfl

private theorem constant_jet (s : StepState n G G') (j : Fin 2) (o : G') (P : Finset G')
    (r : ℕ) (B : ℝ) (hB : 0 ≤ B) (he : ‖X.expo s (.poly j) o P‖ ≤ B) :
    JetAt r X.u' (fun V => X.expo {s with V := V} (.poly j) o P) s.V B := by
  constructor
  · intro m A
    simp_rw [expo_V]
    exact contDiffAt_const
  · intro m _ A _
    simp_rw [expo_V]
    by_cases hm : m = 0
    · subst m
      rwa [iteratedFDeriv_zero_apply]
    · rw [iteratedFDeriv_const_of_ne hm]
      simpa using hB

theorem majorant_bound {S : ℕ} {K : ℝ} (hS : X.toStepData.IsLarge S K)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hR : 8 ≤ 20 * (X.M : ℝ) / X.g.side + 3)
    {σ : ℕ → ℕ → ℝ} {A : ℝ} (ha : CoefBound X.poly σ A)
    (r : ℕ) (j : Fin 2) : X.KindBound r (.poly j) (majorant X j) := by
  have hn (o : G') (P : Finset G') : 0 ≤ majorant X j o P :=
    mul_nonneg (scale_nonneg X j) (Finset.sum_nonneg fun p _ => grouped_nonneg X p (o,P))
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro o P hw
    by_contra! h
    apply hw
    unfold majorant
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro p _
    exact grouped_zero_of_disconnected X hg hc hR p (o,P) j h
  · intro s o P _ _ _
    exact expo_value X hS hg hc ha s j o P
  · intro s o P _ _ _ _
    exact constant_jet X s j o P r _ (hn o P) (expo_value X hS hg hc ha s j o P)

end SigmaModel.ExpPolynomialTerms
