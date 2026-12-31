module

public import SigmaModel.Proofs.Step.Away.LabelGeometry
public import SigmaModel.Proofs.Exp.PolynomialTerms.Bounds

/-! Exponential displacement tails of the old polynomial labels (LowAway, L2008).
The unused half of the coefficient rate absorbs two powers of the strength. -/

public section

namespace SigmaModel.Away

open Classical ExpPolynomialTerms
open LocSiteSums (polyRadius)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] noncomputable def longBoost (l : StepLabel G G') : ℝ :=
  if longLabel X l then X.b^2 else 1

structure PolyScales (L : ℕ) : Prop where
  grid : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  side : X.g.side ≤ 5*L
  sideLarge : (2000 : ℝ) ≤ X.g.side
  M' : (200 : ℝ) ≤ X.M'
  ratio : (X.M : ℝ) ≤ 2*X.M'
  Mle : X.M' ≤ X.M
  big : (X.M : ℝ) ≤ X.big
  strength : 1 ≤ X.b

@[expose] noncomputable def pointConstant (L : ℕ) (C t σ : ℝ) : ℝ :=
  ((20*L+1 : ℝ)^2*(6*C+3)^2*Real.exp (t*C)*(1+8/(σ/2))^2)

private theorem boosted_pointwise {L : ℕ} (hX : PolyScales X L)
    (t σ C : ℝ) (ht : 0 ≤ t) (hσ : 0 < σ) (hC : 0 < C)
    (hcut : 4*t*C ≤ (σ/2)*X.M')
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    (htail : X.b^2 * Real.exp (-σ*X.M/4) ≤ 1)
    (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) (j : Fin 2)
    (y : G') (Y : Finset (G' × Finset G'))
    (hy : ∀ l ∈ Y, y ∈ X.supp (.term (.poly j) l.1 l.2 0)) :
    ∑ l ∈ Y, Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      (longBoost X (.term (.poly j) l.1 l.2 0) *
        (charge X.poly p r * (origins X r l).card)) ≤
      pointConstant L C t σ * X.big^2 * mass X.poly p σ r := by
  let d := if polyRadius r ≤ X.M then (1 : ℝ) else X.b^2
  have hd : 0 ≤ d := by dsimp [d]; split_ifs <;> positivity
  have hmul (l : G' × Finset G') :
      longBoost X (.term (.poly j) l.1 l.2 0) *
        (charge X.poly p r * (origins X r l).card) ≤
      d * (charge X.poly p r * (origins X r l).card) := by
    by_cases hz : origins X r l = ∅
    · simp [hz]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    have hkey := (Finset.mem_filter.mp hx).2
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (charge_nonneg _ _ _) (Nat.cast_nonneg _))
    by_cases hr : polyRadius r ≤ X.M
    · have hs := poly_short X hX.grid hX.coarse hX.sideLarge hX.M' hX.ratio r x hr j 0
      rw [hkey] at hs
      simp [longBoost, hs, d, hr]
    · have hb := one_le_pow₀ hX.strength (n := 2)
      unfold longBoost d
      rw [ite_eq_right hr]
      split_ifs
      · exact le_rfl
      · exact hb
  have hM' : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' by linarith [hX.M'])
  have hbase := site_pointwise X hX.grid hX.side hM' hX.Mle hX.big t (σ/2) C ht
    (by positivity) hC hcut hload p r j y Y hy
  have hmass : d * mass X.poly p (σ/2) r ≤ mass X.poly p σ r := by
    by_cases hr : polyRadius r ≤ X.M
    · unfold mass d
      rw [ite_eq_left hr, one_mul]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (charge_nonneg _ _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) (polyRadius r)]
    · have hh : X.b^2 * Real.exp (-σ*polyRadius r/4) ≤ 1 := by
        refine le_trans ?_ htail
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _)
        have hR : (X.M : ℝ) ≤ polyRadius r := by exact_mod_cast (le_of_not_ge hr)
        nlinarith [mul_le_mul_of_nonneg_left hR hσ.le]
      unfold mass d
      rw [ite_eq_right hr]
      have he : Real.exp (σ/2*polyRadius r/2) =
          Real.exp (-σ*polyRadius r/4) * Real.exp (σ*polyRadius r/2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      calc
        _ = (X.b^2 * Real.exp (-σ*polyRadius r/4)) *
            (charge X.poly p r * Real.exp (σ*polyRadius r/2)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by
          exact mul_nonneg (charge_nonneg _ _ _) (Real.exp_nonneg _)) hh
  calc
    _ ≤ ∑ l ∈ Y, Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      (d * (charge X.poly p r * (origins X r l).card)) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hmul l) (Real.exp_nonneg _)
    _ = d * ∑ l ∈ Y, Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      (charge X.poly p r * (origins X r l).card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ ≤ d * (pointConstant L C t σ * X.big^2 * mass X.poly p (σ/2) r) :=
      mul_le_mul_of_nonneg_left hbase hd
    _ = pointConstant L C t σ * X.big^2 * (d * mass X.poly p (σ/2) r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by unfold pointConstant; positivity)

theorem boosted_grouped {L : ℕ} (hX : PolyScales X L)
    (t C : ℝ) (ht : 0 ≤ t) (hC : 0 < C) (σ : ℕ → ℕ → ℝ) (A : ℝ)
    (ha : CoefBound X.poly σ A)
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hcut : 4*t*C ≤ (σ p.1 p.2/2)*X.M')
    (htail : X.b^2 * Real.exp (-σ p.1 p.2*X.M/4) ≤ 1)
    (j : Fin 2) (y : G') (Y : Finset (G' × Finset G'))
    (hy : ∀ l ∈ Y, y ∈ X.supp (.term (.poly j) l.1 l.2 0)) :
    ∑ l ∈ Y, Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      (longBoost X (.term (.poly j) l.1 l.2 0) * grouped X p l) ≤
      pointConstant L C t (σ p.1 p.2) * X.big^2 * (Real.exp (σ p.1 p.2)*A) := by
  let b (l : G' × Finset G') := Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
    longBoost X (.term (.poly j) l.1 l.2 0)
  have hs (l : G' × Finset G') :=
    (grouped_summable X p (charge_summable ha p hp) l).mul_left (b l)
  simp_rw [← mul_assoc, grouped, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun l _ => hs l)]
  have hs' := summable_sum (s := Y) (fun l _ => hs l)
  have hm := mass_bound ha p hp
  calc
    _ ≤ ∑' r, pointConstant L C t (σ p.1 p.2) * X.big^2 * mass X.poly p (σ p.1 p.2) r :=
      hs'.tsum_le_tsum (fun r => by
        simpa only [b, mul_assoc] using boosted_pointwise X hX t (σ p.1 p.2) C ht
          (ha p hp).1 hC hcut hload htail p r j y Y hy)
        (hm.1.mul_left (pointConstant L C t (σ p.1 p.2) * X.big^2))
    _ ≤ _ := by
      rw [tsum_mul_left]
      have hnonneg : 0 ≤ pointConstant L C t (σ p.1 p.2) * X.big^2 := by
        unfold pointConstant
        positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm.2 hnonneg

end SigmaModel.Away
