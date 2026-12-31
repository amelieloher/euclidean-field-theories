module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Count

/-! The grouped coefficient majorant and its weighted site sum (L1642–L1646). -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] noncomputable def grouped (p : ℕ × ℕ) (l : G' × Finset G') : ℝ :=
  ∑' r, charge X.poly p r * (origins X r l).card

theorem grouped_nonneg (p : ℕ × ℕ) (l : G' × Finset G') : 0 ≤ grouped X p l :=
  tsum_nonneg fun _r => mul_nonneg (charge_nonneg _ _ _) (Nat.cast_nonneg _)

theorem grouped_summable (p : ℕ × ℕ) (hs : Summable (charge X.poly p))
    (l : G' × Finset G') :
    Summable fun r => charge X.poly p r * ((origins X r l).card : ℝ) := by
  apply (hs.mul_right ((X.sites {l.1}).card : ℝ)).of_nonneg_of_le
  · intro r
    exact mul_nonneg (charge_nonneg _ _ _) (Nat.cast_nonneg _)
  · intro r
    apply mul_le_mul_of_nonneg_left _ (charge_nonneg _ _ _)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

theorem grouped_eq (p : ℕ × ℕ) (hs : Summable (charge X.poly p))
    (l : G' × Finset G') :
    grouped X p l = ∑ x ∈ X.sites {l.1}, ∑' r,
      if key X r x = l then charge X.poly p r else 0 := by
  have hs' (x : G) : Summable fun r => if key X r x = l then charge X.poly p r else 0 :=
    hs.of_nonneg_of_le (fun r => by split_ifs <;> simp [charge_nonneg])
      (fun r => by split_ifs <;> simp [charge_nonneg])
  rw [grouped, ← Summable.tsum_finsetSum (fun x _ => hs' x)]
  apply tsum_congr
  intro r
  rw [← Finset.sum_filter, origins, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem grouped_zero_of_disconnected (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hR : 8 ≤ 20 * (X.M : ℝ) / X.g.side + 3)
    (p : ℕ × ℕ) (l : G' × Finset G') (j : Fin 2)
    (hn : ¬ X.T'.Connected (X.supp (.term (.poly j) l.1 l.2 0))) : grouped X p l = 0 := by
  unfold grouped
  rw [show (fun r => charge X.poly p r * ((origins X r l).card : ℝ)) = fun _ => 0 by
    funext r
    have he : origins X r l = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hn
      rw [← (Finset.mem_filter.mp hx).2]
      exact key_conn X hg hc hR r x j
    simp [he]]
  exact tsum_zero

private theorem load_exp (t σ C : ℝ) (ht : 0 ≤ t) (_hC : 0 < C) (hM' : 1 ≤ X.M')
    (hcut : 4*t*C ≤ σ*X.M')
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :
    Real.exp (t*X.T'.load X.M' (polySupport X r x)) ≤
      Real.exp (t*C) * Real.exp (σ*polyRadius r/4) := by
  have hm' : (0 : ℝ) < X.M' := by exact_mod_cast hM'
  have hcut' : t*C/(X.M' : ℝ) ≤ σ/4 := by
    apply (div_le_iff₀ hm').mpr
    linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hload r x) ht
  have hh := mul_le_mul_of_nonneg_right hcut' (Nat.cast_nonneg (polyRadius r))
  calc
    _ ≤ t*(C*(1+(polyRadius r : ℝ)/X.M')) := h
    _ = t*C + (t*C/X.M')*polyRadius r := by ring
    _ ≤ _ := by linarith

theorem site_pointwise (hg : X.g.IsLawful) {L : ℕ} (hside : X.g.side ≤ 5*L)
    (hM' : 1 ≤ X.M') (hM : X.M' ≤ X.M) (hbig : (X.M : ℝ) ≤ X.big)
    (t σ C : ℝ) (ht : 0 ≤ t) (hσ : 0 < σ) (hC : 0 < C)
    (hcut : 4*t*C ≤ σ*X.M')
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) (j : Fin 2)
    (y : G') (Y : Finset (G' × Finset G'))
    (hy : ∀ l ∈ Y, y ∈ X.supp (.term (.poly j) l.1 l.2 0)) :
    ∑ l ∈ Y, Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      (charge X.poly p r * (origins X r l).card) ≤
      ((20*L+1 : ℝ)^2*(6*C+3)^2*Real.exp (t*C)*(1+8/σ)^2)*X.big^2 *
        mass X.poly p σ r := by
  let E := Real.exp (t*C)*Real.exp (σ*polyRadius r/4)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq := charge_nonneg X.poly p r
  have hl (l : G' × Finset G') :
      Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      (charge X.poly p r * (origins X r l).card) ≤ E *
      (charge X.poly p r * (origins X r l).card) := by
    by_cases he : origins X r l = ∅
    · simp [he]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hkey := (Finset.mem_filter.mp hx).2
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hq (Nat.cast_nonneg _))
    rw [← hkey, key_supp]
    exact load_exp X t σ C ht hC hM' hcut hload r x
  calc
    _ ≤ ∑ l ∈ Y, E * (charge X.poly p r * (origins X r l).card) :=
      Finset.sum_le_sum fun l _ => hl l
    _ = E * charge X.poly p r * ((Y.biUnion (origins X r)).card : ℝ) := by
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum, ← Nat.cast_sum, Finset.card_biUnion]
      exact fun l _ l' _ hne => origins_disjoint X r hne
    _ ≤ E * charge X.poly p r *
        (((20*L+1 : ℝ)^2*(6*C+3)^2)*X.big^2*(1+(polyRadius r : ℝ))^2) :=
      mul_le_mul_of_nonneg_left (origin_count X hg hside hM' hM hbig hC hload r j y Y hy)
        (mul_nonneg hE hq)
    _ ≤ E * charge X.poly p r *
        (((20*L+1 : ℝ)^2*(6*C+3)^2)*X.big^2*
          ((1+8/σ)^2*Real.exp (σ*polyRadius r/4))) := by
      gcongr
      exact exponential_budget hσ (Nat.cast_nonneg _)
    _ = _ := by
      unfold E mass
      rw [show σ*(polyRadius r : ℝ)/2 = σ*polyRadius r/4 + σ*polyRadius r/4 by ring,
        Real.exp_add]
      ring

theorem site_grouped (hg : X.g.IsLawful) {L : ℕ} (hside : X.g.side ≤ 5*L)
    (hM' : 1 ≤ X.M') (hM : X.M' ≤ X.M) (hbig : (X.M : ℝ) ≤ X.big)
    (t C : ℝ) (ht : 0 ≤ t) (hC : 0 < C)
    (σ : ℕ → ℕ → ℝ) (A : ℝ) (ha : CoefBound X.poly σ A)
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hcut : 4*t*C ≤ σ p.1 p.2*X.M')
    (j : Fin 2) (y : G') (Y : Finset (G' × Finset G'))
    (hy : ∀ l ∈ Y, y ∈ X.supp (.term (.poly j) l.1 l.2 0)) :
    ∑ l ∈ Y, Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))) *
      grouped X p l ≤
      ((20*L+1 : ℝ)^2*(6*C+3)^2*Real.exp (t*C)*(1+8/σ p.1 p.2)^2)*X.big^2 *
        (Real.exp (σ p.1 p.2)*A) := by
  let B := ((20*L+1 : ℝ)^2*(6*C+3)^2*Real.exp (t*C)*(1+8/σ p.1 p.2)^2)*X.big^2
  have hs (l : G' × Finset G') := (grouped_summable X p (charge_summable ha p hp) l).mul_left
    (Real.exp (t*X.T'.load X.M' (X.supp (.term (.poly j) l.1 l.2 0))))
  simp_rw [grouped, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun l _ => hs l)]
  have hs' := summable_sum (s := Y) (fun l _ => hs l)
  have hm := mass_bound ha p hp
  calc
    _ ≤ ∑' r, B * mass X.poly p (σ p.1 p.2) r :=
      hs'.tsum_le_tsum (fun r => site_pointwise X hg hside hM' hM hbig t _
        C ht (ha p hp).1 hC hcut hload p r j y Y hy) (hm.1.mul_left B)
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hm.2 (by dsimp [B]; positivity)

end SigmaModel.ExpPolynomialTerms
