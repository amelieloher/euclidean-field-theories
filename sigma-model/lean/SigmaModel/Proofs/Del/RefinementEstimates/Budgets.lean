module

public import SigmaModel.Proofs.Del.RefinementEstimates.WindowStep
import SigmaModel.Proofs.Del.RefinementEstimates.Scale
import SigmaModel.Proofs.Del.RefinementEstimates.Step

/-!
# DelRefinementEstimates: uniform geometric budgets
Solve the scalar recurrences of P2:L4434–4443 with an additional exponentially small
buffer error. The constants come before the refinement depth.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Del

private theorem accuracy_le {L : ℕ} (hL : 1 ≤ (L : ℝ)) (τ t₀ : ℝ) (j : ℕ) :
    reverseAccuracy L τ t₀ j ≤ τ^2*(((L : ℝ)^(-(9/10 : ℝ)))^2)^j := by
  unfold reverseAccuracy
  apply (min_le_right _ _).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (L : ℝ)),
    ← Real.rpow_intCast]
  apply Real.rpow_le_rpow_of_exponent_le hL
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem accuracy_nonneg {L : ℕ} {τ t₀ : ℝ} (ht₀ : 0 ≤ t₀) (j : ℕ) :
    0 ≤ reverseAccuracy L τ t₀ j := by
  unfold reverseAccuracy
  exact le_min ht₀ (by positivity)

private theorem geom_antitone {q : ℝ} (h : 0 < q) (h₁ : q ≤ 1) {j k : ℕ}
    (hjk : j ≤ k) : q^k ≤ q^j := by
  simpa only [zpow_natCast] using zpow_le_zpow_right_of_le_one₀ h h₁
    (show (j : ℤ) ≤ k by exact_mod_cast hjk)

private theorem residual_combine {w p T F S M e b z : ℝ} (j : ℕ)
    (hw₀ : 0 ≤ w) (hp : 0 ≤ p) (hT : 0 ≤ T) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hw : w ≤ p/2) (hF : w*(1+2*T)+T*(F+S) ≤ M*p/2)
    (he : e ≤ F*p^j) (hb : b ≤ p^j) (hz : z ≤ p^j) :
    w*(M*p^j+b+2*T*z)+T*(e+S*z) ≤ M*p^(j+1) := by
  have hc := residual_budget_step hp hw hF j
    (show 0 ≤ M*p^j by positivity) (le_refl (M*p^j))
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (M*p^j)) hb)
      (mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*T by positivity))) hw₀
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_left hz hS)) hT
  linarith only [hc, h₁, h₂]

private theorem chord_combine {q τ Q a ac e : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hτ : 0 ≤ τ) (hQ : 0 ≤ Q) (hsmall : Q*τ/q+2*τ ≤ 2/3) (j : ℕ)
    (hac : ac ≤ τ^2*q^(j+1)) (he : e ≤ (q/3-a)*(τ*q^j)/2) :
    a*(τ*q^j)+2*(ac+Q/2*(τ*q^j)^2+e) ≤ τ*q^(j+1) := by
  have hc := chord_budget_step hq hq₁ hτ hQ (le_refl (q/3)) hsmall j
    (show 0 ≤ τ*q^j by positivity) (le_refl (τ*q^j)) hac
  linarith only [hc, he]

/-- Choose a common buffer and stiffness threshold for all steps through depth k. -/
theorem choose_budgets {L : ℕ} (r : Rules 3 L) (hr : r.Valid)
    {rate row t₀ : ℝ} (ha : 0 < rate) (hrow : 0 ≤ row) (ht₀ : 0 < t₀) :
    let q := (L : ℝ)^(-(9/10 : ℝ))
    let T := row*CompactMargins.expMass (rate/2)
    ∃ M B : ℝ, row*CompactMargins.expMass rate ≤ M ∧ 0 < B ∧
    ∀ k : ℕ, ∃ (m : ℕ) (H₀ : ℝ), 1 ≤ H₀ ∧
    ∀ j < k, ∀ b ≥ H₀,
      let d := r.τzero*q^j
      let E := reverseAccuracy L r.τzero t₀ (j+1)+r.Cquad/2*d^2+
        r.Cquad*Real.exp (-rate*m)
      0 ≤ reverseAccuracy L r.τzero t₀ (j+1) ∧
      (r.Cpred/L)*d+2*E ≤ r.τzero*q^(j+1) ∧
      r.Cpred/(L : ℝ)^2*(M*(q^2)^j+r.Cquad/b+
          2*row*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*m)) +
        T*(E+(1+r.B*CompactMargins.expMass r.aPred)*Real.exp (-(rate/2)*m)) ≤
          M*(q^2)^(j+1) ∧
      E + r.B*(2/r.aPred)*CompactMargins.expMass (r.aPred/2)*d ≤ B*q^j := by
  obtain ⟨hL₀, hτ, hquad, hpred, hB, haP⟩ :
      10 ≤ L ∧ 0 < r.τzero ∧ 1 ≤ r.Cquad ∧ 1 ≤ r.Cpred ∧ 0 < r.B ∧ 0 < r.aPred :=
    by unfold Rules.Valid at hr; tauto
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : 0 < (L : ℝ) := by linarith
  let q := (L : ℝ)^(-(9/10 : ℝ))
  let T := row*CompactMargins.expMass (rate/2)
  let a := r.Cpred/L
  let w := r.Cpred/(L : ℝ)^2
  have hq : 0 < q := by positivity
  have hq₁ : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hw : 0 ≤ w := by have := zero_le_one.trans hpred; positivity
  have hQ : 0 ≤ r.Cquad := zero_le_one.trans hquad
  have hT : 0 ≤ T := mul_nonneg hrow (CompactMargins.expMass_pos (half_pos ha)).le
  have hS : 0 < 1+r.B*CompactMargins.expMass r.aPred := by
    have := CompactMargins.expMass_pos haP
    positivity
  have hS' : 0 < r.B*(2/r.aPred)*CompactMargins.expMass (r.aPred/2) := by
    have := CompactMargins.expMass_pos (half_pos haP)
    positivity
  have hlin : a < q/3 := by unfold Rules.Valid at hr; tauto
  have hweight : w ≤ q^2/2 := by
    have hqeq : q^2 = (L : ℝ)^(-(9/5 : ℝ)) := by
      rw [sq, ← Real.rpow_add hLpos]
      norm_num
    rw [hqeq]
    unfold Rules.Valid at hr
    exact le_of_lt (show w < (L : ℝ)^(-(9/5 : ℝ))/2 by tauto)
  have hfine : r.Cquad*r.τzero/q+2*r.τzero ≤ 2/3 := by
    have he : r.Cquad*r.τzero/q = r.Cquad*r.τzero*(L : ℝ)^(9/10 : ℝ) := by
      dsimp only [q]
      rw [Real.rpow_neg hLpos.le, div_inv_eq_mul]
    rw [he]
    unfold Rules.Valid at hr
    tauto
  clear hr
  let F := r.τzero^2+r.Cquad/2*r.τzero^2+1
  let G := w*(1+2*T)+T*(F+1+r.B*CompactMargins.expMass r.aPred)
  let M := row*CompactMargins.expMass rate+2*G/q^2+1
  let B := F+r.B*(2/r.aPred)*CompactMargins.expMass (r.aPred/2)*r.τzero
  have hF : 0 < F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by
    have hS₀ := (CompactMargins.expMass_pos haP).le
    dsimp [G]
    positivity
  have hM₀ : 0 ≤ row*CompactMargins.expMass rate :=
    mul_nonneg hrow (CompactMargins.expMass_pos ha).le
  have hM : row*CompactMargins.expMass rate ≤ M :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*G/q^2+1)).trans_eq (by dsimp [M]; ring)
  have hB₀ : 0 < B := by dsimp [B]; positivity
  refine ⟨M, B, hM, hB₀, fun k => ?_⟩
  let ε := min ((q/3-a)*r.τzero/2) 1/r.Cquad
  have hε : 0 < ε :=
    div_pos (lt_min (div_pos (mul_pos (sub_pos.mpr hlin) hτ) (by norm_num)) one_pos)
      (zero_lt_one.trans_le hquad)
  obtain ⟨m, hm⟩ := exists_small_exponential (half_pos ha)
    (show 0 < ε*(q^2)^k by positivity)
  let H₀ := max 1 (r.Cquad/(q^2)^k)
  refine ⟨m, H₀, le_max_left .., fun j hj b hb => ?_⟩
  let d := r.τzero*q^j
  let E := reverseAccuracy L r.τzero t₀ (j+1)+r.Cquad/2*d^2+
    r.Cquad*Real.exp (-rate*m)
  have hd : 0 ≤ d := by positivity
  have hb₀ : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  have hpow : (q^2)^k ≤ (q^2)^j :=
    geom_antitone (by positivity) (pow_le_one₀ hq.le hq₁) hj.le
  have hpow' : (q^2)^j ≤ q^j := by
    rw [← pow_mul]
    exact geom_antitone hq hq₁ (by omega)
  have hpow_succ : (q^2)^(j+1) ≤ (q^2)^j :=
    geom_antitone (by positivity) (pow_le_one₀ hq.le hq₁) (by omega)
  have he : Real.exp (-(rate/2)*m) ≤ (q^2)^j := by
    have hε₁ : ε ≤ 1 := (div_le_one (zero_lt_one.trans_le hquad)).2
      ((min_le_right _ _).trans hquad)
    exact hm.trans ((mul_le_of_le_one_left (by positivity) hε₁).trans hpow)
  have he' : r.Cquad*Real.exp (-rate*m) ≤ (q^2)^j := by
    have hle : Real.exp (-rate*m) ≤ Real.exp (-(rate/2)*m) := by
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    refine (mul_le_mul_of_nonneg_left (hle.trans hm) hQ).trans ?_
    rw [show r.Cquad*(ε*(q^2)^k) =
      min ((q/3-a)*r.τzero/2) 1 * (q^2)^k by dsimp [ε]; field_simp]
    exact (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans hpow
  have hacc := accuracy_le hL r.τzero t₀ (j+1)
  have hE : E ≤ F*(q^2)^j := by
    have hacc' := hacc.trans (mul_le_mul_of_nonneg_left hpow_succ (sq_nonneg r.τzero))
    dsimp [E, F, d]
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    linarith only [hacc', he']
  have hdef : r.Cquad/b ≤ (q^2)^j := by
    refine ((div_le_iff₀ hb₀).2 ?_).trans hpow
    have hb' : r.Cquad/(q^2)^k ≤ b := (le_max_right ..).trans hb
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < (q^2)^k)).mp hb'
  refine ⟨accuracy_nonneg ht₀.le _, ?_, ?_, ?_⟩
  · have ha' : reverseAccuracy L r.τzero t₀ (j+1) ≤ r.τzero^2*q^(j+1) := by
      refine hacc.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r.τzero))
      change (q^2)^(j+1) ≤ q^(j+1)
      rw [← pow_mul]
      exact geom_antitone hq hq₁ (by omega)
    have hle : Real.exp (-rate*m) ≤ Real.exp (-(rate/2)*m) := by
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hsmall := mul_le_mul_of_nonneg_left (hle.trans hm) hQ
    rw [show r.Cquad*(ε*(q^2)^k) =
      min ((q/3-a)*r.τzero/2) 1 * (q^2)^k by dsimp [ε]; field_simp] at hsmall
    have hcoef := (min_le_left ((q/3-a)*r.τzero/2) (1:ℝ))
    have hs : r.Cquad*Real.exp (-rate*m) ≤ (q/3-a)*d/2 := by
      have hsub : 0 ≤ (q/3-a)*r.τzero/2 :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hlin.le) hτ.le) (by norm_num)
      have hh := mul_le_mul hcoef (hpow.trans hpow') (by positivity : 0 ≤ (q^2)^k) hsub
      dsimp only [d]
      exact hsmall.trans (hh.trans_eq (by ring))
    exact chord_combine hq hq₁ hτ.le hQ hfine j ha' hs
  · have hfactor : G ≤ M*(q^2)/2 := by
      have hh : 2*G/q^2 ≤ M := by
        change 2*G/q^2 ≤ row*CompactMargins.expMass rate+2*G/q^2+1
        linarith only [hM₀]
      have ht := (div_le_iff₀ (sq_pos_of_pos hq)).mp hh
      linarith only [ht]
    have hf : w*(1+2*T)+T*(F+(1+r.B*CompactMargins.expMass r.aPred)) ≤ M*q^2/2 :=
      (show _ = G by dsimp [G]; ring).trans_le hfactor
    have hh := residual_combine j hw (sq_nonneg q) hT hS.le (hM₀.trans hM)
      hweight hf hE hdef he
    convert hh using 2
    dsimp [T]
    ring
  · have hE' := hE.trans (mul_le_mul_of_nonneg_left hpow' hF.le)
    change E + _ * d ≤ B*q^j
    dsimp only [B, d]
    linarith only [hE']

end SigmaModel.DelRefinementEstimates

