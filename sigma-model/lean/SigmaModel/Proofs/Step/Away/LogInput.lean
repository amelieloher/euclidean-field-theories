module

public import SigmaModel.Proofs.Step.Away.Inputs
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! The bound for the weighted selection list used in the away logarithm, L2008–L2010. -/

public section

namespace SigmaModel.Away

open Classical

private theorem eps_sq {X : StepData} (h : X.IsNormal) :
    X.eps^2 = X.b⁻¹ := by
  unfold StepData.eps
  rw [inv_pow, Real.sq_sqrt (by linarith [h.strength])]

private theorem decay_le_eps_sq {X : StepData} {m : ℕ} {J c x : ℝ}
    (h : X.IsLarge m J) (hm : 1 ≤ m)
    (hc : 0 ≤ c) (hcJ : c ≤ J) (hx : 0 ≤ x)
    (hcx : J * X.big^m * X.b^m * x ≤ 1) : c*x ≤ X.eps^2 := by
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  rw [eps_sq h.normal, ← one_div, le_div_iff₀ hb]
  have hbig : 1 ≤ X.big^m := one_le_pow₀ h.normal.big
  have hpow : X.b ≤ X.b^m := by
    simpa only [pow_one] using pow_le_pow_right₀ h.normal.strength hm
  calc
    c*x*X.b = c*X.b*x := by ring
    _ ≤ (J*X.big^m)*X.b^m*x := by
      apply mul_le_mul_of_nonneg_right _ hx
      exact mul_le_mul (hcJ.trans (le_mul_of_one_le_right (hc.trans hcJ) hbig))
        hpow hb.le (mul_nonneg (hc.trans hcJ) (zero_le_one.trans hbig))
    _ ≤ 1 := hcx

private theorem small_site {X : StepData} {m k : ℕ} {J K : ℝ}
    (h : X.IsLarge k J) (hK : 1 ≤ K) (hKJ : K ≤ J) (hm : m ≤ k) :
    K*X.big^m*X.eps^2 ≤ 1 := by
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have he₁ : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h.normal.strength)
  refine le_trans ?_ h.small
  exact mul_le_mul
    (mul_le_mul hKJ (pow_le_pow_right₀ h.normal.big hm)
      (pow_nonneg (zero_le_one.trans h.normal.big) _) (zero_le_one.trans (hK.trans hKJ)))
    (pow_le_of_le_one he he₁ (by decide)) (sq_nonneg _)
    (mul_nonneg (zero_le_one.trans (hK.trans hKJ)) (pow_nonneg (zero_le_one.trans h.normal.big) _))

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem weighted_bounds {r m k : ℕ} {t K δ κ J : ℝ}
    (ht : 0 ≤ t) (hK : 1 ≤ K) (hKJ : K ≤ J)
    (hJlarge : 200 ≤ J) (hJexp : Real.exp (t*K) ≤ J) (hm : m ≤ k) (hk : 1 ≤ k)
    (hLg : X.toStepData.IsLarge k J) (hR : X.IsRegular r K δ κ true)
    (h : Inputs X t m K r δ κ) :
    ∃ a, X.selections.HasBounds X.T' X.u' r X.M' K X.big m a ∧
      SiteLe X.T' X.M' t X.supp (fun l => labelBoost X l * a l)
        (29*K^2*X.big^m*X.eps^2) := by
  have hg : KindGeometry X :=
    ⟨h.poly.1,hR.coarse,h.poly.2.1,hJlarge.trans hLg.range.2,hLg.ratioM.2,h.prec,
      fun x y => Tools.dist_symm X.T x y⟩
  have hb := boosted_kinds X hK hLg.normal hR.small.2 hg h.kinds h.poly.2.2
  choose w hw hwS using hb
  let ρ := K*X.big^m*X.eps^2
  have hKB : 0 ≤ K*X.big^m :=
    mul_nonneg (zero_le_one.trans hK) (pow_nonneg (zero_le_one.trans hLg.normal.big) _)
  have hρ : 0 ≤ ρ := mul_nonneg hKB (sq_nonneg _)
  have hρ₁ : ρ ≤ 1 := small_site hLg hK hKJ hm
  let v (j : TermKind) (o : G') (P : Finset G') := kindBoost X j o P * w j o P
  have hv0 (j : TermKind) (o : G') (P : Finset G') : 0 ≤ v j o P :=
    mul_nonneg (zero_le_one.trans (kindBoost_ge_one X hLg.normal.strength _ _ _))
      ((hw j).nonneg o P)
  have hw₁ (j : TermKind) (o : G') (P : Finset G') : w j o P ≤ 1 := by
    have hsite := SiteLe.apply_le (hwS j) ht (fun p => hv0 j p.1 p.2)
      (o,P) (h.locality.supp_nonempty (.term j o P 0))
    exact (le_mul_of_one_le_left ((hw j).nonneg _ _) (kindBoost_ge_one X
      hLg.normal.strength _ _ _)).trans (hsite.trans hρ₁)
  obtain ⟨N,hN,hNK,hNc,hNS⟩ := h.old
  have hbound := h.integral w N hw hw₁ hN hNK hNc
  have hκ : κ ≤ X.eps^2 := by
    have htail := decay_le_eps_sq hLg hk zero_le_one (hK.trans hKJ)
      (Real.exp_nonneg _) hLg.weight
    exact hR.small'.2.trans (by simpa only [one_mul, StepData.coverCap] using htail)
  have hold : SiteLe X.T' X.M' t
      (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
      (fun α => N α.1 α.2) ρ :=
    hNS.mono le_rfl (fun _ => le_rfl) (fun p => hN _ _)
      (mul_le_mul_of_nonneg_left hκ hKB)
  have hq : Real.exp (t*K)*Real.exp (-X.p^2/K) ≤ X.eps^2 := by
    have hexp : Real.exp (-X.p^2/K) ≤ Real.exp (-X.p^2/J) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hKJ)
    exact (mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)).trans
      (decay_le_eps_sq hLg hk (Real.exp_nonneg _) hJexp (Real.exp_nonneg _) hLg.gauss)
  have hSingle := siteLe_single (X := X) ht (Real.exp_nonneg (-X.p^2/K))
    h.single.1 h.single.2
  have hSingle' : SiteLe X.T' X.M' t X.supp (termSingle (Real.exp (-X.p^2/K))) (K*ρ) := by
    refine hSingle.mono le_rfl (fun _ => le_rfl) (fun l => by
      split_ifs <;> positivity) ?_
    calc
      _ ≤ X.eps^2*(K*X.big^m) := mul_le_mul_of_nonneg_right hq hKB
      _ = ρ := by unfold ρ; ring
      _ ≤ K*ρ := le_mul_of_one_le_left hρ hK
  have hs := weighted_label_site X ht (zero_le_one.trans hK) hρ hρ₁ v N hv0 hwS hold hSingle'
  refine ⟨labelBound K X.p w N,hbound,?_⟩
  have hfun : (fun l => labelBoost X l * labelBound K X.p w N l) =
      labelBound K X.p v N := funext (boosted_labelBound X K w N)
  rw [hfun]
  exact hs.mono le_rfl (fun _ => le_rfl) (labelBound_nonneg (zero_le_one.trans hK) hv0 hN)
    (by unfold ρ; ring_nf; exact le_rfl)

end SigmaModel.Away
