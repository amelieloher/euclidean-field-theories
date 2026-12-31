module

public import SigmaModel.Proofs.Step.Away.LogInput
public import SigmaModel.Proofs.Step.Away.ClosedInputs
public import SigmaModel.Proofs.Exp.LogSmooth.Proof
public import SigmaModel.Proofs.Exp.ResidualTerms.Proof
public import SigmaModel.Proofs.Exp.MatrixDomain.Domain
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain

/-! LowAway (L2008–L2010): all low-order contributions outside the ball, excluding
the moved old smooth singleton, contain a long label. Its strength multiplier
pays four powers of the noise scale in the logarithm estimate. -/

public section

namespace SigmaModel.Away

open Classical Bg.Polymer

private theorem log_small {X : StepData} {m N k : ℕ} {J C K : ℝ}
    (h : X.IsLarge k J) (hC : 1 ≤ C) (hK : 1 ≤ K) (hJ : 29*C*K^3 ≤ J)
    (hk : m+N ≤ k) :
    C*K*X.big^N*(29*K^2*X.big^m*X.eps^2) ≤ 1 := by
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have he₁ : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h.normal.strength)
  have hJ₀ : 0 ≤ J := (by positivity : 0 ≤ 29*C*K^3).trans hJ
  refine le_trans ?_ h.small
  calc
    _ = (29*C*K^3)*X.big^(m+N)*X.eps^2 := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul hJ (pow_le_pow_right₀ h.normal.big hk)
        (pow_nonneg (zero_le_one.trans h.normal.big) _) hJ₀)
      (pow_le_of_le_one he he₁ (by decide)) (sq_nonneg _)
      (mul_nonneg hJ₀ (pow_nonneg (zero_le_one.trans h.normal.big) _))

private theorem budget_scale {X : StepData} {m N : ℕ} {C K : ℝ}
    (hX : X.IsNormal) :
    (C*K*X.big^N*(29*K^2*X.big^m*X.eps^2))/X.b^2 =
      (29*C*K^3)*X.eps^6*X.big^(m+N) := by
  have he : X.eps^2 = X.b⁻¹ := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt (by linarith [hX.strength])]
  rw [pow_add, show X.eps^6 = (X.eps^2)^3 by ring, he]
  field_simp [show X.b ≠ 0 by linarith [hX.strength]]

private theorem finite_max_bounds (C₁ C₂ : ℕ → ℕ → ℝ) (N₁ N₂ : ℕ → ℕ → ℕ)
    (hC₁ : ∀ r m, 1 ≤ C₁ r m) (hC₂ : ∀ r m, 1 ≤ C₂ r m) :
    ∀ r ≤ 8, ∀ m,
      C₁ r m ≤ ∑ j ∈ Finset.range 9, (C₁ j m+C₂ j m) ∧
      C₂ r m ≤ ∑ j ∈ Finset.range 9, (C₁ j m+C₂ j m) ∧
      N₁ r m ≤ ∑ j ∈ Finset.range 9, (N₁ j m+N₂ j m) ∧
      N₂ r m ≤ ∑ j ∈ Finset.range 9, (N₁ j m+N₂ j m) := by
  intro r hr m
  have h₁ := Finset.single_le_sum (f := fun j => C₁ j m + C₂ j m)
    (fun j _ => by linarith [hC₁ j m,hC₂ j m]) (Finset.mem_range.mpr (by omega : r < 9))
  have h₂ := Finset.single_le_sum (f := fun j => N₁ j m+N₂ j m)
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : r < 9))
  refine ⟨?_,?_,?_,?_⟩
  · linarith [hC₂ r m]
  · linarith [hC₁ r m]
  · omega
  · omega

end SigmaModel.Away

namespace SigmaModel

open Classical Away Bg.Polymer

private theorem lowAway_from_inputs (hLocal : LocalTerms.Stmt) (hLoc : SelectionsLocal.Stmt)
    (hI : SelectionIntegral.Stmt) : LowAway.Stmt := by
  intro n Cl s hn hCl hs
  obtain ⟨t₁,ht₁,h₁⟩ := LogSmoothBounds.proof s hs
  obtain ⟨t₂,ht₂,h₂⟩ := LogTupleBounds.proof s hs
  choose C₁ N₁ hC₁ h₁ using h₁
  choose C₂ N₂ hC₂ h₂ using h₂
  let t := max t₁ t₂
  have ht : 0 ≤ t := hs.trans (ht₁.trans (le_max_left _ _))
  let C m := ∑ j ∈ Finset.range 9, (C₁ j m+C₂ j m)
  let N m := ∑ j ∈ Finset.range 9, (N₁ j m+N₂ j m)
  have hmax r hr m := finite_max_bounds C₁ C₂ N₁ N₂ hC₁ hC₂ r hr m
  have hC m : 1 ≤ C m := (hC₁ 0 m).trans (hmax 0 (by decide) m).1
  let J m K := 200 + K + Real.exp (t*K) + 29*C m*K^3
  let F m K := 29*C m*K^3
  have hF m K (hK : 1 ≤ K) : 1 ≤ F m K := by
    unfold F
    have hp : 1 ≤ K^3 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_right (hC m) (zero_le_one.trans hp)]
  have hRes : ResidualTerms.Stmt := ResidualTerms.proof_of
    (RestrictedMatrixWalkDomain.proof_of RestrictedWindowDomain.proof largeStep) largeStep
  have h := inputs_uniform hLocal hRes hLoc hI n Cl t hn hCl ht
  refine Uniformly.step largeStep hn h (fun m => m+N m+1) (fun m => m+N m)
    J F hF ?_
  intro m K X₀ hK hLg H 𝕜 _ G G' _ _ X r δ κ hdata hR
  have hKK : K ≤ F m K := by
    unfold F
    have hk3 : K ≤ K^3 := le_self_pow₀ hK (by decide)
    have hp : 1 ≤ 29*C m := by linarith [hC m]
    exact hk3.trans (le_mul_of_one_le_left (by positivity) hp)
  have hR₀ := hR.mono hKK
  have hinput := H 𝕜 G G' X r δ κ hdata hR₀
  subst X₀
  have hJ : J m K ≤ max 1 (J m K) := le_max_right _ _
  have hFJ : F m K ≤ max 1 (J m K) := by
    apply le_trans _ hJ
    dsimp [F,J]
    linarith [Real.exp_nonneg (t*K)]
  have hKJ : K ≤ max 1 (J m K) := hKK.trans hFJ
  have h200 : 200 ≤ max 1 (J m K) := by
    apply le_trans _ hJ
    dsimp [J]
    linarith [Real.exp_nonneg (t*K),show 0 ≤ F m K from
      zero_le_one.trans (hF m K hK)]
  have hExp : Real.exp (t*K) ≤ max 1 (J m K) := by
    apply le_trans _ hJ
    dsimp [J]
    linarith [show 0 ≤ F m K from zero_le_one.trans (hF m K hK)]
  obtain ⟨a,ha,hsite⟩ := weighted_bounds X ht hK hKJ h200 hExp
    (by omega : m ≤ m+N m+1) (by omega : 1 ≤ m+N m+1) hLg hR₀ hinput
  let ρ := 29*K^2*X.big^m*X.eps^2
  have hbig := hLg.normal.big
  have hρ : 0 ≤ ρ := by
    unfold ρ
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (pow_nonneg (zero_le_one.trans hbig) _)) (sq_nonneg _)
  have htB := labelBoost_ge_one X hLg.normal.strength
  have htA (l : StepLabel G G') : 0 ≤ labelBoost X l * a l :=
    mul_nonneg (zero_le_one.trans (htB l)) (ha.nonneg l)
  have hs₁ := hsite.mono (le_max_left _ _) (fun _ => le_rfl) htA le_rfl
  have hs₂ := hsite.mono (le_max_right _ _) (fun _ => le_rfl) htA le_rfl
  have hsmall := log_small hLg (hC m) hK hFJ (by omega : m+N m ≤ m+N m+1)
  obtain ⟨hCr1,hCr2,hNr1,hNr2⟩ := hmax r hR₀.order m
  have hsmall' (D : ℝ) (d : ℕ) (hD₁ : 1 ≤ D) (hD : D ≤ C m) (hd : d ≤ N m) :
      D*K*X.big^d*ρ ≤ 1 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hD (zero_le_one.trans hK))
        (pow_le_pow_right₀ hbig hd) (pow_nonneg (zero_le_one.trans hbig) _)
        (mul_nonneg (zero_le_one.trans (hC m)) (zero_le_one.trans hK))) hρ
  have hsmall₁ := hsmall' _ _ (hC₁ r m) hCr1 hNr1
  have hsmall₂ := hsmall' _ _ (hC₂ r m) hCr2 hNr2
  have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  have hM : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' by
    linarith [h200.trans hLg.range.2])
  have hMX : (X.M' : ℝ) ≤ X.big := by
    have h' : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hLg.ratioM.1
    unfold StepData.big
    linarith [hLg.one_le_p]
  have : Countable G := X.T.countable
  have : Countable G' := X.T'.countable
  obtain ⟨_,_,_,_,habs,_⟩ := h₂ r m 𝕜 n G' (StepLabel G G') X.selections X.T' X.u'
    X.M' K X.big ρ a (labelBoost X) hinput.locality hu hM hMX hK ha htB hs₂ hρ hsmall₂
  have hreg := h₁ r m 𝕜 n G' (StepLabel G G') X.selections X.T' X.u'
    X.M' K X.big ρ a (labelBoost X) hinput.locality hu hM hMX hK ha htB hs₁ hρ hsmall₁
    (fun c => lowNonSmooth X c ∧ ∃ i l, l ∈ c.2 i ∧ longLabel X l)
    (X.b^2) (sq_pos_of_pos (zero_lt_one.trans_le hLg.normal.strength))
    (fun c hbase hc => selector_boost X hLg.normal.strength c hbase hc)
  change ((X.lowOut-X.smoothSingles).away X.T' X.M').NormLe X.T' r X.M' X.u' s _
  rw [remove_smooth_singleton X habs, away_selector_eq X hinput.locality (longLabel X)
    (fun l hl x hx y hy => le_of_not_gt (fun hn => hl ⟨x,hx,y,hy,hn⟩))]
  obtain ⟨D,hD,hSum⟩ := TermFamily.normLe_away hreg.bound
  refine ⟨D,hD,fun o S => (hSum o S).trans ?_⟩
  calc
    _ ≤ (C m*K*X.big^N m*ρ)/X.b^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hCr1 (zero_le_one.trans hK))
          (pow_le_pow_right₀ hbig hNr1) (pow_nonneg (zero_le_one.trans hbig) _)
          (mul_nonneg (zero_le_one.trans (hC m)) (zero_le_one.trans hK))) hρ
    _ = F m K*X.eps^6*X.big^(m+N m) := by
      unfold ρ F
      exact budget_scale hLg.normal

theorem LowAway.proof : LowAway.Stmt :=
  lowAway_from_inputs localInput localSelectionInput integralInput

end SigmaModel
