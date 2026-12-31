module

public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! Stability of the pole-cleared prediction formula, L849–L861 and L6790–L6802. -/

public section

open scoped Matrix

namespace SigmaModel.Tools.EdgeSide

open FreeStep ObsPrediction

/-- Quantitative subtraction of two quotients using a lower bound on the first divisor. -/
theorem quotient_difference {x y u v : ℂ} {d X Y U : ℝ}
    (hd : 0 < d) (hy : d ≤ ‖y‖) (hv : v ≠ 0)
    (hx : ‖x-u‖ ≤ X) (hyv : ‖y-v‖ ≤ Y) (hu : ‖u/v‖ ≤ U) :
    ‖x/y-u/v‖ ≤ (X+U*Y)/d := by
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (hd.trans_le hy)
  have he : x/y-u/v = ((x-u)-(u/v)*(y-v))/y := by
    field_simp [hy₀,hv]
    ring
  rw [he,norm_div]
  have h : ‖(x-u)-(u/v)*(y-v)‖ ≤ X+U*Y := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add hx (mul_le_mul hu hyv (norm_nonneg _) ((norm_nonneg _).trans hu))
  exact (div_le_div_of_nonneg_right h (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans h) hd hy)

private theorem box_subset {A : ℕ → ℝ} {p : Fin 2 → ℂ}
    (hp : p ∈ momentumBox (7/2) (coarseRate A)) :
    p ∈ momentumBox 4 (1/16) :=
  ⟨fun i => (hp.1 i).trans (by norm_num),
    fun i => (hp.2 i).trans_le ((min_le_left _ _).trans (by norm_num))⟩

/-- Form distances bound the difference of scaled alias denominators on the whole box. -/
theorem denominator_diff {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ₁ κ₂ : Lattice → ℝ} {D : Finset Lattice}
    (H₁ : AliasSetup A F g κ₁ D) (H₂ : AliasSetup A F g κ₂ D)
    {t : ℝ} (hd : FormDistLe κ₁ κ₂ F.rate t) (a : Lattice)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox 4 (1/16)) :
    ‖denominator g κ₁ a p - denominator g κ₂ a p‖ ≤ (g.side : ℝ)^2*t := by
  let k := Bg.aliasMomentum g.mat p a
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast H₁.grid.lawful.side_pos
  have hk : k ∈ Bg.momentumStrip (F.rate/2) := by
    intro i
    have h := alias_im_bound H₁.grid.lawful a (fun i => (hp.2 i).le) i
    have hh := (div_le_iff₀ F.rate_pos).mp H₁.side
    apply h.trans_lt
    rw [div_lt_iff₀ hs]
    nlinarith only [hh]
  have h₁ := waveSymbol_of_sums F.rate_pos H₁.form.decay
  have h₂ := waveSymbol_of_sums F.rate_pos H₂.form.decay
  have hδ := waveSymbol_of_sums F.rate_pos hd
  have he : waveSymbol κ₁ k - waveSymbol κ₂ k = waveSymbol (fun z => κ₁ z-κ₂ z) k := by
    unfold waveSymbol
    simp only [Complex.ofReal_sub, sub_mul]
    exact ((h₁.2.1 k hk).of_norm.tsum_sub (h₂.2.1 k hk).of_norm).symm
  change ‖(g.side : ℂ)^2*waveSymbol κ₁ k - (g.side : ℂ)^2*waveSymbol κ₂ k‖ ≤ _
  rw [← mul_sub,he,norm_mul,norm_pow]
  simp only [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hδ.1.2.2 k hk) (sq_nonneg _)

private theorem inverse_difference {y v : ℂ} {t : ℝ}
    (hy : (1:ℝ)/8 ≤ ‖y‖) (hv : (1:ℝ)/8 ≤ ‖v‖) (h : ‖y-v‖ ≤ t) :
    ‖y⁻¹-v⁻¹‖ ≤ 64*t := by
  have hv₀ : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv)
  have hb : ‖(1:ℂ)/v‖ ≤ 8 := by
    rw [norm_div, norm_one, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hv)]
    linarith
  have hh := quotient_difference (x := 1) (u := 1) (X := 0)
    (by norm_num : 0 < (1:ℝ)/8) hy hv₀ (by simp) h hb
  simpa only [one_div] using hh.trans_eq (by ring)

private theorem remainder_diff {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ₁ κ₂ : Lattice → ℝ} {D : Finset Lattice}
    (H₁ : AliasSetup A F g κ₁ D) (H₂ : AliasSetup A F g κ₂ D)
    {t : ℝ} (hd : FormDistLe κ₁ κ₂ F.rate t)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox 4 (1/16)) :
    ‖remainder g κ₁ D p - remainder g κ₂ D p‖ ≤
      (64*(g.side : ℝ)^2*t)*(Real.exp 1 ^ 2 * max (A 0) 0) := by
  classical
  let w a := amplitudeProduct g (Bg.aliasMomentum g.mat p a)
  have ht : 0 ≤ t := by simpa using hd ∅
  unfold remainder
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ D.erase 0, ‖w a / denominator g κ₁ a p - w a / denominator g κ₂ a p‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ D.erase 0, ‖w a‖*(64*(g.side : ℝ)^2*t) := by
      apply Finset.sum_le_sum
      intro a ha
      have h₁ := H₁.off a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) p hp
      have h₂ := H₂.off a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) p hp
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((inverse_difference h₁ h₂ (denominator_diff H₁ H₂ hd a hp)).trans_eq (by ring))
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      conv_rhs => rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => norm_nonneg _)).trans ?_
      rw [← Finset.sum_coe_sort D]
      exact sum_amplitudeProduct_norm H₁.grid H₁.digits (fun i => (hp.2 i).le)

private theorem cleared_diff {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ₁ κ₂ : Lattice → ℝ} {D : Finset Lattice}
    (H₁ : AliasSetup A F g κ₁ D) (H₂ : AliasSetup A F g κ₂ D)
    {t : ℝ} (hd : FormDistLe κ₁ κ₂ F.rate t)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox 4 (1/16)) :
    ‖cleared g κ₁ D p - cleared g κ₂ D p‖ ≤
      ((g.side : ℝ)^2*(1+8*(Real.exp 1^2*max (A 0) 0)) +
        51*64*(g.side : ℝ)^2*(Real.exp 1^2*max (A 0) 0))*t := by
  have ht : 0 ≤ t := by simpa using hd ∅
  have hD := denominator_diff H₁ H₂ hd 0 hp
  have hR := remainder_diff H₁ H₂ hd hp
  have hb := remainder_bound H₁.grid H₁.digits hp (fun a ha h => H₁.off a ha h p hp)
  have hP := (H₂.principal p (norm_le_five hp)).2
  unfold cleared
  rw [add_sub_add_left_eq_sub, show denominator g κ₁ 0 p * remainder g κ₁ D p -
      denominator g κ₂ 0 p * remainder g κ₂ D p =
      (denominator g κ₁ 0 p-denominator g κ₂ 0 p)*remainder g κ₁ D p +
      denominator g κ₂ 0 p*(remainder g κ₁ D p-remainder g κ₂ D p) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  exact (add_le_add (mul_le_mul hD hb (norm_nonneg _) (by positivity))
    (mul_le_mul hP hR (norm_nonneg _) (by norm_num))).trans_eq (by ring)

private theorem wave_on_block {A : ℕ → ℝ} {g : StepGrid} (hg : g.IsRegular A)
    {q : Fin 2 → ℂ} (hq : ∀ i, |(q i).im| ≤ 2*(1/16)/(g.side : ℝ))
    {x : Lattice} (hx : x ∈ g.block) :
    ‖Bg.latticeWave q x‖ ≤ Real.exp 1 := by
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
  refine (wave_tilt_norm hq x).trans (Real.exp_le_exp.mpr ?_)
  have hcoord (i : Fin 2) : |(x i : ℝ)| ≤ 2*(g.side : ℝ) := by
    exact_mod_cast ObsGrid.site_coord_abs_le hg.lawful hx i
  unfold latticeSize
  rw [Fin.sum_univ_two, div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith only [hcoord 0, hcoord 1, hs]

private theorem adjoint_amplitude_bound {A : ℕ → ℝ} {g : StepGrid}
    (hg : g.IsRegular A) {p : Fin 2 → ℂ} (hp : p ∈ momentumBox 4 (1/16)) (a : Lattice) :
    ‖amplitude g (-Bg.aliasMomentum g.mat p a)‖ ≤ Real.exp 1 := by
  unfold amplitude Bg.blockAmplitude
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x : g.block, g.weight x * Real.exp 1 := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hg x)]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg x)
      exact wave_on_block hg (fun i => by
        simpa only [Pi.neg_apply, Complex.neg_im, abs_neg] using
          alias_im_bound hg.lawful a (fun i => (hp.2 i).le) i) x.property
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_coe_sort g.block, weight_sum hg, one_mul]

private theorem amplitude_diff {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ₁ κ₂ : Lattice → ℝ} {D : Finset Lattice}
    (H₁ : AliasSetup A F g κ₁ D) (H₂ : AliasSetup A F g κ₂ D)
    {t C : ℝ} (hd : FormDistLe κ₁ κ₂ F.rate t) (hC : 0 ≤ C)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox (7/2) (coarseRate A))
    (hcd : ‖cleared g κ₁ D p-cleared g κ₂ D p‖ ≤ C*t) (a : Lattice) (ha : a ∈ D) :
    ‖predAmplitude g κ₁ D p a-predAmplitude g κ₂ D p a‖ ≤
      (32*32*Real.exp 1*C + 8*Real.exp 1*32*((g.side : ℝ)^2+1632*C) +
        1632*64*Real.exp 1*(g.side : ℝ)^2)*t := by
  have ht : 0 ≤ t := by simpa using hd ∅
  have hp' := box_subset hp
  have h₁ := quotient_on_box H₁.grid H₁.form H₁.side H₁.digits H₁.off
    (fun z hz => (H₁.principal z hz).2)
  have h₂ := quotient_on_box H₂.grid H₂.form H₂.side H₂.digits H₂.off
    (fun z hz => (H₂.principal z hz).2)
  have hz : cleared g κ₂ D p ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h₂.1 p hp))
  let w := amplitude g (-Bg.aliasMomentum g.mat p a)
  have hw : ‖w‖ ≤ Real.exp 1 := adjoint_amplitude_bound H₁.grid hp' a
  by_cases ha₀ : a = 0
  · have hb : ‖w / cleared g κ₂ D p‖ ≤ 32*Real.exp 1 := by
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (h₂.1 p hp))]
      refine hw.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left (h₂.1 p hp) (Real.exp_pos 1).le]
    simp only [predAmplitude, ite_eq_left ha₀]
    have h := quotient_difference (x := w) (u := w) (X := 0)
      (by norm_num : 0 < (1:ℝ)/32) (h₁.1 p hp) hz (by simp) hcd hb
    exact h.trans (by
      have hpos : 0 ≤ 8*Real.exp 1*32*((g.side : ℝ)^2+1632*C)*t := by positivity
      have hpos' : 0 ≤ 1632*64*Real.exp 1*(g.side : ℝ)^2*t := by positivity
      linarith only [hpos,hpos']
      )
  · let y₁ := denominator g κ₁ a p
    let y₂ := denominator g κ₂ a p
    let q₁ := quotientSymbol g κ₁ D p
    let q₂ := quotientSymbol g κ₂ D p
    have hq : ‖q₁-q₂‖ ≤ 32*((g.side : ℝ)^2+1632*C)*t := by
      have h := quotient_difference (by norm_num : 0 < (1:ℝ)/32) (h₁.1 p hp) hz
        (denominator_diff H₁ H₂ hd 0 hp') hcd (h₂.2.2 p hp)
      exact h.trans_eq (by ring)
    have hy₁ : 1/8 ≤ ‖y₁‖ := H₁.off a ha ha₀ p hp'
    have hy₂ : 1/8 ≤ ‖y₂‖ := H₂.off a ha ha₀ p hp'
    have hdiv : ‖w/y₁‖ ≤ 8*Real.exp 1 := by
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hy₁)]
      refine hw.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hy₁ (Real.exp_pos 1).le]
    have hdv : ‖w/y₁-w/y₂‖ ≤ 64*Real.exp 1*(g.side : ℝ)^2*t := by
      rw [div_eq_mul_inv,div_eq_mul_inv,← mul_sub,norm_mul]
      exact (mul_le_mul hw (inverse_difference hy₁ hy₂ (denominator_diff H₁ H₂ hd a hp'))
        (norm_nonneg _) (Real.exp_pos 1).le).trans_eq (by ring)
    simp only [predAmplitude, ite_eq_right ha₀]
    change ‖q₁*(w/y₁)-q₂*(w/y₂)‖ ≤ _
    rw [show q₁*(w/y₁)-q₂*(w/y₂) =
      (q₁-q₂)*(w/y₁)+q₂*(w/y₁-w/y₂) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    refine (add_le_add (mul_le_mul hq hdiv (norm_nonneg _) (by positivity))
      (mul_le_mul (h₂.2.2 p hp) hdv (norm_nonneg _) (by norm_num))).trans ?_
    have hpos : 0 ≤ 32*32*Real.exp 1*C*t := by positivity
    linarith only [hpos]

/-- There is a Lipschitz constant for the prediction symbol at each fixed side,
on the same complex box as the two individual symbols. -/
theorem predSymbol_difference_bound (A : ℕ → ℝ) (F : FormClass) (ℓ : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {g : StepGrid} {κ₁ κ₂ : Lattice → ℝ} {D : Finset Lattice},
      AliasSetup A F g κ₁ D → AliasSetup A F g κ₂ D →
      g.side = ℓ → ∀ t : ℝ, FormDistLe κ₁ κ₂ F.rate t →
      ∀ x ∈ g.block, ∀ p ∈ momentumBox (7/2) (coarseRate A),
      ‖predSymbol g κ₁ D [] x p-predSymbol g κ₂ D [] x p‖ ≤ M*t := by
  let C := (ℓ : ℝ)^2*(1+8*(Real.exp 1^2*max (A 0) 0)) +
    51*64*(ℓ : ℝ)^2*(Real.exp 1^2*max (A 0) 0)
  let V := 32*32*Real.exp 1*C + 8*Real.exp 1*32*((ℓ : ℝ)^2+1632*C) +
    1632*64*Real.exp 1*(ℓ : ℝ)^2
  refine ⟨1+(ℓ : ℝ)^2*V*Real.exp 1, by dsimp [V,C]; positivity, ?_⟩
  intro g κ₁ κ₂ D H₁ H₂ hside t hd x hx p hp
  have ht : 0 ≤ t := by simpa using hd ∅
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hcd : ‖cleared g κ₁ D p-cleared g κ₂ D p‖ ≤ C*t := by
    simpa only [hside,C] using cleared_diff H₁ H₂ hd (box_subset hp)
  have hterm (a : Lattice) (ha : a ∈ D) :
      ‖(predAmplitude g κ₁ D p a-predAmplitude g κ₂ D p a)*
        Bg.latticeWave (Bg.aliasMomentum g.mat p a) x‖ ≤ V*t*Real.exp 1 := by
    rw [norm_mul]
    have h := amplitude_diff H₁ H₂ hd hC hp hcd a ha
    rw [hside] at h
    exact mul_le_mul h (wave_on_block H₁.grid
      (alias_im_bound H₁.grid.lawful a (fun i => ((box_subset hp).2 i).le)) hx)
      (norm_nonneg _) (by positivity)
  have hdet : g.matᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact grid_det_ne H₁.grid.lawful
  have hcard : D.card = ℓ^2 := by
    rw [(Bg.GridDigits.proof g.matᵀ hdet).2 D H₁.digits,
      Matrix.det_transpose, grid_det H₁.grid.lawful, hside]
    simp
  simp only [predSymbol, waveDiff, List.map_nil,List.prod_nil,mul_one,
    ← Finset.sum_sub_distrib, ← sub_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
  linarith only [ht]

end SigmaModel.Tools.EdgeSide
