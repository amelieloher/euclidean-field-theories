module

public import SigmaModel.Proofs.Spin.Divergence.ExceptionalSet

/-!
# Uniform exceptional-set tail
L3360–L3371. The true input and output window tails absorb their cardinalities
and give the moment estimate at the requested inverse power.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace SigmaModel.SpinDivergence

open Bg SpinPredictionBounds SpinOutput
noncomputable section

theorem bond_count_poly (o : Lattice) (r : ℕ) (K σ : ℝ)
    (_hK : 0 ≤ K) (hσ : 1 ≤ σ) (hr : (r:ℝ) ≤ K*σ^10) :
    ((spinBonds (spinWindow o r)).card:ℝ) ≤ (2*K+1)^4*σ^40 := by
  have h := output_bonds_card o r
  have hh : ((spinBonds (spinWindow o r)).card:ℝ) ≤ (2*(r:ℝ)+1)^4 := by
    exact_mod_cast (by convert h using 1; ring)
  refine hh.trans ?_
  rw [show (2*K+1)^4*σ^40 = ((2*K+1)*σ^10)^4 by ring]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hr,one_le_pow₀ hσ (n := 10)]) _

theorem paired_tail_estimate (a K c C M : ℝ) (p : ℝ≥0)
    (ha : 1 ≤ a) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ b b' σ : ℝ, B₀ ≤ b → B₀ ≤ b' → |b'-b| ≤ K →
      1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
      0 < b ∧ 0 < b' ∧ 1 ≤ Real.log b ∧ 1 ≤ Real.log b' ∧
      ∀ o O : Lattice,
        (((spinBonds (spinWindow o (6*spinRadius a b))).card:ℝ)+1)*
          (C*Real.exp (-c*Real.log b^(3/2:ℝ))) +
        ((spinBonds (spinWindow O (spinOutputRadius a b'))).card:ℝ)*
          (C*Real.exp (-c*Real.log b'^(3/2:ℝ))) ≤ b^(-M*(p:ℝ)) := by
  obtain ⟨J,B₁,hJ,hB₁,hcmp⟩ := strength_comparison a K
  let F := a*(2^10+1)+1
  let H := (12*F+1)^4+1
  let H' := (2*J+1)^4
  have hF : 0 < F := by dsimp only [F]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hH' : 0 < H' := by dsimp only [H']; positivity
  let m := M*(p:ℝ)+1
  have hm : 0 < m := by dsimp only [m]; positivity
  obtain ⟨B₂,hB₂,h₂⟩ := superpolynomial_tail (M := 2*m) hc
    (show 0 < max (H*2^40*C) (H'*4^40*C) by positivity) 40
  let B₀ := max (max B₁ B₂) (max 2 (max K (Real.exp 1)))
  refine ⟨B₀,hB₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro b b' σ hb hb' hdiff hs hu
  have hb₁ : B₁ ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb'₁ : B₁ ≤ b' := (le_max_left _ _).trans ((le_max_left _ _).trans hb')
  have hb₂ : B₂ ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb'₂ : B₂ ≤ b' := (le_max_right _ _).trans ((le_max_left _ _).trans hb')
  have hbpos : 0 < b := zero_lt_one.trans (hB₁.trans_le hb₁)
  have hb'pos : 0 < b' := zero_lt_one.trans (hB₁.trans_le hb'₁)
  have h2b : 2 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have h2b' : 2 ≤ b' := (le_max_left _ _).trans ((le_max_right _ _).trans hb')
  have hl : 1 ≤ Real.log b := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  obtain ⟨hσ,hl',_,_,_,hr'⟩ := hcmp b b' σ hb₁ hb'₁ hdiff hs
  have hKb' : K ≤ b' := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hb'))
  have hbb' : b ≤ b'^2 := by nlinarith [(abs_le.mp hdiff).1]
  have hs' : σ ≤ 4*(1+Real.log b') := by
    have hh := Real.log_le_log hbpos hbb'
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    linarith
  refine ⟨hbpos,hb'pos,hl,hl',fun o O => ?_⟩
  let r := spinRadius a b
  let S' := spinWindow O (spinOutputRadius a b')
  have hr := (radius_scale_bounds a b σ ha (by linarith) hσ (by linarith)).2
  have hcard₀ : ((spinBonds (spinWindow o (6*r))).card : ℝ)+1 ≤ H*σ^40 := by
    have h₀ := bond_count_poly o (6*r) (6*F) σ (by positivity) hσ (by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 6))
    refine (add_le_add h₀ (one_le_pow₀ hσ (n := 40))).trans_eq ?_
    dsimp only [H]
    ring
  have hcard₁ : ((spinBonds S').card:ℝ) ≤ H'*σ^40 :=
    bond_count_poly O (spinOutputRadius a b') J σ (by linarith) hσ hr'
  have h₀ : (((spinBonds (spinWindow o (6*r))).card:ℝ)+1)*
      (C*Real.exp (-c*Real.log b^(3/2:ℝ))) ≤ b^(-2*m) := by
    calc
      _ ≤ H*(2*(1+Real.log b))^40*(C*Real.exp (-c*Real.log b^(3/2:ℝ))) := by
        gcongr
        exact hcard₀.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith : 0 ≤ σ) hu _) hH.le)
      _ = (H*2^40*C)*(1+Real.log b)^40*Real.exp (-c*Real.log b^(3/2:ℝ)) := by ring
      _ ≤ _ := ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))).trans
        (by simpa only [neg_mul] using h₂ b hb₂)
  have h₁ : ((spinBonds S').card:ℝ)*(C*Real.exp (-c*Real.log b'^(3/2:ℝ))) ≤ b'^(-2*m) := by
    calc
      _ ≤ H'*(4*(1+Real.log b'))^40*(C*Real.exp (-c*Real.log b'^(3/2:ℝ))) := by
        gcongr
        exact hcard₁.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith : 0 ≤ σ) hs' _) hH'.le)
      _ = (H'*4^40*C)*(1+Real.log b')^40*Real.exp (-c*Real.log b'^(3/2:ℝ)) := by ring
      _ ≤ _ := ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))).trans
        (by simpa only [neg_mul] using h₂ b' hb'₂)
  have hpow : b'^(-2*m) ≤ b^(-m) := by
    calc
      _ = (b'^2)^(-m) := by rw [← Real.rpow_natCast,← Real.rpow_mul hb'pos.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hbpos hbb' (by linarith)
  have hsum : b^(-2*m)+b'^(-2*m) ≤ b^(-M*(p:ℝ)) := by
    calc
      _ ≤ b^(-m)+b^(-m) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hpow
      _ = 2*b^(-(M*(p:ℝ))-1) := by dsimp only [m]; ring_nf
      _ ≤ _ := by
        rw [sub_eq_add_neg,Real.rpow_add hbpos,Real.rpow_neg hbpos.le (1:ℝ),Real.rpow_one]
        calc
          _ = (2*b⁻¹)*b^(-(M*(p:ℝ))) := by ring
          _ ≤ _ := by rw [show -M*(p:ℝ) = -(M*(p:ℝ)) by ring]
                      exact mul_le_of_le_one_left (by positivity)
                        (by rw [← div_eq_mul_inv]; exact (div_le_one hbpos).mpr h2b)
  exact (add_le_add h₀ h₁).trans hsum

theorem uniform_exceptional_tail (a K c C M : ℝ) (p : ℝ≥0)
    (ha : 1 ≤ a) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hp : 1 ≤ p) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ b b' σ : ℝ, B₀ ≤ b → B₀ ≤ b' → |b'-b| ≤ K →
      1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
      ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
        (T : Periods G) (T' : Periods H) (o O : Lattice)
        (μ : Measure (Config G n × Config H n)),
      let E := fun x : ℝ => ENNReal.ofReal (C*Real.exp (-c*Real.log x^(3/2:ℝ)))
      (∀ e : EdgeOf G, μ {q | Real.log b/3 < Real.sqrt b*‖T.diff q.1 e‖} ≤ E b) →
      (∀ e : EdgeOf H, μ {q | Real.log b'/3 < Real.sqrt b'*‖T'.diff q.2 e‖} ≤ E b') →
      (μ {q | Real.log b/3 < Real.sqrt b*‖(q.1 (T.proj o):Amb n)-q.2 (T'.proj O)‖} ≤ E b) →
      (μ (transferBad T T' o O (spinRadius a b) (spinWindow O (spinOutputRadius a b')) b b'))^
        ((p:ℝ)⁻¹) ≤ ENNReal.ofReal (b^(-M)) := by
  obtain ⟨B₀,hB₀,hpair⟩ := paired_tail_estimate a K c C M p ha hc hC hM hp
  refine ⟨B₀,hB₀,?_⟩
  intro b b' σ hb hb' hdiff hs hu G Ht _ _ n T T' o O μ E h h' hparent
  obtain ⟨hbpos,hb'pos,hl,hl',ht⟩ := hpair b b' σ hb hb' hdiff hs hu
  apply tail_power hbpos (by exact_mod_cast (zero_lt_one.trans_le hp))
  refine (transferBad_measure T T' o O (spinRadius a b) (spinWindow O (spinOutputRadius a b'))
    b b' hbpos hb'pos hl hl' μ (E b) (E b') h h' hparent).trans ?_
  dsimp only [E]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity)
      (by norm_num : (0:ℝ) ≤ 1),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (ht o O)

end

end SigmaModel.SpinDivergence
