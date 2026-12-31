module

public import Phi44Eps.Statements.S17.FastPart
public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.Closed.ProofsGoodRateBounds
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Noise.Bounds
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Induction.Settings
import Phi44Eps.Proofs.S17.Junction.Reduction
import Phi44Eps.Proofs.S17.Long.Inputs

/-!
# The upper junction

Steps 1 and 2 of the proof of Proposition 17.8 (paper `paper/phi44eps.tex`, lines 7366–7426): `N_R ≤ C (Λ^{αk} a + Λ⁻¹ sup N_s)` for `R = Λ^k ℓ`, from the bound e.junc.cell for one cell.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Junction

private theorem setting_holds (K : GoodTorusConstants) : ForJunctionSettings K fun _ M Rmax => 2 ≤ M.s₀ ∧ Rmax ≤ M.N :=
  ⟨2, .of_forall fun _ => .of_forall fun _ _ h => ⟨1, one_pos, fun _ _ hM => ⟨h.trans hM.Rstar_le, hM.good.le_side⟩⟩⟩

/-- `log Λ ≤ Λ/(20k)`, from `Λ^{10k} ≤ e^{Λ/2}`. -/
private theorem log_bound {k Λ : ℝ} (hΛ : 0 < Λ) (h : Λ ^ (10 * k) ≤ Real.exp (Λ / 2)) : 20 * (k * Real.log Λ) ≤ Λ := by
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hΛ _) h
  rw [Real.log_rpow hΛ, Real.log_exp] at h1
  linarith

/-- The factor of the static growth from `Λ⁻²R` to `R` is absolute. -/
private theorem growth_factor {Λ C g : ℝ} (hΛ : 1 ≤ Λ) (hC : 0 < C) (hg : g ≤ Λ⁻¹) (hl : 20 * Real.log Λ ≤ Λ) : (Λ ^ 2) ^ (C * g) ≤ Real.exp C := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have h2 : Real.log Λ * g ≤ 1 / 20 := by
    calc Real.log Λ * g ≤ (Λ / 20) * Λ⁻¹ := (mul_le_mul_of_nonneg_left hg h1).trans (mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 hΛ0).le)
      _ = 1 / 20 := by field_simp
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h2 hC.le, hC]

/-- `log(1 + (R/r_*)^{1/4}) ≤ Λ`. -/
private theorem log_scale_le {k Λ y : ℝ} (hk : 1 ≤ k) (hΛ : 2 ≤ Λ) (hy0 : 0 < y) (hy : y ≤ Λ ^ k) (hl : 20 * (k * Real.log Λ) ≤ Λ) : Real.log (1 + y ^ (1 / 4 : ℝ)) ≤ Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : 1 ≤ Λ ^ k := Real.one_le_rpow (by linarith) (by linarith)
  have h2 : y ^ (1 / 4 : ℝ) ≤ Λ ^ k :=
    (Real.rpow_le_rpow hy0.le hy (by norm_num)).trans ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have h3 : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy0 _
  calc _ ≤ Real.log (2 * Λ ^ k) := Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + k * Real.log Λ := by rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow hΛ0]
    _ ≤ Λ := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]

/-- `s₀^α Λ^{2αk} ≤ R^α` if `e^{2Λ}s₀ ≤ R`. -/
private theorem start_small {s R Λ k α : ℝ} (hs : 0 < s) (hΛ : 1 ≤ Λ) (hk : 0 ≤ k) (hα : 1 ≤ α) (hα2 : α ≤ 2) (hR : Real.exp (2 * Λ) * s ≤ R) (h : Λ ^ (10 * k) ≤ Real.exp (Λ / 2)) :
    s ^ α * ((Λ ^ k) ^ α) ^ 2 ≤ R ^ α := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : ((Λ ^ k) ^ α) ^ 2 ≤ Real.exp (2 * Λ) ^ α := by
    calc ((Λ ^ k) ^ α) ^ 2 = Λ ^ (2 * (k * α)) := by rw [← Real.rpow_mul hΛ0.le, ← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]; congr 1; push_cast; ring
      _ ≤ Λ ^ (10 * k) := Real.rpow_le_rpow_of_exponent_le hΛ (by nlinarith only [hk, hα2])
      _ ≤ Real.exp (2 * Λ * α) := h.trans (Real.exp_le_exp.2 (by nlinarith only [hΛ, hα]))
      _ = _ := by rw [Real.exp_mul]
  calc _ ≤ s ^ α * Real.exp (2 * Λ) ^ α := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs.le _)
    _ = (Real.exp (2 * Λ) * s) ^ α := by rw [Real.mul_rpow (Real.exp_pos _).le hs.le, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hR (by linarith)

private theorem upper_junction (h1 : Phi44Eps.UpperJunctionCell.Stmt) : Phi44Eps.UpperJunction.Stmt := by
  intro K
  obtain ⟨m, hm, Cd, hCd, hd⟩ := SmoothGrad.exists_d_inv_bounds
  obtain ⟨c₁, ⟨⟨Ca, hCa, g₁, hg₁, H₁⟩, ⟨Cs, hCs, g₂, hg₂, H₂⟩, ⟨Cg, hCg, g₃, hg₃, H₃⟩⟩, hc₁⟩ :=
    (((obsMass K).and ((costStart K).and (costGrowth K))).and self_mem_nhdsWithin).exists
  obtain ⟨C₀, hC₀, H₄⟩ := goodRateBounds K
  set D := 1 + m⁻¹ + Cd + Ca with hD
  set G := Cg * Real.exp Cg with hG
  have hm' := inv_pos.2 hm
  have hG0 : 0 < G := by positivity
  have hD1 : 1 ≤ D := by linarith
  refine ⟨1800 * D ^ 4 + 9 * G + 3145728 * D ^ 2, by positivity, ?_⟩
  have F := ((setting_holds K).and ((Induction.obs_to_junction hg₁ H₁).and ((Induction.obs_to_junction hg₂ H₂).and ((Induction.obs_to_junction hg₃ H₃).and (H₄.and (h1 K)))))).with_conditions 0
    fun _ => 20
  refine F.mono ?_
  rintro J M Rmax ⟨⟨hk1, hk, -, hΛ20, hpow⟩, ⟨hs2, hside⟩, ⟨hM, hg0, F₁⟩, ⟨-, -, F₂⟩, ⟨-, -, F₃⟩, F₄, F₅⟩ T κ hT hgood
  have hκ : 0 < κ := by linarith [hgood.rate_pos]
  obtain ⟨r1, r2, -, -⟩ := F₄ T κ hT (.inr hgood)
  have hk2 : 2 ≤ J.k := by
    unfold junctionC₄ junctionC₃ at hk
    linarith
  have hΛ0 : 0 < J.Λ := by linarith
  have hΛ1 : 1 ≤ J.Λ := by linarith
  have h0 := hM.s₀_pos
  have hα := LongLengths.alpha_bounds hM
  have hlog := log_bound hΛ0 hpow
  have hlog1 : 20 * Real.log J.Λ ≤ J.Λ := by nlinarith only [hlog, hk1, Real.log_nonneg hΛ1]
  have hexp : 4 ≤ Real.exp (2 * J.Λ) := by linarith [Real.add_one_le_exp (2 * J.Λ)]
  have hℓ4 : 4 * M.s₀ ≤ M.length (.ofReal T) κ := (mul_le_mul_of_nonneg_right hexp h0.le).trans r1
  have hℓ : 0 < M.length (.ofReal T) κ := by linarith
  have hΛk : J.Λ ^ (2 : ℕ) ≤ J.Λ ^ J.k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hΛ1 (by exact_mod_cast hk2)
  have hΛk1 : 1 ≤ J.Λ ^ J.k := Real.one_le_rpow hΛ1 (by linarith)
  have eR : M.farLength J T κ = J.Λ ^ J.k * M.length (.ofReal T) κ := rfl
  have hℓR : M.length (.ofReal T) κ ≤ M.farLength J T κ := eR ▸ le_mul_of_one_le_left hℓ.le hΛk1
  have hR4 : 4 * M.s₀ ≤ M.farLength J T κ := hℓ4.trans hℓR
  have hR0 : 0 < M.farLength J T κ := by linarith
  have hRT : M.farLength J T κ ≤ T := by
    have h := mul_le_mul_of_nonneg_left r2 (Real.rpow_nonneg hΛ0.le J.k)
    rwa [← mul_assoc, ← Real.rpow_add hΛ0, add_neg_cancel, Real.rpow_zero, one_mul] at h
  have hRm := hRT.trans hT
  have eq : M.farLength J T κ / M.length (.ofReal T) κ = J.Λ ^ J.k := by rw [eR, mul_div_cancel_right₀ _ hℓ.ne']
  obtain ⟨-, -, -, a1, a2, -⟩ := lengthSlopes M hM (.ofReal T) (ENNReal.ofReal_le_ofReal (hR4.trans hRT)) κ hκ
  have hp1 : 1 ≤ (J.Λ ^ J.k) ^ M.α := Real.one_le_rpow hΛk1 (by linarith)
  have epow : (J.Λ ^ J.k) ^ M.α = J.Λ ^ (M.α * J.k) := by rw [← Real.rpow_mul hΛ0.le, mul_comm]
  change M.cost (M.farLength J T κ) ≤ _ * (_ + _ * ⨆ s ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ), M.cost s)
  rcases eq_or_ne (⨆ s ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ), M.cost s) ⊤ with hS | hS
  · rw [hS, ENNReal.mul_top (by simpa using hΛ0), add_top, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  set S := (⨆ s ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ), M.cost s).toReal with hSdef
  have eS : (⨆ s ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ), M.cost s) = .ofReal S := (ENNReal.ofReal_toReal hS).symm
  have hcost (t : ℝ) (ht : t ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ)) : M.cost t ≤ .ofReal S := eS ▸ le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (4 * M.s₀) (M.farLength J T κ)) => M.cost s) t ht
  have hslow : 0 < M.slowLength J T κ := mul_pos (Real.rpow_pos_of_pos hΛ0 _) hℓ
  have hθ (r : ℝ) (hr : M.s₀ ≤ r) : M.θ⁻¹ ≤ D * r ^ M.α :=
    (SmoothGrad.inv_θ_le hCd (fun R hR => (hd M hM R hR).2) hM hr).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))
  have I : PairingInputs M J T κ D S (J.Λ ^ (-5 : ℝ)) J.Λ :=
    { adm := hM
      rate_pos := hκ
      D_ge := hD1
      S_nonneg := ENNReal.toReal_nonneg
      X_nonneg := Real.rpow_nonneg hΛ0.le _
      start_le := hR4
      two_le := by linarith
      side := hRm.trans hside
      slow_pos := hslow
      length_pos := hℓ
      invMob_eq := a2
      d_le := fun t ht => ⟨NoiseLayer.d_nonneg hM ht, by
        have htα := Real.rpow_pos_of_pos ht M.α
        have h2 : M.d t ≤ (m * t ^ M.α)⁻¹ := by
          rw [← inv_inv (M.d t)]
          exact inv_anti₀ (mul_pos hm htα) (hd M hM t ht).1
        refine h2.trans ?_
        rw [mul_inv, Real.rpow_neg ht.le]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 htα.le)⟩
      θ_le := hθ _ (by linarith)
      θ_start := by
        rw [eq]
        have h2 := start_small (k := J.k) (α := M.α) h0 hΛ1 (by linarith) (by linarith) (by linarith) (r1.trans hℓR) hpow
        calc _ ≤ D * M.s₀ ^ M.α * ((J.Λ ^ J.k) ^ M.α) ^ 2 := mul_le_mul_of_nonneg_right (hθ _ le_rfl) (sq_nonneg _)
          _ = D * (M.s₀ ^ M.α * ((J.Λ ^ J.k) ^ M.α) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
      chi_le := by
        obtain ⟨-, b1, b2⟩ := F₁ (M.farLength J T κ) (by linarith) hRm
        have h2 : M.chi (.ofReal (M.farLength J T κ)) ≤ ∑ x, M.cov (.ofReal (M.farLength J T κ)) x 0 * Real.exp (8 * c₁ * torusNorm x / M.farLength J T κ) := by
          refine Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (b1 x) (Real.one_le_exp ?_)
          have h3 : 0 ≤ torusNorm x := norm_nonneg _
          have h4 : 0 < c₁ := hc₁
          positivity
        exact h2.trans (b2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR0.le _)))
      one_le := by
        rw [eq]
        exact one_le_mul_of_one_le_of_one_le hp1 a1
      ratio_ge := by rwa [eq]
      log_le := by
        refine log_scale_le hk1 (by linarith) (div_pos hR0 hslow) ?_ hlog
        rw [div_le_iff₀ hslow, eR]
        refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hℓ.le (Real.one_le_rpow hΛ1 ?_)) (by linarith)
        unfold junctionC₃
        linarith
      cost_le := hcost
      start := F₂.1
      cell := fun h v x₀ e1 e2 e3 s hs => (F₅ T κ hT hgood h v x₀ e1 e2 e3 s hs).2 }
  -- the static growth from `Λ⁻²R` to `R`
  have hgrow (h v : M.Fld) : M.costOf (.ofReal (M.farLength J T κ)) h (M.smooth (M.farLength J T κ) *ᵥ v) ≤
      .ofReal (G * S * (M.farLength J T κ ^ (2 * M.α) * ∑ x, (1 + J.Λ⁻¹ * M.size (M.farLength J T κ) x h) * v x ^ 2)) := by
    set R := M.farLength J T κ
    have hr0 : 0 < R / J.Λ ^ 2 := by positivity
    have hr : M.length (.ofReal T) κ ≤ R / J.Λ ^ 2 := by
      rw [le_div_iff₀ (by positivity), eR, mul_comm]
      exact mul_le_mul_of_nonneg_right hΛk hℓ.le
    have hrR : R / J.Λ ^ 2 ≤ R := div_le_self hR0.le (one_le_pow₀ hΛ1)
    have q0 := (F₃ (R / J.Λ ^ 2) R (hℓ4.trans hr) hrR hRm).1 h v
    have e1 : R / (R / J.Λ ^ 2) = J.Λ ^ 2 := by field_simp
    have e2 : R / J.Λ ^ 2 / R = (J.Λ ^ 2)⁻¹ := by field_simp
    rw [e1, e2] at q0
    have hgbar : J.gbar ≤ J.Λ⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hΛ1 (by nlinarith only [hk1])
    have q1 : Cg * (J.Λ ^ 2) ^ (Cg * J.gbar) ≤ G := mul_le_mul_of_nonneg_left (growth_factor hΛ1 hCg hgbar hlog1) hCg.le
    have q2 : ((J.Λ ^ 2)⁻¹ : ℝ) ^ ((3 - M.α) / 2) ≤ J.Λ⁻¹ := by
      rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hΛ0).le]
      refine (Real.rpow_le_rpow_of_exponent_ge (inv_pos.2 hΛ0) (inv_le_one_of_one_le₀ hΛ1) ?_).trans_eq (Real.rpow_one _)
      push_cast
      linarith
    refine q0.trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hG0.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul hG0.le]
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal q1) (hcost _ ⟨hℓ4.trans hr, hrR⟩)) (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (Real.rpow_nonneg hR0.le _)
    have h3 : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR0.le x h)
    linarith [mul_le_mul_of_nonneg_right q2 h3]
  refine (cost_le_of_inputs I hG0.le hΛ0 hgrow).trans ?_
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hΛi := inv_pos.2 hΛ0
  rw [eS, ← ENNReal.ofReal_mul hΛi.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), eq, epow]
  refine ENNReal.ofReal_le_ofReal ?_
  have hX : J.Λ ^ 2 * J.Λ ^ (-5 : ℝ) ≤ J.Λ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hΛ0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hΛ1 (by norm_num)
  have hP : 0 ≤ J.Λ ^ (M.α * J.k) * M.invMob (.ofReal T) κ := mul_nonneg (Real.rpow_nonneg hΛ0.le _) (by linarith)
  set P := J.Λ ^ (M.α * J.k) * M.invMob (.ofReal T) κ
  have w1 : 3145728 * D ^ 2 * J.Λ ^ 2 * J.Λ ^ (-5 : ℝ) * S ≤ 3145728 * D ^ 2 * J.Λ⁻¹ * S := by
    rw [mul_assoc (3145728 * D ^ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) hS0
  have w2 : 0 ≤ (9 * G + 3145728 * D ^ 2) * P := by positivity
  have w3 : 0 ≤ 1800 * D ^ 4 * (J.Λ⁻¹ * S) := by positivity
  linarith

end Phi44Eps.Proofs.Junction

/-- **The upper junction** (Steps 1 and 2 of Proposition 17.8, lines 7366–7426). -/
theorem Phi44Eps.Proofs.upperJunction_of (h1 : Phi44Eps.UpperJunctionCell.Stmt) (_h2 : Phi44Eps.FastPartAtLongLengths.Stmt) (_h3 : Phi44Eps.SharpLowerJunction.partFast.Stmt)
    (_h4 : Phi44Eps.SharpLowerJunction.partResponse.Stmt) : Phi44Eps.UpperJunction.Stmt :=
  Phi44Eps.Proofs.Junction.upper_junction h1
