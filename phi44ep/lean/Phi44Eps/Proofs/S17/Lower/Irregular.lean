module

public import Phi44Eps.Proofs.S17.Lower.Basic
import Phi44Eps.Proofs.S17.Lower.Envelope
import Phi44Eps.Proofs.S17.Lower.Scalars
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# The bound without a gain, and the irregular pairs

Paper `paper/phi44eps.tex`, Step 1, lines 6980–6990, and Step 5, lines 7062–7075. Let `q ≥ 2` be the power `𝒫^{1/(4N₃)}`. Where `ς_{s,x₀}(h_s) ≥ q` the weight gains `q^{-1/2}`, and `a̲ ≤ C 𝒫^{Cḡ} ≤ C q^{1/2}` (`largeSize_le`). At the
sites with `|x-x₀| > q²R/2` the flux is small (`farSites_le`), since `R/s₀ ≤ 4 e^{Λ_s} 𝒫` and `Λ_s ≤ q`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {c₁ C₀ A Rmax T R κ s q : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

/-- (e.junc.nogain). -/
theorem lintegral_grad_le (cx : Ctx c₁ C₀ A C J M Rmax T R κ b) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) :
    ∫⁻ k, .ofReal (sqNorm (visGrad M s R h κ b k)) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (C.pos ^ 2 * (envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s)) :=
  (lintegral_sqNorm_grad_le cx.inputs (by linarith [cx.s₀_pos]) hsR cx.le_R cx.κ_pos cx.b_nonneg).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cx.slowEnergy_le hs) (sq_nonneg _)))

/-- `𝒬_s² ≤ C a̲ ℬ²`. -/
theorem gradSq_le_env (cx : Ctx c₁ C₀ A C J M Rmax T R κ b) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) :
    gradSq M R h κ x₀ b s ≤ .ofReal (C.pos ^ 2 * (envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s)) := by
  refine le_trans (lintegral_mono fun k => ENNReal.ofReal_le_ofReal ?_) (lintegral_grad_le (x₀ := x₀) cx hs hsR)
  have hς : 1 ≤ M.size s x₀ k := one_le_obsSize (by linarith [cx.s₀_pos]) _ _
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun x _ => sq_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_rpow hς (by norm_num)))

open Classical in
/-- The event `ς_{s,x₀}(h_s) ≥ q` (lines 7065–7067). -/
theorem largeSize_le (cx : Ctx c₁ C₀ A C J M Rmax T R κ b) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hq : 1 ≤ q) (hE : envAt J M T κ s ≤ C₀ * C.growth * C.start * q ^ (1 / 2 : ℝ)) :
    ∫⁻ k, .ofReal (if q ≤ M.size s x₀ k then (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * sqNorm (visGrad M s R h κ b k) else 0) ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal (C.pos ^ 2 * (C₀ * C.growth * C.start) * bSq c₁ J M T R h κ x₀ b s) := by
  have hq0 : 0 < q := by linarith
  have hw : 0 < q ^ (1 / 2 : ℝ) := by positivity
  have hB := cx.bSq_nonneg (h := h) (x₀ := x₀) hs
  have h1 (k : M.Fld) : ENNReal.ofReal (if q ≤ M.size s x₀ k then (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * sqNorm (visGrad M s R h κ b k) else 0) ≤ .ofReal (q ^ (1 / 2 : ℝ))⁻¹ * .ofReal (sqNorm (visGrad M s R h κ b k)) := by
    have hn : 0 ≤ sqNorm (visGrad M s R h κ b k) := Finset.sum_nonneg fun x _ => sq_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h2
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hw (Real.rpow_le_rpow hq0.le h2 (by norm_num))) hn
    · positivity
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_grad_le (x₀ := x₀) cx hs hsR) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (q ^ (1 / 2 : ℝ))⁻¹ * (C.pos ^ 2 * (C₀ * C.growth * C.start * q ^ (1 / 2 : ℝ) * bSq c₁ J M T R h κ x₀ b s)) := by gcongr
    _ = _ := by field_simp

private theorem far_sites_scalar (N : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ q L : ℝ, 0 ≤ q → L ≤ q → Real.exp (7 * L) * q ^ (28 * N) * Real.exp (-(c * (q ^ 2 / 4))) ≤ K := by
  obtain ⟨S, hS, H⟩ := pow_mul_exp_le (14 * N) (show 0 < c / 8 by positivity)
  refine ⟨Real.exp (98 / c) * S, by positivity, fun q L hq hL => ?_⟩
  have h1 := H (q ^ 2) (sq_nonneg q)
  have h2 : 7 * L - c * (q ^ 2 / 4) ≤ 98 / c - c / 8 * q ^ 2 := by
    have h3 : 0 ≤ (c * q - 28) ^ 2 / (8 * c) := by positivity
    have h4 : (c * q - 28) ^ 2 / (8 * c) = c / 8 * q ^ 2 - 7 * q + 98 / c := by
      field_simp
      ring
    linarith
  calc _ = q ^ (28 * N) * Real.exp (7 * L - c * (q ^ 2 / 4)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ q ^ (28 * N) * Real.exp (98 / c - c / 8 * q ^ 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
    _ = Real.exp (98 / c) * ((q ^ 2) ^ (14 * N) * Real.exp (-(c / 8 * q ^ 2))) := by
        rw [sub_eq_add_neg, Real.exp_add, ← pow_mul, show 2 * (14 * N) = 28 * N by ring]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- The sites with `|x-x₀| > q²R/2` (lines 7069–7075). -/
theorem farSites_le (C : Consts) (hC : C.Pos) (c₁ : ℝ) (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A Rmax T R κ s q : ℝ) (J : JunctionConstants) (M : ObsModel) (h b : M.Fld) (x₀ : TorusSite M.N), Ctx c₁ C₀ A C J M Rmax T R κ b → 32 * C.growth ≤ A → 1 ≤ A → 4 * M.s₀ ≤ s → s ≤ R →
      2 ≤ q → logScale J M T R κ s ≤ q → sbar M T κ s / (4 * M.s₀) = q ^ (4 * N) →
      ∑ x with 2 * (q ^ 2 / 4) * R < torusNorm (x - x₀), ∫⁻ k, .ofReal (visGrad M s R h κ b k x ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ ENNReal.ofReal (K * bSq c₁ J M T R h κ x₀ b s) := by
  obtain ⟨S, hS, HS⟩ := far_sites_scalar N (show 0 < c₁ / 32 by positivity)
  have p1 := hC.pos
  have p2 := hC.tail
  have p3 := hC.growth
  have p4 := hC.start
  have p5 : 0 < C₀ := by linarith
  have p6 := TestVector.heatConst_pos
  set g := C₀ * C.growth * C.start with hg
  have hg0 : 0 < g := by positivity
  refine ⟨C.pos ^ 2 * ((4 ^ 5 * C.tail * g ^ 2 + TestVector.heatConst * g) * S), by positivity, fun A Rmax T R κ s q J M h b x₀ cx hA hA1 hs hsR hq hLq hP => ?_⟩
  have h0 := cx.s₀_pos
  have hR0 := cx.R_pos
  have hb0 := cx.sbar_pos hs
  have hB := cx.bSq_nonneg (h := h) (x₀ := x₀) hs
  have ha : 1 ≤ q ^ 2 / 4 := by nlinarith
  refine (lintegral_far_grad_le p2.le cx.inputs (by linarith) hsR cx.le_R (cx.R_le.trans cx.T_le) cx.κ_pos cx.κ_le cx.b_nonneg x₀ ha).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (C.pos ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set B := bSq c₁ J M T R h κ x₀ b s
  set L := logScale J M T R κ s
  set Y := R / (4 * M.s₀) with hY
  have hY1 : 1 ≤ Y := (one_le_div (by linarith)).2 cx.le_R
  have hYL : Y ≤ Real.exp L * q ^ (4 * N) := by
    calc Y = R / sbar M T κ s * (sbar M T κ s / (4 * M.s₀)) := by rw [hY]; field_simp
      _ ≤ _ := by
        rw [hP]
        exact mul_le_mul_of_nonneg_right (cx.ratio_le_exp hs) (by positivity)
  have ha1 : M.invMob (.ofReal T) κ ≤ g * Y :=
    invMob_le_length cx.cpos cx.inputs p5.le cx.le_R cx.R_le cx.T_le cx.hyp (by linarith [cx.growth_mul_le hA, cx.slope_le_one hA1])
  have hE0 : 0 ≤ envAt J M T κ s := zero_le_one.trans (cx.one_le_env hs)
  have hE := (cx.env_le_a hs).trans ha1
  have hgY : 0 ≤ g * Y := by positivity
  have h1 : starNormSq (c₁ / 8) R x₀ b ≤ g * Y * (g * Y) * B := (cx.starNormSq_le hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul ha1 hE hE0 hgY) hB)
  have h2 : slowEnergy M R h κ b ≤ g * Y * B := (cx.slowEnergy_le hs).trans (mul_le_mul_of_nonneg_right hE hB)
  set X := Real.exp (-(c₁ / 32 * (q ^ 2 / 4))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have e1 : Real.exp (-(c₁ * (q ^ 2 / 4) / 32)) = X := by rw [hX]; ring_nf
  have e2 : Real.exp (-(q ^ 2 / 4)) ≤ X := Real.exp_le_exp.2 (by nlinarith)
  have e3 : R / M.s₀ = 4 * Y := by rw [hY]; field_simp
  have hY7 : Y ≤ Y ^ 7 := le_self_pow₀ hY1 (by norm_num)
  have h3 : Y ^ 7 * X ≤ S := by
    calc Y ^ 7 * X ≤ (Real.exp L * q ^ (4 * N)) ^ 7 * X := by gcongr
      _ = Real.exp (7 * L) * q ^ (28 * N) * X := by
        rw [mul_pow, ← pow_mul, show 4 * N * 7 = 28 * N by ring, show Real.exp (7 * L) = Real.exp L ^ 7 by rw [← Real.exp_nat_mul]; norm_num]
      _ ≤ S := HS q L (by linarith) hLq
  rw [e1, e3]
  calc _ ≤ C.tail * (4 * Y) ^ 5 * X * (g * Y * (g * Y) * B) + TestVector.heatConst * X * (g * Y * B) := by
        have hen := cx.slowEnergy_nonneg (h := h)
        gcongr
    _ = 4 ^ 5 * C.tail * g ^ 2 * (Y ^ 7 * X) * B + TestVector.heatConst * g * (Y * X) * B := by ring
    _ ≤ 4 ^ 5 * C.tail * g ^ 2 * (Y ^ 7 * X) * B + TestVector.heatConst * g * (Y ^ 7 * X) * B := by gcongr
    _ = (4 ^ 5 * C.tail * g ^ 2 + TestVector.heatConst * g) * (Y ^ 7 * X) * B := by ring
    _ ≤ _ := by gcongr

end Phi44Eps.Proofs.Lower
