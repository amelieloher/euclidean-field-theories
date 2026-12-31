module

public import Phi44Eps.Statements.S19.BlockStatements
import Phi44Eps.Proofs.S19.Chaos.Region
import Phi44Eps.Proofs.S19.Chaos.Riemann
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Kernels.Symbol

/-!
# Lemma 19.7, The variance to second order

Paper `paper/phi44eps.tex`, lines 8437–8524. `Ψ` is the sum of a linear and a quadratic part. The linear part contributes `C ε² ‖v‖_h²` (`linear_le`). The quadratic part is bounded by a sum over two momenta (`quadratic_le`); there `σ` is replaced by
`σ_*` (`sum_le_star`), the sum by an integral (`exists_side`), and the integral is at most `γ₂ K + C` (`region_le`).
-/

public section

open MeasureTheory Filter Finset

namespace Phi44Eps.Proofs

namespace Chaos

open BlockSymbol

variable {B : UpperBlock} {C₀ c₀ C : ℝ}

/-- The sum over two momenta with `σ_*`. -/
private noncomputable def starSum (B : UpperBlock) (C₀ : ℝ) (N : ℕ) [NeZero N] : ℝ :=
  (N : ℝ)⁻¹ ^ 6 * ∑ k : TorusSite N, ∑ k' : TorusSite N, (1 - B.s (zoneMomentum k)) * (1 - B.s (zoneMomentum k')) *
    modeFactor (sigmaStar B C₀ (zoneMomentum k)) (sigmaStar B C₀ (zoneMomentum k')) (sigmaStar B C₀ (zoneMomentum (k + k')))

private theorem starSum_nonneg (hB : BlockFacts C₀ c₀ B) (N : ℕ) [NeZero N] : 0 ≤ starSum B C₀ N :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (one_sub_bounds hB _).1 (one_sub_bounds hB _).1) (modeFactor_nonneg (star_pos hB _).le (star_pos hB _).le))

/-- "The sum does not decrease if `σ` is replaced by `σ_*`" (line 8488). -/
private theorem sum_le_star (hB : BlockFacts C₀ c₀ B) (hC₀ : 0 < C₀) :
    (B.N : ℝ)⁻¹ ^ 6 * ∑ k, ∑ k', (1 - B.s (B.mom k)) * (1 - B.s (B.mom k')) * modeFactor (B.σ k) (B.σ k') (B.σ (k + k')) ≤ starSum B C₀ B.N := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun k' _ => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (one_sub_bounds hB _).1 (one_sub_bounds hB _).1)
  exact modeFactor_mono (star_pos hB _) (star_pos hB _) (star_pos hB _).le (sigma_bounds hB k).1 (sigma_bounds hB k').1 (sigma_bounds hB (k + k')).1 (star_le_one hB hC₀ _)

private theorem pow_ten_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (D : ℝ) (hD : 0 ≤ D) : (1 + D * x) ^ 10 ≤ 1 + (1 + D) ^ 10 * x := by
  have hc := (convexOn_pow 10).2 (show (1 : ℝ) ∈ Set.Ici 0 by simp) (show 1 + D ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; linarith) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hc
  calc (1 + D * x) ^ 10 = (1 - x + x * (1 + D)) ^ 10 := by ring
    _ ≤ _ := hc.trans (by linarith)

/-- The factor in front (line 8485): `(d_r⁴/2)(∑V₂)² ≤ (1+Cε) ε² (8π⁴/9) r^{-2ε}/d_r⁴`. -/
private theorem front_le (F : ChaosFacts C₀ c₀ C B) (hC₀ : 0 < C₀) (hC : 0 < C) :
    2 * ((B.d / 2 * ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w]) ^ 2 * B.d ^ 2) ≤ (1 + (1 + (C₀ + C)) ^ 10 * B.ε) * (B.ε ^ 2 * (8 * Real.pi ^ 4 / 9 * frontFactor B)) := by
  have hB := F.block
  have hr := hB.contractive.pos
  have hd := mass_pos hB
  have hε := hB.eps_pos
  set V := ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w] with hV
  set X := ∑ x, B.G 0 0 x with hX
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F.V_nonneg _
  have hy : B.d * X ≤ 1 + C₀ * B.ε := hB.y_le
  have hX0 : 0 ≤ X := by
    have h1 : 0 ≤ B.y := by
      rw [y_eq, ← cosSum_zero]
      exact mul_nonneg hd.le (cosSum_G_nonneg hB 0)
    exact nonneg_of_mul_nonneg_right h1 hd
  have hq : 0 < B.r ^ (-B.ε) := Real.rpow_pos_of_pos hr _
  set D := C₀ + C
  have hD : 0 < D := add_pos hC₀ hC
  have h1 : 1 + C₀ * B.ε ≤ 1 + D * B.ε := by nlinarith
  have h2 : 1 + C * B.ε ≤ 1 + D * B.ε := by nlinarith
  have h3 : (B.d * X) ^ 4 ≤ (1 + D * B.ε) ^ 4 := pow_le_pow_left₀ (mul_nonneg hd.le hX0) (hy.trans h1) 4
  have h4 : V * B.d ^ 4 ≤ (1 + D * B.ε) ^ 5 * ((4 * Real.pi ^ 2 / 3) * B.ε * B.r ^ (-B.ε)) := by
    calc V * B.d ^ 4 ≤ (1 + C * B.ε) * (4 * Real.pi ^ 2 / 3) * B.ε * B.r ^ (-B.ε) * X ^ 4 * B.d ^ 4 := mul_le_mul_of_nonneg_right F.V_sum (by positivity)
      _ = (1 + C * B.ε) * (B.d * X) ^ 4 * ((4 * Real.pi ^ 2 / 3) * B.ε * B.r ^ (-B.ε)) := by ring
      _ ≤ (1 + D * B.ε) * (1 + D * B.ε) ^ 4 * ((4 * Real.pi ^ 2 / 3) * B.ε * B.r ^ (-B.ε)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have h5 := pow_le_pow_left₀ (mul_nonneg hV0 (by positivity)) h4 2
  have h6 : (B.r ^ (-B.ε)) ^ 2 = B.r ^ (-(2 * B.ε)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have h7 : (1 + D * B.ε) ^ 10 ≤ 1 + (1 + D) ^ 10 * B.ε := pow_ten_le hε.le (by linarith [F.eps_le]) D hD.le
  calc 2 * ((B.d / 2 * V) ^ 2 * B.d ^ 2) = 1 / 2 * (V * B.d ^ 4) ^ 2 / B.d ^ 4 := by field_simp
    _ ≤ 1 / 2 * ((1 + D * B.ε) ^ 5 * ((4 * Real.pi ^ 2 / 3) * B.ε * B.r ^ (-B.ε))) ^ 2 / B.d ^ 4 := by gcongr
    _ = (1 + D * B.ε) ^ 10 * (B.ε ^ 2 * (8 * Real.pi ^ 4 / 9 * frontFactor B)) := by
        rw [frontFactor, ← h6]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (frontFactor_nonneg hB)))

/-- The bound for a block whose torus is so large that the sum over the momenta is close to the integral. -/
private theorem exists_bound {C₀ C : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : ∃ D > (0 : ℝ), ∀ {B : UpperBlock} {c₀ : ℝ}, ChaosFacts C₀ c₀ C B →
    8 * Real.pi ^ 4 / 9 * frontFactor B * starSum B C₀ B.N ≤ 8 * Real.pi ^ 4 / 9 * frontFactor B * ((2 * Real.pi)⁻¹ ^ 6 * ∫ p in brillouinZone ×ˢ brillouinZone, starIntegrand B C₀ p) + 1 →
    ∀ h v : B.Fld, Integrable (fun q => sqNorm (B.Ψ h v q)) B.gauss ∧
      ∫ q, sqNorm (B.Ψ h v q) ∂B.gauss ≤ gammaTwo * B.K * B.ε ^ 2 * sqNorm (B.vbar v) + D * B.ε ^ 2 * B.normSq h v := by
  obtain ⟨D, hD, hreg⟩ := region_le hC₀ hC
  set E := (1 + (C₀ + C)) ^ 10 with hE
  have hE0 : 0 < E := by positivity
  refine ⟨3 * C₀ ^ 2 * C ^ 7 + (E * |gammaTwo| + (1 + E) * (D + 1)) * C ^ 2, by positivity, fun {B c₀} F hside h v => ?_⟩
  have hB := F.block
  have hε := hB.eps_pos
  obtain ⟨hint, heq⟩ := integral_sqNorm_Psi hB F.unit F.inv_nonneg h v
  refine ⟨hint, ?_⟩
  have hlin := linear_le F hC₀ hC h v
  have hquad := quadratic_le F v
  have hv0 : 0 ≤ sqNorm (B.vbar v) := sum_nonneg fun _ _ => sq_nonneg _
  have hv : sqNorm (B.vbar v) ≤ C ^ 2 * B.normSq h v := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) ((sum_sq_vbar_le hB h (B.vbar v) (m := 0) (by norm_num)).trans (normSq_vbar_le F h v))
    rw [pow_zero, one_mul]
  have hS0 := starSum_nonneg hB B.N
  have hf := front_le F hC₀ hC
  have hr1 := hside.trans (add_le_add (hreg F) le_rfl)
  have hεK := exp_eps_K_le F
  have hK := F.one_le_K
  have hγ := le_abs_self gammaTwo
  rw [heq]
  generalize (∑ x, ∑ i, ∑ j, (modelOne hB F.unit F.inv_nonneg).op (kerOne B (B.vbar v) (B.hbar h)) x i * (modelOne hB F.unit F.inv_nonneg).op (kerOne B (B.vbar v) (B.hbar h)) x j * cov B i j) = T₁ at *
  generalize (∑ x, ∑ i, ∑ j, (modelTwo hB F.unit F.inv_nonneg).op (kerTwo B (B.vbar v)) x i * (modelTwo hB F.unit F.inv_nonneg).op (kerTwo B (B.vbar v)) x j * (cov B i.1 j.1 * cov B i.2 j.2)) = T₂ at *
  set n := sqNorm (B.vbar v)
  set W := (B.d / 2 * ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w]) ^ 2
  have hW : 0 ≤ W * B.d ^ 2 := by positivity
  have h1 : 2 * T₂ ≤ n * (B.ε ^ 2 * (gammaTwo * B.K + (E * |gammaTwo| + (1 + E) * (D + 1)))) := by
    have h2 : 2 * T₂ ≤ n * (2 * (W * B.d ^ 2) * starSum B C₀ B.N) := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_star hB hC₀) hW) hv0
      calc 2 * T₂ ≤ 2 * (n * (W * (B.d ^ 2 * ((B.N : ℝ)⁻¹ ^ 6 * ∑ k, ∑ k', (1 - B.s (B.mom k)) * (1 - B.s (B.mom k')) * modeFactor (B.σ k) (B.σ k') (B.σ (k + k')))))) :=
            mul_le_mul_of_nonneg_left hquad zero_le_two
        _ = 2 * (n * (W * B.d ^ 2 * ((B.N : ℝ)⁻¹ ^ 6 * ∑ k, ∑ k', (1 - B.s (B.mom k)) * (1 - B.s (B.mom k')) * modeFactor (B.σ k) (B.σ k') (B.σ (k + k'))))) := by
            rw [mul_assoc W]
        _ ≤ 2 * (n * (W * B.d ^ 2 * starSum B C₀ B.N)) := mul_le_mul_of_nonneg_left h3 zero_le_two
        _ = _ := by ring
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hv0)
    calc 2 * (W * B.d ^ 2) * starSum B C₀ B.N ≤ (1 + E * B.ε) * (B.ε ^ 2 * (8 * Real.pi ^ 4 / 9 * frontFactor B)) * starSum B C₀ B.N := mul_le_mul_of_nonneg_right hf hS0
      _ = B.ε ^ 2 * ((1 + E * B.ε) * (8 * Real.pi ^ 4 / 9 * frontFactor B * starSum B C₀ B.N)) := by ring
      _ ≤ B.ε ^ 2 * ((1 + E * B.ε) * (gammaTwo * B.K + D + 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by positivity)) (sq_nonneg _)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have k1 : E * (gammaTwo * (B.ε * B.K)) ≤ E * (|gammaTwo| * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hγ (by linarith) (mul_nonneg hε.le (by linarith)) (abs_nonneg _)) hE0.le
          have k2 : E * (D + 1) * B.ε ≤ E * (D + 1) * 1 := mul_le_mul_of_nonneg_left (by linarith [F.eps_le]) (by positivity)
          linarith
  set M := E * |gammaTwo| + (1 + E) * (D + 1)
  have hM : 0 ≤ M := by positivity
  have h4 : n * (B.ε ^ 2 * M) ≤ C ^ 2 * B.normSq h v * (B.ε ^ 2 * M) := mul_le_mul_of_nonneg_right hv (by positivity)
  linarith

/-- The side of the torus depends only on `ε`, `r` and `R`. -/
private theorem exists_large (ε r R : ℝ) : ∃ n₀ : ℕ, ∀ B : UpperBlock, ChaosFacts C₀ c₀ C B → B.ε = ε → B.r = r → B.R = R → n₀ ≤ B.N →
    8 * Real.pi ^ 4 / 9 * frontFactor B * starSum B C₀ B.N ≤ 8 * Real.pi ^ 4 / 9 * frontFactor B * ((2 * Real.pi)⁻¹ ^ 6 * ∫ p in brillouinZone ×ˢ brillouinZone, starIntegrand B C₀ p) + 1 := by
  by_cases h : ∃ B' : UpperBlock, ChaosFacts C₀ c₀ C B' ∧ B'.ε = ε ∧ B'.r = r ∧ B'.R = R
  · obtain ⟨B', F, h1, h2, h3⟩ := h
    have ha : 0 ≤ 8 * Real.pi ^ 4 / 9 * frontFactor B' := mul_nonneg (by positivity) (frontFactor_nonneg F.block)
    obtain ⟨n₀, hn₀⟩ := exists_side (C₀ := C₀) F.block (show 0 < 1 / (8 * Real.pi ^ 4 / 9 * frontFactor B' + 1) by positivity)
    refine ⟨n₀, fun B _ e1 e2 e3 hN => ?_⟩
    have h4 := mul_le_mul_of_nonneg_left (hn₀ B.N hN) ha
    have h5 : 8 * Real.pi ^ 4 / 9 * frontFactor B' * (1 / (8 * Real.pi ^ 4 / 9 * frontFactor B' + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    have h6 := h4.trans ((mul_add _ _ _).le.trans (add_le_add le_rfl h5))
    obtain ⟨_, g, lam, N, _, _⟩ := B
    obtain ⟨_, g', lam', N', _, _⟩ := B'
    subst h1 h2 h3
    obtain rfl := e1
    obtain rfl := e2
    obtain rfl := e3
    exact h6
  · exact ⟨0, fun B F e1 e2 e3 _ => absurd ⟨B, F, e1, e2, e3⟩ h⟩

end Chaos

open Chaos in
/-- **Lemma 19.7, The variance to second order** (`Phi44Eps.SecondOrderVariance.Stmt`). -/
theorem secondOrderVariance : Phi44Eps.SecondOrderVariance.Stmt := by
  filter_upwards [exists_chaosFacts] with Cw h T
  obtain ⟨C₀, hC₀, c₀, -, C, hC, h⟩ := h T
  obtain ⟨D, hD, hb⟩ := exists_bound hC₀ hC
  refine ⟨D, hD, 1, one_pos, h.mono ?_⟩
  rintro A - ⟨εstar, hεs, h⟩
  refine ⟨εstar, hεs, fun ε hε r R => ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_large (c₀ := c₀) (C₀ := C₀) (C := C) ε r R
  refine ⟨n₀, ?_⟩
  rintro B rfl hS hr hR hN
  have F := h B.ε hε B rfl hS
  exact hb F (hn₀ B F rfl hr hR hN)

end Phi44Eps.Proofs
