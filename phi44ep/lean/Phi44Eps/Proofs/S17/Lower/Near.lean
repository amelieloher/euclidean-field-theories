module

public import Phi44Eps.Proofs.S17.Lower.Basic
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S17.Lower.Envelope
import Phi44Eps.Proofs.S17.Lower.Terms

/-!
# The first two terms of the identity and the mobility term for one pair

Paper `paper/phi44eps.tex`, Steps 2 and 3, lines 7012–7030. For a function `u` that lives on the shell `S_m` and on the event `2^j ≤ ς_{s,x₀} < 2^{j+1}` one has `ℳ(u)² ≤ 2 E[|u|²]` (`testSq_le`). The three terms are at most
`C E[|u|²]^{1/2} D^{N₂δ/2} ℬ` (`near_le`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {c₁ C₀ A Rmax T R κ κ' s D ℓ' ρ U : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N} {u : M.Fld → M.Fld} {N₁ N₂ m j : ℕ}

/-- A function `u = u(h_s) ≥ 0` for the pair `(m,j)`: it lives on the shell `S_m` and on the event `2^j ≤ ς_{s,x₀}(h_s) < 2^{j+1}`, and `E[|u|²] = U`. -/
structure PairFn (M : ObsModel) (R : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (s : ℝ) (m j : ℕ) (U : ℝ) (u : M.Fld → M.Fld) : Prop where
  measurable : Measurable u
  nonneg : ∀ k, 0 ≤ u k
  shell : ∀ k, ∀ x ∉ shell R x₀ m, u k x = 0
  size : ∀ k, u k ≠ 0 → M.size s x₀ k ≤ 2 * 2 ^ j
  U_nonneg : 0 ≤ U
  mean : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h = .ofReal U

/-- `ℳ(u)² ≤ 2 E[|u|²]` (line 7014). -/
theorem testSq_le (hu : PairFn M R h x₀ s m j U u) (sc : Scale N₁ N₂ M T κ s D ℓ' ρ) (hs : 0 < s) (hℓ : 0 < ℓ') (hρ : 0 < ρ) {L : ℝ} (hL : 1 ≤ L) (hRs : R / s ≤ Real.exp L) (hD : D = 2 ^ j * 2 ^ m * L) :
    M.testSq R h x₀ ℓ' ρ s u ≤ .ofReal (2 * U) := by
  have hx : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hy : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  rw [ENNReal.ofReal_mul zero_le_two, ← hu.mean, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun k => ?_
  rw [← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sqNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hyu : u k y = 0
  · simp [hyu]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : M.size s x₀ k ≤ 2 * 2 ^ j := hu.size k fun e => hyu (by rw [e]; rfl)
  have h2 : torusNorm (y - x₀) ≤ 2 ^ m * R := by
    by_contra hlt
    exact hyu (hu.shell k y fun hmem => hlt (by
      rw [Phi44Eps.shell, Finset.mem_filter] at hmem
      exact hmem.2.1))
  have h3 : M.size s y k ≤ √(Real.log (Real.exp 1 + torusNorm (y - x₀) / s)) * M.size s x₀ k := (obsSizeShift M.N M.ε s k y x₀ hs).1
  have hsz : 0 ≤ M.size s x₀ k := zero_le_one.trans (one_le_obsSize hs.le _ _)
  have h4 : √(Real.log (Real.exp 1 + torusNorm (y - x₀) / s)) ≤ 2 * (2 ^ m * L) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hz : torusNorm (y - x₀) / s ≤ 2 ^ m * Real.exp L := by
      calc _ ≤ 2 ^ m * R / s := div_le_div_of_nonneg_right h2 hs.le
        _ = 2 ^ m * (R / s) := mul_div_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hRs (by positivity)
    have hz0 : 0 ≤ torusNorm (y - x₀) / s := div_nonneg (FiniteSet.torusNorm_nonneg _) hs.le
    have h5 : Real.exp 1 + torusNorm (y - x₀) / s ≤ Real.exp (2 + L + 2 ^ m) := by
      have e1 : (2 : ℝ) ^ m ≤ Real.exp (2 ^ m) := by linarith [Real.add_one_le_exp ((2 : ℝ) ^ m)]
      have e2 : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
      have e3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have e4 : (2 : ℝ) ^ m * Real.exp L ≤ Real.exp (2 ^ m) * Real.exp L := mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
      have e5 : 1 ≤ Real.exp (2 ^ m) * Real.exp L := one_le_mul_of_one_le_of_one_le (hy.trans e1) e2
      calc _ ≤ Real.exp 1 * (Real.exp (2 ^ m) * Real.exp L) + Real.exp 1 * (Real.exp (2 ^ m) * Real.exp L) := by nlinarith
        _ = 2 * (Real.exp 1 * (Real.exp (2 ^ m) * Real.exp L)) := by ring
        _ ≤ Real.exp 1 * (Real.exp 1 * (Real.exp (2 ^ m) * Real.exp L)) := mul_le_mul_of_nonneg_right e3 (by positivity)
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h6 : Real.log (Real.exp 1 + torusNorm (y - x₀) / s) ≤ 2 + L + 2 ^ m := (Real.log_le_iff_le_exp (by positivity)).2 h5
    have h7 : 1 ≤ 2 ^ m * L := one_le_mul_of_one_le_of_one_le hy hL
    have h8 : L ≤ 2 ^ m * L := le_mul_of_one_le_left (by linarith) hy
    have h9 : (2 : ℝ) ^ m ≤ 2 ^ m * L := le_mul_of_one_le_right (by positivity) hL
    nlinarith
  have h5 : M.size s y k + M.size s x₀ k ≤ 8 * D := by
    have h7 : 1 ≤ 2 ^ m * L := one_le_mul_of_one_le_of_one_le hy hL
    calc _ ≤ 2 * (2 ^ m * L) * (2 * 2 ^ j) + 2 * 2 ^ j := add_le_add (h3.trans (mul_le_mul h4 h1 hsz (by positivity))) h1
      _ ≤ 2 * (2 ^ m * L) * (2 * 2 ^ j) + 2 * 2 ^ j * (2 ^ m * L) := by
        have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * 2 ^ j) h7
        linarith
      _ ≤ 8 * D := by
        rw [hD]
        have : (0 : ℝ) ≤ 2 ^ j * 2 ^ m * L := by positivity
        linarith
  have h6 : (ρ / ℓ') ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2) * (M.size s y k + M.size s x₀ k) ≤ 1 := (mul_le_mul_of_nonneg_left h5 (by positivity)).trans sc.size_le
  linarith

/-- The three terms of the identity that do not contain the noise (lines 7018–7030). -/
theorem near_le (cx : Ctx c₁ C₀ A C J M Rmax T R κ b) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hD : 1 ≤ D) (hu : PairFn M R h x₀ s m j U u) (sc : Scale N₁ N₂ M T κ s D ℓ' ρ)
    (hκκ : κ ≤ κ') (hlen : M.length (.ofReal T) κ' = ℓ') (hinv : M.invMob (.ofReal T) κ' = M.invMobAt (.ofReal T) ℓ') (hT : M.testSq R h x₀ ℓ' ρ s u ≤ .ofReal (2 * U)) :
    let v := M.testVector s s ρ R h u
    let X := √(2 * C.test * U * ((D ^ N₂) ^ J.slope * bSq c₁ J M T R h κ x₀ b s))
    M.IsTestVector ρ (.ofReal R) h v ∧
    κ * ∫ k, M.response (.ofReal ρ) k κ' (v k) b ∂M.obsLaw ρ (.ofReal R) h ≤ X ∧
    (1 - κ / κ') * ∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad (.ofReal R) h κ b) ∂M.obsLaw ρ (.ofReal R) h ≤ X ∧
    |M.mobTerm ρ (.ofReal R) h κ κ' v b| ≤ 2 * (M.s₀ / ρ) ^ M.α * X := by
  intro v X
  have h0 := cx.s₀_pos
  have hM := cx.adm
  have hκ := cx.κ_pos
  have hκ' := hκ.trans_le hκκ
  have hℓ0 : 0 < ℓ' := by linarith [sc.le_len]
  have hR0 := cx.R_pos
  have hρℓ : ℓ' ≤ ρ := by
    rw [sc.ρ_eq]
    exact le_mul_of_one_le_left hℓ0.le (one_le_pow₀ hD)
  have hρ := sc.le_len.trans hρℓ
  have hρ0 : 0 < ρ := by linarith
  have hρR := sc.ρ_lt.trans_le hsR
  have hs0 : 0 < s := by linarith
  have hct := cx.cpos.test
  obtain ⟨T1, -⟩ := cx.inputs.test ρ s s R T κ' h x₀ hρ sc.ρ_lt.le le_rfl hsR cx.R_le cx.T_le hρR hκ' (by rw [hlen]; exact sc.le_len) (by rw [hlen]; exact hρℓ)
  rw [hlen] at T1
  obtain ⟨T2, T3⟩ := T1 u hu.measurable
  have hv := T2 (hT.trans_lt ENNReal.ofReal_lt_top)
  have hU := hu.U_nonneg
  have hB := cx.bSq_nonneg (h := h) (x₀ := x₀) hs
  set G₀ := C.test * ℓ' ^ M.α * (2 * U) with hG₀
  have hG0 : 0 ≤ G₀ := by positivity
  have hG : ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ' (v k) (v k)) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal G₀ := by
    refine T3.trans ((mul_le_mul_right hT _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨t1, t2, t3⟩ := terms_le hM hρ hρR hκ hκκ hv hG0 hG
  -- the rate `κ'`
  obtain ⟨a1, a2, -⟩ := rate_facts hM cx.le_T hκ' (by rw [hlen]; exact sc.le_len)
  rw [hlen] at a2
  have hE : envAt J M T κ s ≤ (D ^ N₂) ^ J.slope * M.invMob (.ofReal T) κ' := by
    have hb0 := cx.sbar_pos hs
    refine (env_step hM cx.le_T hκ sc.le_len sc.len_le_sbar (min_le_right _ _)).trans ?_
    refine mul_le_mul (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hℓ0).2 sc.ratio) cx.slope_pos.le) ?_ ?_ (by positivity)
    · rw [hinv]
      exact env_le_invMobAt hM cx.le_T hκ sc.le_len sc.len_le
    · exact zero_le_one.trans (one_le_env hM cx.le_T hκ cx.slope_pos.le sc.le_len sc.len_le)
  have hEn := cx.slowEnergy_le (h := h) (x₀ := x₀) hs
  have hEn0 := cx.slowEnergy_nonneg (h := h)
  have hx1 : √(κ' * G₀) * √(slowEnergy M R h κ b) ≤ X := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have ha0 : 0 < M.invMob (.ofReal T) κ' := by linarith
    calc κ' * G₀ * slowEnergy M R h κ b ≤ κ' * G₀ * (envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s) := mul_le_mul_of_nonneg_left hEn (by positivity)
      _ ≤ κ' * G₀ * ((D ^ N₂) ^ J.slope * M.invMob (.ofReal T) κ' * bSq c₁ J M T R h κ x₀ b s) := by gcongr
      _ = _ := by
        rw [hG₀]
        linear_combination (2 * C.test * U * ((D ^ N₂) ^ J.slope * bSq c₁ J M T R h κ x₀ b s)) * a2
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hx2 : κ * (√G₀ * √(M.response (.ofReal R) h κ b b)) ≤ X := by
    refine Real.le_sqrt_of_sq_le ?_
    have hr0 : 0 ≤ M.response (.ofReal R) h κ b b := ObsForm.response_nonneg hM cx.isBase hκ b
    rw [mul_pow, mul_pow, Real.sq_sqrt hG0, Real.sq_sqrt hr0]
    have hr := cx.κ_mul_response_le (h := h) (x₀ := x₀) hs
    have hD1 : 1 ≤ (D ^ N₂) ^ J.slope := Real.one_le_rpow (one_le_pow₀ hD) cx.slope_pos.le
    have hκℓ : κ * ℓ' ^ M.α * envAt J M T κ s ≤ 1 := by
      have hα := (alpha_mem hM).1
      calc κ * ℓ' ^ M.α * envAt J M T κ s ≤ κ * M.length (.ofReal T) κ ^ M.α * M.invMob (.ofReal T) κ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hℓ0.le sc.len_le (by linarith)) hκ.le) (cx.env_le_a hs) (zero_le_one.trans (cx.one_le_env hs)) (mul_nonneg hκ.le (Real.rpow_nonneg cx.len_pos.le _))
        _ = 1 := by linear_combination cx.a_mul
    calc κ ^ 2 * (G₀ * M.response (.ofReal R) h κ b b) = κ * G₀ * (κ * M.response (.ofReal R) h κ b b) := by ring
      _ ≤ κ * G₀ * (envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 2 * C.test * U * bSq c₁ J M T R h κ x₀ b s * (κ * ℓ' ^ M.α * envAt J M T κ s) := by rw [hG₀]; ring
      _ ≤ 2 * C.test * U * bSq c₁ J M T R h κ x₀ b s * 1 := mul_le_mul_of_nonneg_left hκℓ (by positivity)
      _ ≤ 2 * C.test * U * bSq c₁ J M T R h κ x₀ b s * (D ^ N₂) ^ J.slope := mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = _ := by ring
  refine ⟨hv, (mul_le_mul_of_nonneg_left ((le_abs_self _).trans t1) hκ.le).trans hx2, ?_, ?_⟩
  · have hq : 0 ≤ 1 - κ / κ' := sub_nonneg.2 ((div_le_one hκ').2 hκκ)
    have hq1 : 1 - κ / κ' ≤ 1 := sub_le_self _ (by positivity)
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (t3.trans hx1)) hq).trans (mul_le_of_le_one_left hX0 hq1)
  · obtain ⟨-, -, -, -, -, -, -, t4⟩ := twoScaleIdentity M hM (.ofReal R) h (FastPart.isLongBase hM cx.le_R h) ρ hρ ((ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR) κ κ' hκ hκ' b v hv
    refine t4.trans ?_
    rw [mul_assoc (2 * (M.s₀ / ρ) ^ M.α)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt t2) (Real.sqrt_nonneg _)).trans hx1

end Phi44Eps.Proofs.Lower
