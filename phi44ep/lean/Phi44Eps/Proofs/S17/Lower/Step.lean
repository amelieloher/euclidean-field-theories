module

public import Phi44Eps.Proofs.S17.Lower.Scale
import Phi44Eps.Proofs.S17.Lower.Decomposition
import Phi44Eps.Proofs.S17.Lower.Irregular
import Phi44Eps.Proofs.S17.Lower.Regular

/-!
# The induction on the scale

Paper `paper/phi44eps.tex`, proof of Proposition 17.1, lines 6967–7078. The claim at the length `s` follows from the claims at the lengths in `[4s₀, s/e]` (`claim_step`): if `𝒫 = s̄/(4s₀)` is small, there is nothing to gain
(`claim_low`), and otherwise the gradient is decomposed over the pairs (`claim_high`). Induction on the scale gives the claim at all lengths (`claim_all`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {c₁ C₀ A Rmax T R κ s : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

/-- The claim for small `𝒫` (lines 6986–6990). -/
private theorem claim_low (cx : Ctx c₁ C₀ A C J M Rmax T R κ b) {N₃ : ℕ} (hA : 32 * C.growth ≤ A) (hA1 : 1 ≤ A) (hA2 : 8 * N₃ * C.growth ≤ A) (hA3 : C.pos ^ 2 * (C₀ * C.growth * C.start * Real.exp 4) ≤ A)
    (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hlow : Real.log (sbar M T κ s / (4 * M.s₀)) < 4 * J.Λ ^ 2 ∨ sbar M T κ s / (4 * M.s₀) < logScale J M T R κ s ^ (4 * N₃)) : Claim c₁ J M T R h κ x₀ b s := by
  have p2 := cx.cpos.growth
  have p3 := cx.cpos.start
  have p4 : 0 < C₀ := by linarith [cx.one_le_C₀]
  have hB := cx.bSq_nonneg (h := h) (x₀ := x₀) hs
  have hΛ1 : 1 ≤ J.Λ := hA1.trans cx.Λ_ge
  have hL := cx.Λ_sq_le hs hsR
  set L := logScale J M T R κ s with hLd
  have hL1 : 1 ≤ L := by nlinarith
  have hAL : A ≤ L := by nlinarith [cx.Λ_ge]
  have hP1 : 1 ≤ sbar M T κ s / (4 * M.s₀) := (one_le_div (by linarith [cx.s₀_pos])).2 (cx.le_sbar hs)
  set P := sbar M T κ s / (4 * M.s₀) with hP
  have hP0 : 0 < P := by linarith
  have he0 : 0 ≤ C.growth * J.gbar := mul_nonneg p2.le cx.gbar_pos.le
  have hE := cx.env_le_rpow_of_le hs hsR le_rfl
  rw [← hP] at hE
  have hPe : P ^ (C.growth * J.gbar) ≤ Real.exp 4 * L := by
    rcases hlow with h1 | h1
    · have h2 : P ^ (C.growth * J.gbar) ≤ Real.exp 4 := by
        rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]
        have h3 := cx.growth_mul_le hA
        have h4 := cx.slope_sq_le
        have h5 : Real.log P * (C.growth * J.gbar) ≤ 4 * J.Λ ^ 2 * (1 / 32 * J.slope) := mul_le_mul h1.le h3 he0 (by positivity)
        nlinarith
      exact h2.trans (le_mul_of_one_le_right (Real.exp_pos _).le hL1)
    · have h3 : 4 * N₃ * (C.growth * J.gbar) ≤ 1 := by
        have h4 : 8 * N₃ * C.growth * J.gbar ≤ A * J.gbar := mul_le_mul_of_nonneg_right hA2 cx.gbar_pos.le
        have h5 : 0 ≤ N₃ * (C.growth * J.gbar) := by positivity
        linarith [cx.gbar_le, cx.slope_le_one hA1]
      have h2 : P ^ (C.growth * J.gbar) ≤ L := by
        calc _ ≤ (L ^ (4 * N₃)) ^ (C.growth * J.gbar) := Real.rpow_le_rpow hP0.le h1.le he0
          _ = L ^ (4 * N₃ * (C.growth * J.gbar)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            push_cast
            rfl
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 h3
          _ = L := Real.rpow_one L
      exact h2.trans (le_mul_of_one_le_left (by linarith) (Real.one_le_exp (by norm_num)))
  refine (gradSq_le_env cx hs hsR).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hB
  calc C.pos ^ 2 * envAt J M T κ s ≤ C.pos ^ 2 * (C₀ * C.growth * C.start * (Real.exp 4 * L)) := by
        refine mul_le_mul_of_nonneg_left (hE.trans ?_) (sq_nonneg _)
        gcongr
    _ = C.pos ^ 2 * (C₀ * C.growth * C.start * Real.exp 4) * L := by ring
    _ ≤ L * L := mul_le_mul_of_nonneg_right (hA3.trans hAL) (by linarith)
    _ = L ^ 2 := (sq L).symm
    _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)

/-- The weights of the pairs are summable. -/
private theorem summable_pairs : Summable fun p : ℕ × ℕ => ((2 : ℝ) ^ p.2 * 2 ^ p.1) ^ (-(1 / 10) : ℝ) := by
  set β : ℝ := 2 ^ (-(1 / 10) : ℝ) with hβ
  have h0 : 0 ≤ β := by positivity
  have h1 : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have e (n : ℕ) : ((2 : ℝ) ^ n) ^ (-(1 / 10) : ℝ) = β ^ n := by
    rw [hβ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]
  have hg := summable_geometric_of_lt_one h0 h1
  refine (hg.mul_of_nonneg hg (fun n => pow_nonneg h0 n) fun n => pow_nonneg h0 n).congr fun p => ?_
  rw [Real.mul_rpow (by positivity) (by positivity), e, e, mul_comm]

/-- The sum of the weights. -/
private noncomputable def pairSum : ℝ := ∑' p : ℕ × ℕ, ((2 : ℝ) ^ p.2 * 2 ^ p.1) ^ (-(1 / 10) : ℝ)

/-- The claim for large `𝒫`, from the bounds for the regular pairs and for the far sites. -/
private theorem claim_high (cx : Ctx c₁ C₀ A C J M Rmax T R κ b) {N₃ : ℕ} {K₁ K₃ : ℝ} (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) (hN₃0 : N₃ ≠ 0) (hA32 : 32 ≤ A) (hA8 : 8 * N₃ * C.growth ≤ A)
    (hAK : K₁ * pairSum + C.pos ^ 2 * (C₀ * C.growth * C.start) + K₃ ≤ A) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hPL : logScale J M T R κ s ^ (4 * N₃) ≤ sbar M T κ s / (4 * M.s₀))
    (H₁ : ∀ m j : ℕ, (2 ^ j * 2 ^ m * logScale J M T R κ s) ^ N₃ ≤ sbar M T κ s / (4 * M.s₀) → ∫⁻ k, .ofReal (pairFun M s R h κ b x₀ m j k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h ≤
        ENNReal.ofReal (K₁ * logScale J M T R κ s * ((2 : ℝ) ^ j * 2 ^ m) ^ (-(1 / 10) : ℝ) * bSq c₁ J M T R h κ x₀ b s))
    (H₃ : ∀ q : ℝ, 2 ≤ q → logScale J M T R κ s ≤ q → sbar M T κ s / (4 * M.s₀) = q ^ (4 * N₃) →
      ∑ x with 2 * (q ^ 2 / 4) * R < torusNorm (x - x₀), ∫⁻ k, .ofReal (visGrad M s R h κ b k x ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ ENNReal.ofReal (K₃ * bSq c₁ J M T R h κ x₀ b s)) :
    Claim c₁ J M T R h κ x₀ b s := by
  classical
  have hA1 : 1 ≤ A := by linarith
  have hB := cx.bSq_nonneg (h := h) (x₀ := x₀) hs
  have hΛ := cx.Λ_ge
  have hL := cx.Λ_sq_le hs hsR
  have p1 := cx.cpos.pos
  have p2 := cx.cpos.growth
  have p3 := cx.cpos.start
  have p5 : 0 < C₀ := by linarith [cx.one_le_C₀]
  have hS0 : 0 ≤ pairSum := tsum_nonneg fun p => by positivity
  have hs0 : 0 < s := by linarith [cx.s₀_pos]
  set L := logScale J M T R κ s with hLd
  have hAL : A ≤ L := by nlinarith
  have hL2 : 2 ≤ L := by linarith
  have hP1 : 1 ≤ sbar M T κ s / (4 * M.s₀) := (one_le_div (by linarith [cx.s₀_pos])).2 (cx.le_sbar hs)
  set P := sbar M T κ s / (4 * M.s₀) with hP
  have hP0 : 0 < P := by linarith
  have hN₃p : (0 : ℝ) < N₃ := by exact_mod_cast Nat.pos_of_ne_zero hN₃0
  -- the power `q` of `𝒫`
  set q := P ^ (1 / (4 * N₃ : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hP0 _
  have hPq : P = q ^ (4 * N₃) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hLq : L ≤ q := by
    rw [hPq] at hPL
    exact le_of_pow_le_pow_left₀ (by omega) hq0.le hPL
  have hq2 : 2 ≤ q := hL2.trans hLq
  have hE : envAt J M T κ s ≤ C₀ * C.growth * C.start * q ^ (1 / 2 : ℝ) := by
    have he : C.growth * J.gbar ≤ 1 / (8 * N₃ : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : 8 * N₃ * C.growth * J.gbar ≤ A * J.gbar := mul_le_mul_of_nonneg_right hA8 cx.gbar_pos.le
      linarith [cx.gbar_le, cx.slope_le_one hA1]
    refine (cx.env_le_rpow_of_le hs hsR he).trans_eq ?_
    rw [← hP, hq, ← Real.rpow_mul hP0.le]
    congr 2
    field_simp
    norm_num
  have hsign : ∀ᵐ k ∂M.obsLaw s (.ofReal R) h, 0 ≤ visGrad M s R h κ b k :=
    (grad_mem cx.adm (by linarith [cx.s₀_pos]) hsR cx.le_R cx.κ_pos cx.b_nonneg cx.inputs).mono fun k hk => hk.1
  have b1 : (∑' p : ℕ × ℕ, if (2 ^ p.2 * 2 ^ p.1 * L) ^ N₃ ≤ P then ∫⁻ k, .ofReal (pairFun M s R h κ b x₀ p.1 p.2 k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h else 0) ≤
      ENNReal.ofReal (K₁ * pairSum * L * bSq c₁ J M T R h κ x₀ b s) := by
    calc _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (K₁ * L * bSq c₁ J M T R h κ x₀ b s * ((2 : ℝ) ^ p.2 * 2 ^ p.1) ^ (-(1 / 10) : ℝ)) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          split_ifs with hreg
          · refine (H₁ p.1 p.2 hreg).trans_eq ?_
            congr 1
            ring
          · exact zero_le
      _ = ENNReal.ofReal (∑' p : ℕ × ℕ, K₁ * L * bSq c₁ J M T R h κ x₀ b s * ((2 : ℝ) ^ p.2 * 2 ^ p.1) ^ (-(1 / 10) : ℝ)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) (summable_pairs.mul_left _)).symm
      _ = _ := by
          rw [tsum_mul_left, pairSum]
          congr 1
          ring
  have b2 := largeSize_le (x₀ := x₀) (h := h) cx hs hsR (by linarith : 1 ≤ q) hE
  have b3 := H₃ q hq2 hLq hPq
  refine (gradSq_le_sum cx.adm hs0 cx.R_pos hsign hq2 (by linarith) hLq hPq).trans ((add_le_add (add_le_add b1 b2) b3).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  calc K₁ * pairSum * L + C.pos ^ 2 * (C₀ * C.growth * C.start) + K₃ ≤ (K₁ * pairSum + C.pos ^ 2 * (C₀ * C.growth * C.start) + K₃) * L := by
        have e1 : 0 ≤ C.pos ^ 2 * (C₀ * C.growth * C.start) := by positivity
        have e2 := le_mul_of_one_le_right e1 (by linarith : 1 ≤ L)
        have e3 := le_mul_of_one_le_right hK₃.le (by linarith : 1 ≤ L)
        rw [add_mul, add_mul]
        linarith
    _ ≤ L * L := mul_le_mul_of_nonneg_right (hAK.trans hAL) (by linarith)
    _ = L ^ 2 := (sq L).symm
    _ ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)

/-- **The step of the induction** (lines 6967–7078). -/
theorem claim_step (C : Consts) (hC : C.Pos) (c₁ : ℝ) (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ A : ℝ, ∀ (Rmax T R κ s : ℝ) (J : JunctionConstants) (M : ObsModel) (h b : M.Fld) (x₀ : TorusSite M.N), Ctx c₁ C₀ A C J M Rmax T R κ b → 4 * M.s₀ ≤ s → s ≤ R →
      (∀ s', 4 * M.s₀ ≤ s' → s' ≤ s / Real.exp 1 → Claim c₁ J M T R h κ x₀ b s') → Claim c₁ J M T R h κ x₀ b s := by
  -- the constants
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = 96 := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N : ℕ, N = 2880 := ⟨_, rfl⟩
  obtain ⟨N₃, hN₃⟩ : ∃ N : ℕ, 2 * N₂ + 32 * (N₁ * C.test) ≤ N := exists_nat_ge _
  have p1 := hC.pos
  have p2 := hC.growth
  have p3 := hC.start
  have p4 := hC.test
  have p5 : 0 < C₀ := by linarith
  have hN₁' : (N₁ : ℝ) = 96 := by rw [hN₁]; norm_num
  have hN₂' : (N₂ : ℝ) = 2880 := by rw [hN₂]; norm_num
  have hN₃r : (2 : ℝ) * N₂ ≤ N₃ := by
    have : 0 ≤ 32 * (N₁ * C.test) := by positivity
    linarith
  have hN₃2 : 2 * N₂ ≤ N₃ := by exact_mod_cast hN₃r
  have hN₃3 : 32 * (N₁ * C.test) ≤ N₃ := by
    have : (0 : ℝ) ≤ 2 * N₂ := by positivity
    linarith
  obtain ⟨K₁, hK₁, H₁⟩ := regular_le C hC c₁ hc hc1 C₀ hC₀ N₁ N₂ N₃ (by omega) hN₃2
  obtain ⟨K₃, hK₃, H₃⟩ := farSites_le C hC c₁ hc hc1 C₀ hC₀ N₃
  have hS0 : 0 ≤ pairSum := tsum_nonneg fun p => by positivity
  set K₂ := C.pos ^ 2 * (C₀ * C.growth * C.start) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set Kl := C.pos ^ 2 * (C₀ * C.growth * C.start * Real.exp 4) with hKl
  have hKl0 : 0 < Kl := by positivity
  set A := 32 + 32 * C.growth + 50 * N₂ + N₁ * C.test + 8 * N₃ * C.growth + N₃ + Kl + (K₁ * pairSum + K₂ + K₃) with hA
  have q1 : 0 ≤ (N₂ : ℝ) := Nat.cast_nonneg _
  have q2 : 0 ≤ N₁ * C.test := by positivity
  have q3 : 0 ≤ 8 * N₃ * C.growth := by positivity
  have q4 : 0 ≤ (N₃ : ℝ) := Nat.cast_nonneg _
  have q5 : 0 ≤ K₁ * pairSum := by positivity
  refine ⟨A, fun Rmax T R κ s J M h b x₀ cx hs hsR hcl => ?_⟩
  have hBig : Big C A N₁ N₂ N₃ := ⟨by linarith, by linarith, by linarith, by linarith, by omega, by omega, hN₃3⟩
  have hA50 : 50 * N₂ ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hAg : 32 * C.growth ≤ A := by linarith
  have hA8 : 8 * N₃ * C.growth ≤ A := by linarith
  have hAN : N₃ ≤ A := by linarith
  have hAl : Kl ≤ A := by linarith
  have hAK : K₁ * pairSum + K₂ + K₃ ≤ A := by linarith
  have hA32 : 32 ≤ A := by linarith
  clear_value A
  by_cases hlow : Real.log (sbar M T κ s / (4 * M.s₀)) < 4 * J.Λ ^ 2 ∨ sbar M T κ s / (4 * M.s₀) < logScale J M T R κ s ^ (4 * N₃)
  · exact claim_low cx hAg hA1 hA8 hAl hs hsR hlow
  rw [not_or, not_lt, not_lt] at hlow
  obtain ⟨hPΛ, hPL⟩ := hlow
  exact claim_high cx hK₁ hK₃ (by omega) hA32 hA8 hAK hs hsR hPL (fun m j hreg => H₁ A Rmax T R κ s J M h b x₀ m j hBig hA50 cx hs hsR hreg hPΛ hcl)
    fun q hq hLq hP => H₃ A Rmax T R κ s q J M h b x₀ cx hAg hA1 hs hsR hq hLq hP

/-- The induction on the scale. -/
theorem claim_all (hstep : ∀ s, 4 * M.s₀ ≤ s → s ≤ R → (∀ s', 4 * M.s₀ ≤ s' → s' ≤ s / Real.exp 1 → Claim c₁ J M T R h κ x₀ b s') → Claim c₁ J M T R h κ x₀ b s) (h0 : 0 < M.s₀) :
    ∀ s, 4 * M.s₀ ≤ s → s ≤ R → Claim c₁ J M T R h κ x₀ b s := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have key (n : ℕ) : ∀ s, 4 * M.s₀ ≤ s → s ≤ R → s ≤ 4 * M.s₀ * Real.exp 1 ^ n → Claim c₁ J M T R h κ x₀ b s := by
    induction n with
    | zero =>
      intro s hs hsR hn
      refine hstep s hs hsR fun s' hs' hle => ?_
      rw [pow_zero, mul_one] at hn
      rw [le_div_iff₀ (by linarith)] at hle
      nlinarith
    | succ n ih =>
      intro s hs hsR hn
      refine hstep s hs hsR fun s' hs' hle => ih s' hs' ?_ ?_
      · exact hle.trans ((div_le_self (by linarith) he.le).trans hsR)
      · refine hle.trans ((div_le_iff₀ (by linarith)).2 ?_)
        rwa [mul_assoc, ← pow_succ]
  intro s hs hsR
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / (4 * M.s₀)) he
  exact key n s hs hsR (((div_lt_iff₀ (by linarith)).1 hn).le.trans_eq (mul_comm _ _))

end Phi44Eps.Proofs.Lower
