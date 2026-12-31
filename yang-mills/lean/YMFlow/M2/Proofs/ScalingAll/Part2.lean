module

public import YMFlow.M2.Proofs.ScalingAll.Dec2
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# Part (ii) of l.scaling under `‖F‖_ν < ∞` (`PartII`)

`‖F‖_(4) ≤ C(ν)‖F‖_ν` (l.quadratic) gives everything from `PartII4` except the norms. The growth bound
`‖J^*F‖_{ν''} ≤ Q^{2j}‖F‖_ν` (`wnorm_pull_le`) gives a finite norm; under Maxwell coefficient zero the
coefficients of `J^*F` are at most `Cb^{-2j}‖F‖_ν` (the symbol bound and `coef_le_sym`), and interpolation
(`wnorm_interp`, `numeric_bound`) gives `‖J^*F‖_{ν''θ/2} ≤ Ce^{-cj}‖F‖_ν`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

theorem split3 {A B u v W θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v) (hW : 0 ≤ W) :
    (A * u * W) ^ (1 - θ) * (B * v * W) ^ θ = (A ^ (1 - θ) * B ^ θ) * (u ^ (1 - θ) * v ^ θ) * W := by
  rw [Real.mul_rpow (by positivity) hW, Real.mul_rpow hA hu, Real.mul_rpow (by positivity) hW,
    Real.mul_rpow hB hv]
  have hWW : W ^ (1 - θ) * W ^ θ = W := by
    rw [← Real.rpow_add' hW (by norm_num), sub_add_cancel, Real.rpow_one]
  calc A ^ (1 - θ) * u ^ (1 - θ) * W ^ (1 - θ) * (B ^ θ * v ^ θ * W ^ θ)
      = (A ^ (1 - θ) * B ^ θ) * (u ^ (1 - θ) * v ^ θ) * (W ^ (1 - θ) * W ^ θ) := by ring
    _ = _ := by rw [hWW]

/-- The growth factor of `wnorm_pull_le` for `J_{m,j}`, as a real number. -/
theorem growth_eq (CL c : ℝ) (hCL : 0 ≤ CL) (b j : ℕ) (hT : Texp c ≠ ⊤) :
    ENNReal.ofReal (CL ^ j) * (ENNReal.ofReal (Real.exp c) * (4 * (((b ^ j : ℕ) : ℝ≥0∞) ^ 4 * Texp c))) =
      ENNReal.ofReal ((CL * (b : ℝ) ^ 4) ^ j * (Real.exp c * (4 * (Texp c).toReal))) := by
  have hT0 := ENNReal.toReal_nonneg (a := Texp c)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hT, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  push_cast
  ring

/-- **Growth**: `‖J_{m,j}^*F‖_{ν''} ≤ A₂ (e^L)^{2j} ‖F‖_ν` for `ν'' ≤ min(ν, c_L/2)`. -/
theorem jm_growth {ε : ℝ} {K : Construction N ε} {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL)
    (hlift : ∀ (i : Idx K.params) (j : ℕ), M2.LiftAll.BodyOf K.params cL CL (Kc K.params i 0)
      (Kc K.params i j) (jm K.params i j) j)
    {ν ν'' : ℝ} (h0 : 0 ≤ ν'') (h1 : ν'' ≤ ν) (h2 : ν'' ≤ cL / 2) (i : Idx K.params) (j : ℕ)
    (F : Form N 2) (hF : F.wnorm ν ≠ ⊤) :
    (formPullK (jm K.params i j) F).wnorm ν'' ≤ ENNReal.ofReal
      ((Real.exp (cL / 2) * (4 * (Texp (cL / 2)).toReal)) ^ 2 *
        Real.exp (Real.log (max 1 (CL * (K.params.b : ℝ) ^ 4))) ^ (j * 2) * (F.wnorm ν).toReal) := by
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  have hT := Texp_ne_top (half_pos hcL)
  have hT0 := ENNReal.toReal_nonneg (a := Texp (cL / 2))
  have h := wnorm_pull_le (K.params.b ^ j) (Nat.one_le_pow _ _ hb1) h0 h2 hcL.le
    (pow_nonneg hCL.le j) (jm K.params i j) (jm_decay (hlift i j)) F
  rw [growth_eq CL _ hCL.le _ j hT] at h
  refine h.trans ?_
  have hW : F.wnorm ν = ENNReal.ofReal (F.wnorm ν).toReal := (ENNReal.ofReal_toReal hF).symm
  refine (mul_le_mul_right (wnorm_mono F h1) _).trans ?_
  conv_lhs => rw [hW, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have hM : 0 < max 1 (CL * (K.params.b : ℝ) ^ 4) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Real.exp_log hM, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j)
    (by positivity)

/-- Coefficients from the symbol: `‖G(f,f')‖ ≤ 256(π²/4)² D` when `|k̂_G| ≤ D|k|⁴`. -/
theorem sup_of_sym {G : Form N 2}
    (hrep : ∀ e e' (X Y : Lie N), G ![e, e'] ![X, Y] = QuadForm.formKern G e e' * inner ℝ X Y)
    (hT : G.TransInv) (h4 : QuadForm.formNorm4 G ≠ ⊤) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ k, mnorm ((QuadForm.formKern G).symbolK k) ≤ D * kEuc k ^ 4) (fs : Fin 2 → Link ℤ) :
    ‖G fs‖ ≤ D * ((Real.pi ^ 2 / 4) ^ 2 * 256) := by
  refine (norm_rep_le hrep fs).trans ?_
  refine coef_le_sym (Lib.Resolvent.formKern_transInv hT) (fun e => (formKern_rows h4 e).1) (fun q hq => ?_) _ _
  refine (hb q).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have h1 := kEuc4_le_hsq2 hq
  have h2 := Lib.Misc.hsq_le q
  have h3 := Lib.Misc.hsq_nonneg q
  have h5 : hsq q ^ 2 ≤ 256 := by nlinarith
  calc kEuc q ^ 4 ≤ (Real.pi ^ 2 / 4) ^ 2 * hsq q ^ 2 := h1
    _ ≤ _ := by gcongr

/-- The decay step: from `s₀ = A₁u W` and `S₀ = A₂vW` to `C e^{-λj/2} W`. -/
theorem decay_final {A1 A2 lam L θ W : ℝ} {T : ℝ≥0∞} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hW : 0 ≤ W)
    (hlam : 0 < lam) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (hθL : θ * L ≤ lam / 4) (hT : T ≠ ⊤) (j : ℕ) :
    ENNReal.ofReal ((A1 * (Real.exp 0 * (Real.exp lam)⁻¹ ^ j) ^ 2 * W) ^ (1 - θ) *
      (A2 * Real.exp L ^ (j * 2) * W) ^ θ) * T ≤
      ENNReal.ofReal ((A1 ^ (1 - θ) * A2 ^ θ * T.toReal + 1) * Real.exp (-(lam / 2 * j))) *
        ENNReal.ofReal W := by
  rw [split3 hA1 hA2 (by positivity) (by positivity) hW]
  have hn := Lib.Misc.numeric_bound (l := 2) (a := 0) (by norm_num) hlam hθ0 hθ hθL j
  simp only [max_self, mul_zero, Real.exp_zero, one_mul] at hn ⊢
  have hT0' := ENNReal.toReal_nonneg (a := T)
  conv_lhs => rw [← ENNReal.ofReal_toReal hT]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hT0 := hT0'
  have hc : 0 ≤ A1 ^ (1 - θ) * A2 ^ θ := by positivity
  have he := Real.exp_pos (-(lam / 2 * j))
  calc A1 ^ (1 - θ) * A2 ^ θ * ((((Real.exp lam)⁻¹ ^ j) ^ 2) ^ (1 - θ) * (Real.exp L ^ (j * 2)) ^ θ) *
        W * T.toReal
      ≤ A1 ^ (1 - θ) * A2 ^ θ * Real.exp (-(lam / 2 * j)) * W * T.toReal := by gcongr
    _ ≤ (A1 ^ (1 - θ) * A2 ^ θ * T.toReal + 1) * Real.exp (-(lam / 2 * j)) * W := by
      nlinarith [mul_nonneg (mul_nonneg hc he.le) (mul_nonneg hW hT0), mul_nonneg he.le hW]

/-- **Part (ii) of l.scaling under `‖F‖_ν < ∞`.** -/
theorem part2 {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (hSym : Symbols.Stmt N ε K)
    (hQ : M2.QuadForm.Stmt N) : M2.ScalingAll.PartII N K.params := by
  intro ν hν
  obtain ⟨C4, hC4, h24⟩ := part2_4 hKm hFl hL hSym hQ
  obtain ⟨⟨CQ, -, hQF⟩, hQν, -⟩ := hQ
  obtain ⟨Cν, hCν, hN4⟩ := hQν ν hν
  obtain ⟨cL, CL, hcL, hCL, hlift⟩ := lift_body hL
  have hb3 : (3 : ℝ) ≤ K.params.b := by exact_mod_cast K.three_le_b
  have hlam : 0 < Real.log K.params.b := Real.log_pos (by linarith)
  have hL0 : 0 ≤ Real.log (max 1 (CL * (K.params.b : ℝ) ^ 4)) := Real.log_nonneg (le_max_left _ _)
  obtain ⟨θ, hθ0, hθ, hθL⟩ := Lib.Misc.exists_theta hlam hL0
  have hν'' : 0 < min ν (cL / 2) := lt_min hν (half_pos hcL)
  set ν'' := min ν (cL / 2)
  set A1 := C4 * ((Real.pi ^ 2 / 4) ^ 2 * 256) * Cν
  set A2 := (Real.exp (cL / 2) * (4 * (Texp (cL / 2)).toReal)) ^ 2
  set T := (4 * Texp (ν'' * θ / 2 / ((2 : ℕ) : ℝ))) ^ 2
  have hTt : T ≠ ⊤ := by have := Texp_ne_top (a := ν'' * θ / 2 / ((2 : ℕ) : ℝ)) (by positivity); finiteness
  refine ⟨Real.log K.params.b / 2, ν'' * θ / 2, A1 ^ (1 - θ) * A2 ^ θ * T.toReal + 1, by positivity,
    by positivity, by positivity, fun j J hJ F hS hT hSI hC hV hF => ?_⟩
  have h4 : QuadForm.formNorm4 F ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) (hN4 F)
  obtain ⟨hA, hSG, hTG, hSIG, hCG, hVG, h4G, hMx, hM0⟩ := h24 j J hJ F hS hT hSI hC hV h4
  obtain ⟨i, rfl⟩ := mem_JFam_iff.1 hJ
  have hgrow := jm_growth hcL hCL hlift hν''.le (min_le_left _ _) (min_le_right _ _) i j F hF
  have hν'le : ν'' * θ / 2 ≤ ν'' := by nlinarith
  refine ⟨hA, hSG, hTG, hSIG, hCG, hVG,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((wnorm_mono _ hν'le).trans hgrow), hMx, fun h0 => ?_⟩
  set W := (F.wnorm ν).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hN4W : (QuadForm.formNorm4 F).toReal ≤ Cν * W := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) (hN4 F)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCν.le] at this
  have hrepG := (hQF _ hSG hVG hTG hSIG hCG h4G).1
  have hb0 : 0 ≤ ((K.params.b : ℝ)⁻¹) ^ (2 * j) := by positivity
  have hsup : ∀ fs, ‖formPullK (jm K.params i j) F fs‖ ≤
      A1 * (Real.exp 0 * (Real.exp (Real.log K.params.b))⁻¹ ^ j) ^ 2 * W := fun fs => by
    have h := sup_of_sym hrepG hTG h4G (D := C4 * ((K.params.b : ℝ)⁻¹) ^ (2 * j) *
      (QuadForm.formNorm4 F).toReal) (by positivity)
      (fun k => (hM0 h0 k).trans (le_of_eq (by ring))) fs
    refine h.trans ?_
    rw [Real.exp_zero, one_mul, Real.exp_log (by positivity), ← pow_mul, mul_comm j 2]
    have hK4 : 0 ≤ (Real.pi ^ 2 / 4) ^ 2 * 256 := by positivity
    calc C4 * ((K.params.b : ℝ)⁻¹) ^ (2 * j) * (QuadForm.formNorm4 F).toReal *
          ((Real.pi ^ 2 / 4) ^ 2 * 256)
        = C4 * ((Real.pi ^ 2 / 4) ^ 2 * 256) * ((K.params.b : ℝ)⁻¹) ^ (2 * j) *
          (QuadForm.formNorm4 F).toReal := by ring
      _ ≤ C4 * ((Real.pi ^ 2 / 4) ^ 2 * 256) * ((K.params.b : ℝ)⁻¹) ^ (2 * j) * (Cν * W) := by
          gcongr
      _ = A1 * ((K.params.b : ℝ)⁻¹) ^ (2 * j) * W := by ring
  have hI := wnorm_interp _ hθ0 (by linarith) (by positivity) hsup hgrow
    (fun e i => fiber_exp_le (by positivity) i e)
  refine hI.trans ?_
  rw [← ENNReal.ofReal_toReal hF]
  exact decay_final (by positivity) (by positivity) hW hlam hθ0 hθ hθL hTt j

end YMFlow.M2.Proofs.ScalingAll
