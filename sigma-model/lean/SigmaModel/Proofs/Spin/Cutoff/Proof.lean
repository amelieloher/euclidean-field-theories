module

public import SigmaModel.Statements.Spin.Harmonic
public import SigmaModel.Proofs.Spin.Cutoff.Geometry
public import SigmaModel.Proofs.Spin.Cutoff.Profile
public import SigmaModel.Proofs.Spin.Cutoff.Rotation

/-!
# SpinCutoff

The smooth extension and the bound in `SpinCutoff.Stmt`, L3406–L3416.
The deterministic graph-chart value estimate is the named input `SpinValue.Stmt`.
-/

public section

open scoped ENNReal NNReal

namespace SigmaModel

open Bg SpinCutoffBounds

private theorem scaled_seminorm {S : Finset Lattice} {n l m : ℕ}
    {b J : ℝ} (hg : 0 < spinNoise b) (o : S)
    (q : Config S n) (hq : spinGood b 3 q) (F : (S → Amb n) → Tensor n l)
    (w : S → Amb n) (hw : SpinVelocity o b q ((spinNoise b / 2) • w)) :
    ENNReal.ofReal (spinNoise b) * ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q) w‖ ≤
      2 * (spinSize o b J q ^ m * spinSemi o b J m F) := by
  let u := (spinNoise b / 2) • w
  have hread : ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q) u‖ / spinSize o b J q ^ m ≤
      spinSemi o b J m F :=
    le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le u (le_iSup_of_le hw le_rfl)))
  have hfinite : spinSize o b J q ≠ ∞ := by
    unfold spinSize
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩
  have hzero : spinSize o b J q ≠ 0 := by
    unfold spinSize
    exact ne_of_gt (zero_lt_one.trans_le le_self_add)
  have h := (ENNReal.div_le_iff (pow_ne_zero m hzero) (ENNReal.pow_ne_top hfinite)).mp hread
  rw [mul_comm (spinSemi o b J m F)] at h
  have hscale : spinNoise b * ‖fderiv ℝ F (ambientConfig q) w‖ =
      (2 : ℝ) * ‖fderiv ℝ F (ambientConfig q) u‖ := by
    rw [show fderiv ℝ F (ambientConfig q) u =
      (spinNoise b / 2) • fderiv ℝ F (ambientConfig q) w from map_smul _ _ _,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [← ENNReal.ofReal_mul hg.le, hscale, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right h _

private theorem residual_velocity {S : Finset Lattice} {n : ℕ} {b : ℝ}
    (hg : 0 ≤ spinNoise b) (o y : S) (q : Config S n) (v : Amb n)
    (hv : ‖v‖ ≤ 1) (hTan : inner ℝ (q y : Amb n) v = 0)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (hAo : A (q o) = (Pi.single y v : S → Amb n) o)
    (hAn : ‖A‖ ≤ 1) :
    SpinVelocity o b q ((spinNoise b / 2) • (Pi.single y v - fun x => A (q x))) := by
  unfold SpinVelocity
  intro x
  simp only [Pi.smul_apply, Pi.sub_apply]
  have hAx : inner ℝ (q x : Amb n) (A (q x)) = 0 := by
    have h := (real_inner_comm (A (q x)) (q x : Amb n)).trans (hA (q x) (q x))
    linarith only [h]
  have hVx : inner ℝ (q x : Amb n) ((Pi.single y v : S → Amb n) x) = 0 := by
    by_cases hx : x = y
    · subst x
      simpa using hTan
    · simp [Pi.single_eq_of_ne hx]
  refine ⟨by rw [real_inner_smul_right, inner_sub_right, hAx, hVx, sub_zero, mul_zero], ?_⟩
  by_cases hx : x = o
  · subst x
    rw [hAo, sub_self, smul_zero, norm_zero]
    positivity
  have hdis : 1 ≤ euclNorm (x.1 - o.1) := one_le_distance fun h => hx (Subtype.ext h)
  have hw : ‖(Pi.single y v : S → Amb n) x - A (q x)‖ ≤ 2 := by
    have h1 := (norm_le_pi_norm (Pi.single y v : S → Amb n) x).trans
      (by simpa only [Pi.norm_single] using hv)
    have h2 := (A.le_opNorm (q x)).trans (by simpa only [norm_eq_of_mem_sphere, mul_one] using hAn)
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ spinNoise b / 2 * 2 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = spinNoise b := by ring
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hdis (n := 2)) hg

private noncomputable abbrev rotationConstant (n l : ℕ) : ℝ :=
  (Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l

private theorem test_differential_le {S : Finset Lattice} {n l m : ℕ} {b J : ℝ}
    (hg : 0 < spinNoise b) (hg1 : spinNoise b ≤ 1)
    (o y : S) (q : Config S n) (hq : spinGood b 3 q)
    (F : (S → Amb n) → Tensor n l) (hF : DifferentiableAt ℝ F (ambientConfig q))
    (heq : SpinTensorEquivariant F) (v : Amb n) (hv : ‖v‖ ≤ 1)
    (hTan : inner ℝ (q y : Amb n) v = 0) :
    ENNReal.ofReal (spinNoise b) * ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤
      2 * (spinSize o b J q ^ m * spinSemi o b J m F) +
        ENNReal.ofReal (rotationConstant n l) * ENNReal.ofReal ‖F (ambientConfig q)‖ := by
  let p := ambientConfig q
  let V : S → Amb n := Pi.single y v
  have hVo : inner ℝ (q o : Amb n) (V o) = 0 := by
    by_cases h : o = y
    · subst o
      simpa [V] using hTan
    · simp [V, Pi.single_eq_of_ne h]
  let A := spinGenerator (q o : Amb n) (V o)
  obtain ⟨hA, hAo, hAn, -⟩ := HorizontalGenerator.proof n (q o) (V o) hVo
  have hA1 : ‖A‖ ≤ 1 := hAn.le.trans ((norm_le_pi_norm V o).trans (by
    simpa only [V, Pi.norm_single] using hv))
  let a (x : S) := A (q x)
  let w := V - a
  have hres := scaled_seminorm (J := J) (m := m) hg o q hq F w
    (residual_velocity hg.le o y q v hv hTan A hA hAo hA1)
  have hrot : spinNoise b * ‖fderiv ℝ F p a‖ ≤ rotationConstant n l * ‖F p‖ := by
    calc
      _ ≤ 1 * ‖fderiv ℝ F p a‖ := mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        refine (common_rotation_le heq hF A hA).trans ?_
        have h := mul_le_mul_of_nonneg_left hA1
          (show 0 ≤ rotationConstant n l by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_right h (norm_nonneg (F p))
  have hV : V = w + a := (sub_add_cancel V a).symm
  change ENNReal.ofReal (spinNoise b) * ENNReal.ofReal ‖fderiv ℝ F p V‖ ≤ _
  rw [hV, map_add]
  calc
    _ ≤ ENNReal.ofReal (spinNoise b) *
        (ENNReal.ofReal ‖fderiv ℝ F p w‖ + ENNReal.ofReal ‖fderiv ℝ F p a‖) := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (norm_add_le _ _)) _
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add hres ?_
      rw [← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hrot

private theorem cutoff_site_le {S : Finset Lattice} {n l m : ℕ} {b J B : ℝ}
    (hg : 0 < spinNoise b) (hg1 : spinNoise b ≤ 1) (o y : S)
    (q : Config S n) (hq : spinGood b 3 q)
    (F : (S → Amb n) → Tensor n l) (hF : DifferentiableAt ℝ F (ambientConfig q))
    (heq : SpinTensorEquivariant F) (c : (S → Amb n) → ℝ)
    (hc : DifferentiableAt ℝ c (ambientConfig q)) (hcr : 0 ≤ c (ambientConfig q) ∧
      c (ambientConfig q) ≤ 1)
    (hcd : ∀ v : S → Amb n, ‖v‖ ≤ 1 →
      spinNoise b * ‖fderiv ℝ c (ambientConfig q) v‖ ≤ B) :
    ENNReal.ofReal (spinNoise b) * spinSiteDeriv (fun p => c p • F p) q y ≤
      2 * (spinSize o b J q ^ m * spinSemi o b J m F) +
        (ENNReal.ofReal (rotationConstant n l) + ENNReal.ofReal B) *
          ENNReal.ofReal ‖F (ambientConfig q)‖ := by
  simp only [spinSiteDeriv, ENNReal.mul_iSup]
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
  let p := ambientConfig q
  let V : S → Amb n := Pi.single y v
  have hnormV : ‖V‖ ≤ 1 := by simpa only [V, Pi.norm_single] using hv
  have hprod : ‖fderiv ℝ (fun p => c p • F p) p V‖ ≤
      ‖fderiv ℝ F p V‖ + ‖fderiv ℝ c p V‖ * ‖F p‖ := by
    rw [fderiv_fun_smul hc hF, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hcr.1, norm_smul]
    exact add_le_add_left (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hcr.2 (norm_nonneg (fderiv ℝ F p V))) _
  have hterm : ENNReal.ofReal (spinNoise b) *
      (ENNReal.ofReal ‖fderiv ℝ c p V‖ * ENNReal.ofReal ‖F p‖) ≤
      ENNReal.ofReal B * ENNReal.ofReal ‖F p‖ := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hg.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hcd V hnormV)) _
  apply (mul_le_mul_right (ENNReal.ofReal_le_ofReal hprod) _).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
    mul_add]
  have ht' := add_le_add (test_differential_le (J := J) (m := m) hg hg1 o y q hq
    F hF heq v hv ht) hterm
  rwa [add_assoc, ← add_mul] at ht'

private theorem sum_estimate {S : Finset Lattice} {n l m : ℕ} {b J B U V : ℝ}
    (hg : 0 < spinNoise b) (hg1 : spinNoise b ≤ 1) (o : S)
    (q : Config S n) (hq : spinGood b 3 q)
    (F : (S → Amb n) → Tensor n l) (hF : DifferentiableAt ℝ F (ambientConfig q))
    (heq : SpinTensorEquivariant F) (c : (S → Amb n) → ℝ)
    (hc : DifferentiableAt ℝ c (ambientConfig q)) (hcr : 0 ≤ c (ambientConfig q) ∧
      c (ambientConfig q) ≤ 1)
    (hcd : ∀ v : S → Amb n, ‖v‖ ≤ 1 →
      spinNoise b * ‖fderiv ℝ c (ambientConfig q) v‖ ≤ B)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsize : spinSize o b J q ≤ ENNReal.ofReal U)
    (hvalue : ENNReal.ofReal ‖F (ambientConfig q)‖ ≤ ENNReal.ofReal V * spinSemi o b J m F) :
    ENNReal.ofReal ‖c (ambientConfig q) • F (ambientConfig q)‖ +
      ENNReal.ofReal (spinNoise b) * ∑ y, spinSiteDeriv (fun p => c p • F p) q y ≤
      ENNReal.ofReal (V + (Fintype.card S : ℝ) * (2 * U ^ m + (rotationConstant n l + B) * V)) *
        spinSemi o b J m F := by
  let P := spinSemi o b J m F
  let R := rotationConstant n l
  let D := 2 * U ^ m + (R + B) * V
  have hR : 0 ≤ R := by positivity
  have hD : 0 ≤ D := by positivity
  have hval : ENNReal.ofReal ‖c (ambientConfig q) • F (ambientConfig q)‖ ≤
      ENNReal.ofReal V * P := by
    rw [norm_smul, Real.norm_of_nonneg hcr.1]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hvalue
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcr.2 (norm_nonneg (F (ambientConfig q)))
  have hs (y : S) :
      ENNReal.ofReal (spinNoise b) * spinSiteDeriv (fun p => c p • F p) q y ≤
        ENNReal.ofReal D * P := by
    refine (cutoff_site_le (J := J) (m := m) hg hg1 o y q hq F hF heq c hc hcr hcd).trans ?_
    have h₁ := mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' hsize m) P) (2 : ℝ≥0∞)
    have h₂ := mul_le_mul_right hvalue (ENNReal.ofReal R + ENNReal.ofReal B)
    refine (add_le_add h₁ h₂).trans_eq ?_
    change _ = ENNReal.ofReal (2 * U ^ m + (R + B) * V) * P
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow hU, ENNReal.ofReal_mul (add_nonneg hR hB), ENNReal.ofReal_add hR hB]
    simp only [add_mul, mul_assoc]
    rfl
  rw [Finset.mul_sum]
  refine (add_le_add hval (Finset.sum_le_sum fun y _ => hs y)).trans_eq ?_
  change _ = ENNReal.ofReal (V + (Fintype.card S : ℝ) * D) * P
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.ofReal_add hV (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, add_mul, mul_assoc]

private theorem cutoff_outside {S : Finset Lattice} {n l : ℕ} {χ : ℝ → ℝ} {b : ℝ}
    (hzero : ∀ x ≥ 2, χ x = 0) (hd : 0 < spinNoise b * Real.log b ^ 2)
    (F : (S → Amb n) → Tensor n l) (q : Config S n) (hq : ¬ spinGood b 3 q) :
    ENNReal.ofReal ‖spinChordCutoff χ b (ambientConfig q) • F (ambientConfig q)‖ +
      ENNReal.ofReal (spinNoise b) * ∑ y, spinSiteDeriv (fun p => spinChordCutoff χ b p • F p) q y =
        0 := by
  simp only [spinGood, not_forall, not_le] at hq
  obtain ⟨e, he, hb⟩ := hq
  have hl : 2 * (spinNoise b * Real.log b ^ 2) <
      ‖ambientConfig q e.2 - ambientConfig q e.1‖ := lt_trans (by nlinarith only [hd]) hb
  have heq : (fun p => spinChordCutoff χ b p • F p) =ᶠ[nhds (ambientConfig q)] 0 :=
    (cutoff_eventually_zero hzero hd he hl).mono fun p hp => by
      change spinChordCutoff χ b p • F p = 0
      rw [show spinChordCutoff χ b p = 0 from hp, zero_smul]
  have hv : spinChordCutoff χ b (ambientConfig q) • F (ambientConfig q) = 0 :=
    heq.eq_of_nhds
  simp [hv, spinSiteDeriv, heq.fderiv_eq]

private theorem scaled_cutoff_le {b : ℝ} {o : Lattice} {n : ℕ} {χ : ℝ → ℝ} {M : ℝ≥0}
    (hg : 0 < spinNoise b) (hb : 1 ≤ Real.log b) (hM : LipschitzWith M χ)
    (hχ : ContDiff ℝ 1 χ) (hone : ∀ x ≤ 1, χ x = 1)
    (hr : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (p v : spinWindow o (spinRadius 1 b) → Amb n) (hv : ‖v‖ ≤ 1) :
    spinNoise b * ‖fderiv ℝ (spinChordCutoff χ b) p v‖ ≤
      1250 * (M : ℝ) * (1 + Real.log b) ^ 40 := by
  let N : ℝ := (spinBonds (spinWindow o (spinRadius 1 b))).card
  have hL : 1 ≤ Real.log b ^ 2 := one_le_pow₀ hb
  have hM' : 0 ≤ 2 * (M : ℝ) := by positivity
  have hd : 0 < spinNoise b * Real.log b ^ 2 := mul_pos hg (zero_lt_one.trans_le hL)
  calc
    _ ≤ spinNoise b * (N * (2 * (M : ℝ) * ‖v‖ / (spinNoise b * Real.log b ^ 2))) :=
      mul_le_mul_of_nonneg_left (cutoff_differential_le hM hχ hone hr hd p v) hg.le
    _ = N * (2 * (M : ℝ) * ‖v‖ / Real.log b ^ 2) := by
      field_simp [hg.ne']
    _ ≤ N * (2 * (M : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_self (by positivity) hL).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hM')
    _ ≤ (625 * (1 + Real.log b) ^ 40) * (2 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (bond_card_le o (zero_le_one.trans hb)) (by positivity)
    _ = _ := by ring

private theorem polynomial_bound {σ N C R D : ℝ} {m : ℕ}
    (hσ : 1 ≤ σ) (hcard : N ≤ 25 * σ ^ 20)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hD : 0 ≤ D) :
    let V := C * (7 * σ ^ 2) ^ (m + 1)
    V + N * (2 * (7 * σ ^ 2) ^ m + (R + D * σ ^ 40) * V) ≤
      (C * 7 ^ (m + 1) +
        25 * (2 * 7 ^ m + (R + D) * (C * 7 ^ (m + 1)))) * σ ^ (60 + 2 * (m + 1)) := by
  let k := 2 * (m + 1)
  let C₀ := C * 7 ^ (m + 1)
  let C₁ := 2 * 7 ^ m + (R + D) * C₀
  have hv : C * (7 * σ ^ 2) ^ (m + 1) = C₀ * σ ^ k := by
    simp only [C₀, k, mul_pow, ← pow_mul, mul_assoc]
  have hrem : 2 * (7 * σ ^ 2) ^ m ≤ (2 * 7 ^ m) * σ ^ (40 + k) := by
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ (by dsimp [k]; omega)) (by positivity)
  have hRD : R + D * σ ^ 40 ≤ (R + D) * σ ^ 40 := by
    rw [add_mul]
    exact add_le_add_left
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hσ (n := 40)) hR) _
  have hsite : 2 * (7 * σ ^ 2) ^ m + (R + D * σ ^ 40) * (C₀ * σ ^ k) ≤
      C₁ * σ ^ (40 + k) := by
    refine (add_le_add hrem (mul_le_mul_of_nonneg_right hRD (by positivity))).trans_eq ?_
    dsimp [C₁]
    rw [pow_add, add_mul]
    ring
  change C * (7 * σ ^ 2) ^ (m + 1) + _ ≤ (C₀ + 25 * C₁) * σ ^ (60 + k)
  rw [hv]
  calc
    _ ≤ C₀ * σ ^ (60 + k) + (25 * σ ^ 20) * (C₁ * σ ^ (40 + k)) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ (by omega)) (by positivity))
        (mul_le_mul hcard hsite (by positivity) (by positivity))
    _ = _ := by
      rw [show 60 + k = 20 + (40 + k) by omega, pow_add]
      ring

theorem SpinCutoff.proof_of (h : SpinValue.Stmt) : SpinCutoff.Stmt := by
  intro n l m _ _ χ hχ hr hone hzero J hJ
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨M, hM⟩ := profile_lipschitz hχ₁ hone hzero
  obtain ⟨C, b₁, hC, hb₁, hval⟩ := h m J hJ
  let K := 60 + 2 * (m + 1)
  let R := rotationConstant n l
  let D := 1250 * (M : ℝ)
  let C' := C * 7 ^ (m + 1) + 25 * (2 * 7 ^ m + (R + D) * (C * 7 ^ (m + 1)))
  refine ⟨C', max b₁ (Real.exp 1), K, by positivity,
    hb₁.trans_le (le_max_left _ _), ?_⟩
  intro b hb o S o' ho F hF heq halign F'
  have hb' : b₁ ≤ b := (le_max_left _ _).trans hb
  have hbexp : Real.exp 1 ≤ b := (le_max_right _ _).trans hb
  have hlog : 1 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 : ℝ)) hbexp
  have hbpos : 0 < b := (Real.exp_pos _).trans_le hbexp
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr hbpos)
  have hg1 : spinNoise b ≤ 1 := by
    have hb2 : (1 : ℝ) ≤ b := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)).trans
        hbexp
    have hs : 1 ≤ Real.sqrt b := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb2
    exact inv_le_one_of_one_le₀ hs
  have hd : 0 < spinNoise b * Real.log b ^ 2 :=
    mul_pos hg (pow_pos (zero_lt_one.trans_le hlog) _)
  let c : (S → Amb n) → ℝ := spinChordCutoff χ b
  have hc : ContDiff ℝ 1 c := cutoff_smooth hχ₁ hone
  refine ⟨cutoff_test_smooth hc hzero hd hF, ?_⟩
  intro q
  by_cases hq : spinGood b 3 q
  · let σ := 1 + Real.log b
    let U := 7 * σ ^ 2
    let V := C * U ^ (m + 1)
    let B := D * σ ^ 40
    have hσ : 1 ≤ σ := by dsimp [σ]; linarith
    have hsize : spinSize o' b J q ≤ ENNReal.ofReal U :=
      (size_le o' ho hg hJ q hq).trans (ENNReal.ofReal_le_ofReal (by
        dsimp [U, σ]
        nlinarith only [hlog, sq_nonneg (Real.log b)]))
    have hvalue : ENNReal.ofReal ‖F (ambientConfig q)‖ ≤
        ENNReal.ofReal V * spinSemi o' b J m F := by
      refine (hval n b hb' o o' ho F hF halign q hq).trans ?_
      change _ ≤ ENNReal.ofReal (C * U ^ (m + 1)) * _
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (by positivity)]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hsize _) _) _
    obtain ⟨W, hW, hFW, hmem⟩ := hF
    have hdiff : DifferentiableAt ℝ F (ambientConfig q) :=
      (hFW.contDiffAt (hW.mem_nhds (hmem q hq))).differentiableAt (by simp)
    have hbound := sum_estimate (B := B) (U := U) (V := V) hg hg1 o' q hq F hdiff heq.2 c
      (hc.differentiable (by simp) _) (cutoff_range hr _)
      (scaled_cutoff_le hg hlog hM hχ₁ hone hr (ambientConfig q))
      (show 0 ≤ B by positivity) (show 0 ≤ U by positivity) (show 0 ≤ V by positivity) hsize hvalue
    refine hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact polynomial_bound hσ (window_card_le o (zero_le_one.trans hlog)) hC.le
      (show 0 ≤ R by positivity) (show 0 ≤ D by positivity)
  · rw [cutoff_outside hzero hd F q hq]
    exact bot_le

end SigmaModel
