module

public import YMFlow.M2.Statements.Main
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Proofs.Exit.Analysis
public import YMFlow.M2.Proofs.Exit.Induct

/-!
# Corollary 4.8 (c.exit): the coefficients down to the exit radius

The proof of 04:280-326 with `θ` for `51/121`. Step 1 for one step is `step_core` (Exit/Analysis), Step 2
is `induct` (Exit/Induct); this file bounds `y_m - β_m` (p.coefficients, the limits of p.perturbative and
the two-loop number), computes `κ log R_e = Φ(β) - κ log(1/δ)` and (e.hM), and assembles Step 3.
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.Exit

variable {N : ℕ} {ε : ℝ}

/-- `|y_m - β_m| ≤ B` whenever `β_m ≥ 1` (`s_m`, `s'_m` are bounded: p.coefficients and (iv) of
p.perturbative with `a_{∞,2} = -θκ² log b`). -/
theorem y_sub_bound (K : Construction N ε) (θ : ℝ) (hθ : K.IsTwoLoopNumber θ)
    (hC1 : M2.Coefficients1.Stmt N ε K) (Fd : M2.PertFlow K 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Flow K) (m : ℕ), 1 ≤ F.βs m → |F.ySeqTh θ Fd.a m - F.βs m| ≤ B := by
  obtain ⟨-, ⟨r, C, hr, hb⟩, -, -⟩ := hC1 2 (by norm_num) Fd
  obtain ⟨B1, hB1, hs1⟩ := sum_bdd_of_exp (fun i => Fd.a i 1 + kappa N * Real.log K.b) C r hr hb
  obtain ⟨c', ν, hc', -, ⟨C2, hC2⟩, -⟩ := Fd.isLimit
  have hg : Tendsto (fun m : ℕ => C2 * Real.exp (-(c' * m))) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c')).le
      (by rw [Real.exp_lt_one_iff]; linarith)).const_mul C2
    rw [mul_zero] at h
    refine h.congr (fun m => ?_)
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hlim : Fd.ainf 2 = -(θ * kappa N ^ 2 * Real.log K.b) := by
    have h1 := hθ.2 2 Fd.c Fd.Cj Fd.a Fd.W le_rfl Fd.isFlow
    have h2 : Tendsto (fun m => Fd.a m 2 - Fd.ainf 2) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => by
        rw [Real.norm_eq_abs]; exact hC2 m 2 (by norm_num) le_rfl) hg
    exact tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.mp h2) h1
  have hb2 : ∀ i : ℕ, |Fd.a i 2 + θ * kappa N ^ 2 * Real.log K.b| ≤ C2 * Real.exp (-(c' * i)) := by
    intro i
    have := hC2 i 2 (by norm_num) le_rfl
    rwa [hlim, sub_neg_eq_add] at this
  obtain ⟨B2, hB2, hs2⟩ := sum_bdd_of_exp _ C2 c' hc' hb2
  refine ⟨B1 + B2, by positivity, fun F m hβ => ?_⟩
  have e : F.ySeqTh θ Fd.a m - F.βs m =
      sSeq N K.b Fd.a m + sSeq'Th N K.b θ Fd.a m / F.βs m := by
    unfold Flow.ySeqTh; ring
  rw [e]
  have h1 : |sSeq N K.b Fd.a m| ≤ B1 := by unfold sSeq; rw [abs_neg]; exact hs1 m
  have h2 : |sSeq'Th N K.b θ Fd.a m| ≤ B2 := by unfold sSeq'Th; rw [abs_neg]; exact hs2 m
  have h3 : |sSeq'Th N K.b θ Fd.a m / F.βs m| ≤ B2 := by
    rw [abs_div, abs_of_pos (show 0 < F.βs m by linarith)]
    exact (div_le_self (abs_nonneg _) hβ).trans h2
  calc |sSeq N K.b Fd.a m + sSeq'Th N K.b θ Fd.a m / F.βs m|
      ≤ |sSeq N K.b Fd.a m| + |sSeq'Th N K.b θ Fd.a m / F.βs m| := abs_add_le _ _
    _ ≤ B1 + B2 := by linarith

/-- `y_m` reads only `a_{m,1}`, `a_{m,2}`. -/
theorem ySeqTh_congr {K : Construction N ε} (F : Flow K) (θ : ℝ) (a a' : ℕ → ℕ → ℝ)
    (h : ∀ m h, 1 ≤ h → h ≤ 2 → a m h = a' m h) (m : ℕ) :
    F.ySeqTh θ a m = F.ySeqTh θ a' m := by
  have h1 : ∀ i, a i 1 = a' i 1 := fun i => h i 1 le_rfl one_le_two
  have h2 : ∀ i, a i 2 = a' i 2 := fun i => h i 2 one_le_two le_rfl
  simp only [Flow.ySeqTh, sSeq, sSeq'Th, h1, h2]

/-- `κ log R_e = Φ(β) + κ log δ` (e.Re). -/
theorem kappa_log_exitRadius (θ δ β : ℝ) (hN : 2 ≤ N) (hδ : 0 < δ) (hβ : 0 < β) :
    kappa N * Real.log (exitRadiusTh N θ δ β) = exitPhiTh N θ β + kappa N * Real.log δ := by
  unfold exitRadiusTh exitPhiTh oneLoopExponent
  rw [Real.log_mul (mul_pos hδ (Real.rpow_pos_of_pos hβ _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hδ.ne' (Real.rpow_pos_of_pos hβ _).ne', Real.log_rpow hβ, Real.log_exp]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold kappa
  field_simp
  ring

/-- The facts on `β ≥ β̄` (Step 3, 04:315): `Φ(β)` is between `3β/4` and `5β/4`, above
`D + β_* + κ log b`, and `Φ(β) ≤ h_0 < Φ(β) + κ log b` for `n = n(β)` ((e.hzero), 04:303-305). -/
theorem beta_facts (K : Construction N ε) (θ D c : ℝ) (hK : 0 < kappa N * Real.log K.b)
    (hc0 : 0 ≤ c) (hc : ∀ y : ℝ, 0 < y → |θ * kappa N| * Real.log y ≤ 1 / 16 * y + c)
    (hD : 0 ≤ D) (β : ℝ)
    (hβ : 1 + 6 * c + 2 * (kappa N * Real.log K.b) +
      2 * (D + K.βstar + kappa N * Real.log K.b) ≤ β) :
    1 ≤ β ∧ D + K.βstar + kappa N * Real.log K.b ≤ exitPhiTh N θ β ∧
      exitPhiTh N θ β ≤ 5 / 4 * β ∧ 3 / 4 * β ≤ exitPhiTh N θ β ∧
      exitPhiTh N θ β ≤ hseq N K.b K.βstar (K.exitStepsTh θ β) 0 ∧
      hseq N K.b K.βstar (K.exitStepsTh θ β) 0 < exitPhiTh N θ β + kappa N * Real.log K.b := by
  have hst := K.three_le_βstar
  have hβ1 : 1 ≤ β := by linarith
  have hlog : |θ * kappa N * Real.log β| ≤ β / 4 := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hβ1)]
    have := hc β (by linarith)
    linarith
  have hl := abs_le.mp hlog
  have hΦ : exitPhiTh N θ β = β - θ * kappa N * Real.log β := rfl
  have hΦ1 : D + K.βstar + kappa N * Real.log K.b ≤ exitPhiTh N θ β := by linarith
  have hx : 0 ≤ (exitPhiTh N θ β - K.βstar) / (kappa N * Real.log K.b) :=
    div_nonneg (by linarith) hK.le
  have c1 := Nat.le_ceil ((exitPhiTh N θ β - K.βstar) / (kappa N * Real.log K.b))
  have c2 := Nat.ceil_lt_add_one hx
  have e := hseq_eq N K.b K.βstar (K.exitStepsTh θ β) 0
  simp only [Nat.cast_zero, sub_zero] at e
  unfold Construction.exitStepsTh at e ⊢
  have m1 : (exitPhiTh N θ β - K.βstar) / (kappa N * Real.log K.b) * (kappa N * Real.log K.b) =
      exitPhiTh N θ β - K.βstar := div_mul_cancel₀ _ hK.ne'
  have m2 := mul_le_mul_of_nonneg_right c1 hK.le
  have m3 := mul_lt_mul_of_pos_right c2 hK
  refine ⟨hβ1, hΦ1, by linarith, by linarith, by linarith, by linarith⟩

/-- (e.hM) (04:317-321): if `κ log R_e = Φ(β) - D` and `Φ(β) ≤ h_0 < Φ(β) + κ log b`, then the exit
level `M` has `D ≤ h_M < D + 2κ log b`. -/
theorem hM_bounds (K : Construction N ε) (θ δ D β : ℝ) (n M : ℕ) (hκ : 0 < kappa N)
    (hR : 0 < exitRadiusTh N θ δ β)
    (hlogR : kappa N * Real.log (exitRadiusTh N θ δ β) = exitPhiTh N θ β - D)
    (h0 : exitPhiTh N θ β ≤ hseq N K.b K.βstar n 0)
    (h0' : hseq N K.b K.βstar n 0 < exitPhiTh N θ β + kappa N * Real.log K.b)
    (hM : K.IsExitLevelTh θ δ β M) :
    D ≤ hseq N K.b K.βstar n M ∧
      hseq N K.b K.βstar n M < D + 2 * (kappa N * Real.log K.b) := by
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have l1 := Real.log_le_log (pow_pos (by linarith) _) hM.1
  have l2 := Real.log_lt_log hR hM.2
  rw [Real.log_pow] at l1 l2
  have k1 := mul_le_mul_of_nonneg_left l1 hκ.le
  have k2 := mul_lt_mul_of_pos_left l2 hκ
  have e := hseq_eq N K.b K.βstar n M
  have e0 := hseq_eq N K.b K.βstar n 0
  push_cast at k2 e0
  constructor <;> linarith

/-- `R_e > 0`, `R_e ≥ 1` and `κ log R_e = Φ(β) - D` for `δ = e^{-D/κ}` and `Φ(β) ≥ D` (Step 3, 04:317). -/
theorem radius_facts (θ D β : ℝ) (hN : 2 ≤ N) (hκ : 0 < kappa N) (hβ : 0 < β)
    (hΦ : D ≤ exitPhiTh N θ β) :
    0 < exitRadiusTh N θ (Real.exp (-(D / kappa N))) β ∧
      1 ≤ exitRadiusTh N θ (Real.exp (-(D / kappa N))) β ∧
      kappa N * Real.log (exitRadiusTh N θ (Real.exp (-(D / kappa N))) β) = exitPhiTh N θ β - D := by
  have hR : 0 < exitRadiusTh N θ (Real.exp (-(D / kappa N))) β := by
    unfold exitRadiusTh
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hβ _)) (Real.exp_pos _)
  have hlog : kappa N * Real.log (exitRadiusTh N θ (Real.exp (-(D / kappa N))) β) =
      exitPhiTh N θ β - D := by
    rw [kappa_log_exitRadius θ _ β hN (Real.exp_pos _) hβ, Real.log_exp]
    field_simp
    ring
  refine ⟨hR, ?_, hlog⟩
  rw [← Real.log_nonneg_iff hR]
  exact le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hκ

/-- `M < n ≤ M + j` (04:322-324) from (e.hM), `D > β_*` and `j ≥ 2 + D/(κ log b)`. -/
theorem steps_bounds (K : Construction N ε) (D : ℝ) (n M j : ℕ) (hK : 0 < kappa N * Real.log K.b)
    (hD : K.βstar < D) (hj : 2 + D / (kappa N * Real.log K.b) ≤ j)
    (h1 : D ≤ hseq N K.b K.βstar n M)
    (h2 : hseq N K.b K.βstar n M < D + 2 * (kappa N * Real.log K.b)) : M < n ∧ n ≤ M + j := by
  have e := hseq_eq N K.b K.βstar n M
  have hst := K.three_le_βstar
  constructor
  · by_contra hcon
    have : (n : ℝ) ≤ M := by exact_mod_cast not_lt.mp hcon
    have : ((n : ℝ) - M) * (kappa N * Real.log K.b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le
    linarith
  · have h3 : ((n : ℝ) - M) * (kappa N * Real.log K.b) <
        (D / (kappa N * Real.log K.b) + 2) * (kappa N * Real.log K.b) := by
      rw [add_mul, div_mul_cancel₀ _ hK.ne']; linarith
    have h4 := lt_of_mul_lt_mul_right h3 hK.le
    have : (n : ℝ) < M + j := by linarith
    have : n < M + j := by exact_mod_cast this
    omega

/-- **Step 3** (04:315-326): the exit data for `β_**`, with `C = 4κ log b + A`. -/
theorem exit_data (K : Construction N ε) (θ : ℝ) (hP : M2.Perturbative.Stmt N ε K)
    (Fd : M2.PertFlow K 2) (A c hs : ℝ) (hκ : 0 < kappa N) (hK : 0 < kappa N * Real.log K.b)
    (hA : 0 ≤ A) (hc0 : 0 ≤ c) (hc : ∀ y : ℝ, 0 < y → |θ * kappa N| * Real.log y ≤ 1 / 16 * y + c)
    (hs0 : K.βstar < hs)
    (hind : ∀ (F : Flow K) (β : ℝ), 0 < β → F.βs 0 = β →
      exitPhiTh N θ β ≤ hseq N K.b K.βstar F.n 0 →
      hseq N K.b K.βstar F.n 0 < exitPhiTh N θ β + kappa N * Real.log K.b →
      ∀ m : ℕ, hs ≤ hseq N K.b K.βstar F.n m →
        F.Def m ∧ hseq N K.b K.βstar F.n m / 2 ≤ F.βs m ∧ F.βs m ≤ 2 * hseq N K.b K.βstar F.n m ∧
          0 < F.ySeqTh θ Fd.a m ∧
          |exitPhiTh N θ (F.ySeqTh θ Fd.a m) - exitPhiTh N θ β + m * (kappa N * Real.log K.b)| ≤
            A * (1 / F.ySeqTh θ Fd.a m - 1 / β))
    (βss : ℝ) :
    ∃ δ : ℝ, ∃ j : ℕ, ∃ βbar : ℝ,
      K.ExitAtTh θ (4 * (kappa N * Real.log K.b) + A) βss δ j βbar := by
  have hst := K.three_le_βstar
  have hD0 : 0 ≤ 2 * hs + 2 * |βss| := by have := abs_nonneg βss; linarith
  have hDb : K.βstar < 2 * hs + 2 * |βss| := by have := abs_nonneg βss; linarith
  refine ⟨Real.exp (-((2 * hs + 2 * |βss|) / kappa N)),
    ⌈2 + (2 * hs + 2 * |βss|) / (kappa N * Real.log K.b)⌉₊,
    1 + 6 * c + 2 * (kappa N * Real.log K.b) +
      2 * ((2 * hs + 2 * |βss|) + K.βstar + kappa N * Real.log K.b), ?_⟩
  have hj := Nat.le_ceil (2 + (2 * hs + 2 * |βss|) / (kappa N * Real.log K.b))
  have hlog1δ : kappa N * Real.log (1 / Real.exp (-((2 * hs + 2 * |βss|) / kappa N))) =
      2 * hs + 2 * |βss| := by
    rw [one_div, Real.log_inv, Real.log_exp]; field_simp
  refine ⟨⟨Real.exp_pos _, by positivity, fun β hβ => ?_⟩, by positivity,
    fun β hβ M hMl F ⟨hFn, hF0, _⟩ => ?_⟩
  · obtain ⟨hβ1, hΦ1, hΦ2, hΦ3, h0, h0'⟩ := beta_facts K θ (2 * hs + 2 * |βss|) c hK hc0 hc hD0 β hβ
    obtain ⟨hR, hR1, hlogR⟩ := radius_facts θ (2 * hs + 2 * |βss|) β K.two_le_N hκ (by linarith) (by linarith)
    have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
    obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near hR1 hb
    have hMl : K.IsExitLevelTh θ _ β M := ⟨hM1, hM2⟩
    obtain ⟨hD1, hD2⟩ := hM_bounds K θ _ _ β _ M hκ hR hlogR h0 h0' hMl
    obtain ⟨hMn, hnj⟩ := steps_bounds K _ _ M _ hK hDb hj hD1 hD2
    exact ⟨M, hMl, hMn, hnj, by linarith, by linarith⟩
  · obtain ⟨hβ1, hΦ1, -, -, h0, h0'⟩ := beta_facts K θ (2 * hs + 2 * |βss|) c hK hc0 hc hD0 β hβ
    obtain ⟨hR, -, hlogR⟩ := radius_facts θ (2 * hs + 2 * |βss|) β K.two_le_N hκ (by linarith) (by linarith)
    rw [← hFn] at h0 h0'
    obtain ⟨hD1, hD2⟩ := hM_bounds K θ _ _ β F.n M hκ hR hlogR h0 h0' hMl
    have hI := hind F β (by linarith) hF0 h0 h0'
    have := abs_nonneg βss
    obtain ⟨-, hlo, hhi, -, -⟩ := hI M (by linarith)
    have hC : 0 < 4 * (kappa N * Real.log K.b) + A := by positivity
    have hm_ok : ∀ m : ℕ, (m : ℝ) ≤ M + F.βs M / (4 * (kappa N * Real.log K.b) + A) →
        hs ≤ hseq N K.b K.βstar F.n m := by
      intro m hm
      have e1 := hseq_eq N K.b K.βstar F.n m
      have e2 := hseq_eq N K.b K.βstar F.n M
      have hq : kappa N * Real.log K.b / (4 * (kappa N * Real.log K.b) + A) ≤ 1 / 4 := by
        rw [div_le_iff₀ hC]; linarith
      have h5 : F.βs M * (kappa N * Real.log K.b / (4 * (kappa N * Real.log K.b) + A)) ≤
          F.βs M * (1 / 4) := mul_le_mul_of_nonneg_left hq (by linarith)
      have h6 : ((m : ℝ) - M) * (kappa N * Real.log K.b) ≤
          F.βs M / (4 * (kappa N * Real.log K.b) + A) * (kappa N * Real.log K.b) :=
        mul_le_mul_of_nonneg_right (by linarith) hK.le
      have h7 : F.βs M / (4 * (kappa N * Real.log K.b) + A) * (kappa N * Real.log K.b) =
          F.βs M * (kappa N * Real.log K.b / (4 * (kappa N * Real.log K.b) + A)) := by ring
      have := abs_nonneg βss
      linarith
    refine ⟨⟨by rw [hlog1δ]; linarith, by rw [hlog1δ]; linarith⟩, hlo, hhi,
      by have := le_abs_self βss; linarith, fun m hm => (hI m (hm_ok m hm)).1,
      fun q c' Cj a W hq hflow m hm => ?_⟩
    have hu := (hP.2 q 2 c' Fd.c Cj Fd.Cj a Fd.a W Fd.W hflow Fd.isFlow).1
    have hya : F.ySeqTh θ a m = F.ySeqTh θ Fd.a m :=
      ySeqTh_congr F θ a Fd.a (fun m h h1 h2 => hu m h h1 (by rw [min_eq_right hq]; exact h2)) m
    rw [hya]
    obtain ⟨-, -, -, hy0, hclk⟩ := hI m (hm_ok m hm)
    refine ⟨hy0, ?_⟩
    have e : exitPhiTh N θ (F.ySeqTh θ Fd.a m) - (exitPhiTh N θ β - m * kappa N * Real.log K.b) =
        exitPhiTh N θ (F.ySeqTh θ Fd.a m) - exitPhiTh N θ β + m * (kappa N * Real.log K.b) := by
      ring
    rw [e]
    have hβ0 : 0 < 1 / β := by
      have : 0 < β := by linarith
      positivity
    calc _ ≤ A * (1 / F.ySeqTh θ Fd.a m - 1 / β) := hclk
      _ ≤ A * (1 / F.ySeqTh θ Fd.a m) := mul_le_mul_of_nonneg_left (by linarith) hA
      _ = A / F.ySeqTh θ Fd.a m := by ring
      _ ≤ (4 * (kappa N * Real.log K.b) + A) / F.ySeqTh θ Fd.a m :=
          div_le_div_of_nonneg_right (by linarith) hy0.le

/-- **Corollary 4.8 (c.exit)**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.YFlow.Stmt N ε K) → (_root_.YMFlow.M2.Energy.Stmt N ε K) →
    (_root_.YMFlow.M2.Coefficients1.Stmt N ε K) → (_root_.YMFlow.M2.Perturbative.Stmt N ε K) →
    (_root_.YMFlow.Side.Stmt N ε K) → _root_.YMFlow.M2.Exit.Stmt N ε K := by
  intro N ε K hY _ hC1 hP _ θ hθ
  obtain ⟨Fd⟩ := hP.1 2 (by norm_num)
  obtain ⟨CY, hCY, hYF⟩ := hY θ hθ 2 Fd le_rfl
  have hκ : 0 < kappa N := by
    unfold kappa
    have : (2 : ℝ) ≤ N := by exact_mod_cast K.two_le_N
    positivity
  have hℓ : 0 < Real.log K.b :=
    Real.log_pos (by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega))
  have hK : 0 < kappa N * Real.log K.b := mul_pos hκ hℓ
  obtain ⟨Y0, A, hY0, hA, hstep⟩ := step_core (kappa N * Real.log K.b) (θ * kappa N) CY hK hCY
  obtain ⟨c, hc0, hc⟩ := log_le_lin |θ * kappa N| (1 / 16) (abs_nonneg _) (by norm_num)
  obtain ⟨B, hB0, hB⟩ := y_sub_bound K θ hθ hC1 Fd
  have hst := K.three_le_βstar
  have hind := induct K θ Fd.a CY B A Y0 c
    (2 * CY + 4 * Y0 + 4 * (kappa N * Real.log K.b) + 2 + K.βstar +
      6 * (B + A + kappa N * Real.log K.b + c)) hK hYF hB hstep hY0 hA hc
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨4 * (kappa N * Real.log K.b) + A, by positivity,
    fun βss => exit_data K θ hP Fd A c _ hκ hK hA hc0 hc (by linarith) hind βss⟩

end YMFlow.M2.Proofs.Exit
