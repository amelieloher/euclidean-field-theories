module

public import YMFlow.M2.Proofs.BlockSymbols.WTr

/-!
# x.blocksymbols: the trace estimate for a family with a low mode (11:379-407)

`trace_bound`: a family `𝒯 = 𝒮 + η²𝒩` with inverse `𝒢`, uniformly bounded symbols, `𝒮̂_0(k) ≥ a|k|²`, `𝒮̂_0(0) ≥ c(1-P)`,
`𝒮̂_0(0)P = 0`, `𝒩̂_0 ≥ n₀`, and a family `ℳ` with `Pℳ̂_0(0)P = 0` satisfy `|[t²]Tr(𝒢ℳ)| ≤ C/η`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 YMFlow.Lib.Torus MeasureTheory Matrix
open scoped ContDiff Matrix

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι] {e : Λ → ℝ} {P : Matrix ι ι ℂ}

theorem e_sq_le (e' : ℝ) (k : Dir → ℝ) : e' ^ 2 ≤ jw e' k ^ 2 := by
  rw [jw_sq]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
/-- The factor `η²` has order two. -/
theorem os_esq (he : EOk e) {n : ℕ} {p q : ℤ} (hp : p ≤ 2) {F : Λ → MF ι ι} (h : OS (one1 Λ) n q F) :
    OS e n p fun l k => ((e l ^ 2 : ℝ) : ℂ) • F l k := by
  have h0 : ∀ {p q : ℤ} {n : ℕ} {F : Λ → MF ι ι}, p ≤ 2 → OS (one1 Λ) n q F →
      OS e 0 p fun l k => ((e l ^ 2 : ℝ) : ℂ) • F l k := fun {p q n F} hp h => by
    obtain ⟨C, hC0, hC⟩ := os_one_bound h
    have : OS e 0 2 fun l k => ((e l ^ 2 : ℝ) : ℂ) • F l k := by
      refine ⟨fun l => (h.1 l).smul _, C, fun l k hk => ?_⟩
      beta_reduce
      rw [mN_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul (hC l k hk) (by exact_mod_cast e_sq_le (e l) k) (sq_nonneg _) hC0
    exact this.mono he hp
  induction n generalizing p q F with
  | zero => exact h0 hp h
  | succ n ih =>
    refine OS.mk' (h0 hp h) fun j => ?_
    exact (ih (by omega) (h.deriv j)).congr fun l k => by rw [momDeriv_smul]; exact h.1 l

theorem os_one_pj {n : ℕ} {F : Λ → MF ι ι} (h : OS (one1 Λ) n 0 F) (s t : Bool) :
    OS (one1 Λ) n 0 fun l k => pj P s * F l k * pj P t := by
  have := ((OS.const (e := one1 Λ) (fun _ => pj P s) (fun _ => le_rfl) n).mul eok_one h).mul eok_one
    (OS.const (e := one1 Λ) (fun _ => pj P t) (fun _ => le_rfl) n)
  simpa using this

/-- `𝒮̂_0 ∈ W 1 1`, from `𝒮̂_0 ≥ 0` and `𝒮̂_0(0)P = 0`. -/
theorem W.of_nonneg (he : EOk e) (hPh : Pᴴ = P) {F : Λ → MF ι ι} (h : ∀ r, OS (one1 Λ) r 0 F)
    (hh : ∀ l k, (F l k).IsHermitian) (h0 : ∀ l k v, 0 ≤ qf (F l k) v) (hz : ∀ l, F l 0 * P = 0) (n : ℕ) :
    W e P 1 1 n 0 F := by
  have hz' : ∀ l, P * F l 0 = 0 := fun l => by
    have := congrArg conjTranspose (hz l)
    rwa [conjTranspose_mul, hPh, (hh l 0).eq, conjTranspose_zero] at this
  refine ⟨fun l => (h 0).1 l, fun s t => ?_⟩
  cases s <;> cases t
  · exact os_lift he le_rfl (os_one_pj (h n) _ _)
  · exact os_van1 he (os_one_pj (h (n + 1)) _ _) fun l => by simp [pj, Matrix.mul_assoc, hz]
  · exact os_van1 he (os_one_pj (h (n + 1)) _ _) fun l => by simp [pj, hz']
  · refine os_van2 he (os_one_pj (h (n + 2)) _ _) (fun l => by simp [pj, hz']) fun l j => ?_
    rw [momDeriv_sand ((h 0).1 l)]
    exact deriv_zero_of_nonneg ((h 0).1 l) (hh l) (h0 l) hPh (hz l) j

theorem W.esq (he : EOk e) {F : Λ → MF ι ι} {n : ℕ} (h : OS (one1 Λ) n 0 F) :
    W e P 1 1 n 0 fun l k => ((e l ^ 2 : ℝ) : ℂ) • F l k := by
  refine ⟨fun l => (h.1 l).smul _, fun s t => ?_⟩
  refine (os_esq he ?_ (os_one_pj (P := P) h s t)).congr fun l k => by rw [Matrix.mul_smul, Matrix.smul_mul]
  have := wz_le s; have := wz_le t; omega

/-- `ℳ̂_0 ∈ W 1 1 0 (-1)` from `Pℳ̂_0(0)P = 0`. -/
theorem W.of_van (he : EOk e) {F : Λ → MF ι ι} (h : ∀ r, OS (one1 Λ) r 0 F) (hz : ∀ l, P * F l 0 * P = 0) :
    W e P 1 1 0 (-1) F := by
  refine ⟨fun l => (h 0).1 l, fun s t => ?_⟩
  cases s <;> cases t
  · exact os_lift he (by decide) (os_one_pj (h 0) _ _)
  · exact os_lift he (by decide) (os_one_pj (h 0) _ _)
  · exact os_lift he (by decide) (os_one_pj (h 0) _ _)
  · exact os_van1 he (os_one_pj (h 1) _ _) fun l => hz l

omit [DecidableEq ι] in
/-- On the range of `P` only the block `PTP` is seen. -/
theorem qf_sand (hP : P * P = P) (hPh : Pᴴ = P) (T : Matrix ι ι ℂ) (v : ι → ℂ) :
    qf T (P *ᵥ v) = qf (P * T * P) (P *ᵥ v) := by
  have h : (P * T * P) *ᵥ (P *ᵥ v) = P *ᵥ (T *ᵥ (P *ᵥ v)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc, hP]
  have e : star (P *ᵥ v) = star (P *ᵥ v) ᵥ* P := by rw [star_mulVec, hPh, vecMul_vecMul, hP]
  rw [qf, qf, h, dotProduct_mulVec _ P, ← e]

/-- (e.weighted): the lower bound of `𝒯̂_0` on the box, uniform in the parameters. -/
theorem weighted_box (he : EOk e) (hP : P * P = P) (hPh : Pᴴ = P) {S N : Λ → MF ι ι}
    (hS : ∀ r, OS (one1 Λ) r 0 S) (hN : ∀ r, OS (one1 Λ) r 0 N) {a c n₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hn : 0 < n₀)
    (Sh : ∀ l k, (S l k).IsHermitian) (S0 : ∀ l k v, 0 ≤ qf (S l k) v)
    (Sl : ∀ l, ∀ k ∈ kbox, ∀ v, a * (∑ i, k i ^ 2) * nsq v ≤ qf (S l k) v)
    (Sc : ∀ l v, c * nsq ((1 - P) *ᵥ v) ≤ qf (S l 0) v) (Sz : ∀ l, S l 0 * P = 0)
    (Nh : ∀ l k, (N l k).IsHermitian) (Nl : ∀ l, ∀ k ∈ kbox, ∀ v, n₀ * nsq v ≤ qf (N l k) v) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ l, ∀ k ∈ kbox, ∀ v, c' * (jw (e l) k ^ 2 * nsq (P *ᵥ v) + nsq ((1 - P) *ᵥ v)) ≤
      qf (S l k + ((e l ^ 2 : ℝ) : ℂ) • N l k) v := by
  have hT : W e P 1 1 0 0 fun l k => S l k + ((e l ^ 2 : ℝ) : ℂ) • N l k :=
    (W.of_nonneg he hPh hS Sh S0 Sz 0).add (W.esq he (hN 0))
  obtain ⟨M, hM0, hM⟩ := (hT.2 true true).zero.nonneg he
  have hd : OS e 0 1 fun l k => S l k - S l 0 := by
    obtain ⟨B, -, hB⟩ := os_one_bound (hS 0)
    refine os_van1 (p := 0) he ((hS 1).sub (OS.const (e := one1 Λ) (fun l => S l 0) (fun l => hB l 0 zero_mem_kbox) 1))
      fun l => sub_self _
  obtain ⟨L, hL0, hL⟩ := hd.zero.nonneg he
  obtain ⟨c', hc', H⟩ := weighted_low_all (ι := ι) (lt_min ha hn) hc hL0 hM0
  refine ⟨c', hc', fun l k hk v => ?_⟩
  have hj := (jw_pos (he l).1 k).le
  have hes : 0 ≤ e l ^ 2 := sq_nonneg _
  have ev : P *ᵥ v + (1 - P) *ᵥ v = v := by
    have := add_mulVec P (1 - P) v
    rwa [add_sub_cancel, one_mulVec, eq_comm] at this
  have hq : ∀ w, qf (S l k + ((e l ^ 2 : ℝ) : ℂ) • N l k) w = qf (S l k) w + e l ^ 2 * qf (N l k) w := fun w => by
    rw [qf_add_mat, qf_smul_mat]
  have hN0 : ∀ w : ι → ℂ, e l ^ 2 * (n₀ * nsq w) ≤ e l ^ 2 * qf (N l k) w := fun w => mul_le_mul_of_nonneg_left (Nl l k hk w) hes
  have hN1 : ∀ w : ι → ℂ, 0 ≤ e l ^ 2 * (n₀ * nsq w) := fun w => mul_nonneg hes (mul_nonneg hn.le (nsq_nonneg w))
  have h := H (S l k + ((e l ^ 2 : ℝ) : ℂ) • N l k) (P *ᵥ v) ((1 - P) *ᵥ v) (jw (e l) k) hj
    ((Sh l k).add (by
      show (((e l ^ 2 : ℝ) : ℂ) • N l k)ᴴ = _
      rw [conjTranspose_smul, (Nh l k).eq, Complex.star_def, Complex.conj_ofReal]))
    (fun w => by rw [hq]; linarith [S0 l k w, hN0 w, hN1 w]) ?_ ?_ ?_
  · rwa [ev] at h
  · rw [ev, ← nsq_split hP hPh v, hq, jw_sq]
    have h1 := Sl l k hk v
    have h2 := hN0 v
    have hs : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : min a n₀ * (∑ i, k i ^ 2) * nsq v ≤ a * (∑ i, k i ^ 2) * nsq v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hs) (nsq_nonneg v)
    have h4 : min a n₀ * (e l ^ 2 * nsq v) ≤ n₀ * (e l ^ 2 * nsq v) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hes (nsq_nonneg v))
    nlinarith
  · set w := (1 - P) *ᵥ v
    have h1 := Sc l w
    have ew : (1 - P) *ᵥ w = w := by
      rw [mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hP]; simp [w]
    rw [ew] at h1
    have h2 := (abs_le.1 (abs_qf_le (S l k - S l 0) w)).1
    have h3 : qf (S l k) w = qf (S l 0) w + qf (S l k - S l 0) w := by rw [← qf_add_mat]; simp
    have h4 := mul_le_mul_of_nonneg_right (hL l k hk) (nsq_nonneg w)
    rw [zpow_one] at h4
    rw [hq]
    linarith [hN0 w, hN1 w, sub_mul c (L * jw (e l) k) (nsq w)]
  · set T := S l k + ((e l ^ 2 : ℝ) : ℂ) • N l k
    rw [qf_sand hP hPh T v]
    refine (le_abs_self _).trans ((abs_qf_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _)))
    exact_mod_cast hM l k hk

/-- 11:404-407: `∫(|k|²+η²)^{-5/2} = O(η⁻¹)`. -/
theorem box_integral_le {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) {f : (Dir → ℝ) → ℂ}
    (hf : ∀ k ∈ kbox, ‖f k‖ ≤ C * jw η k ^ (-5 : ℤ)) : ‖∫ k in kbox, f k‖ ≤ C * (4 * Real.pi ^ 2 / 3) / η := by
  have hi := (int5 hη).1.const_mul C
  have e1 : ∀ k, C * jw η k ^ (-5 : ℤ) = C * jq η k ^ 5 := fun k => by
    rw [jq, inv_pow, _root_.zpow_neg]; rfl
  calc ‖∫ k in kbox, f k‖ ≤ ∫ k in kbox, C * jq η k ^ 5 :=
        norm_integral_le_of_norm_le hi.restrict
          ((ae_restrict_mem measurableSet_Icc).mono fun k hk => by rw [← e1]; exact hf k hk)
    _ ≤ ∫ k, C * jq η k ^ 5 := setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun k => mul_nonneg hC (pow_nonneg (jq_pos hη k).le _))
    _ = _ := by rw [integral_const_mul, (int5 hη).2]; field_simp

/-- The estimate of the trace. -/
theorem trace_bound (hCV : Covariant.Stmt) (he : EOk e) {A : Λ → Matrix ι ι ℝ} (hA : AdOk A) (hP : P * P = P) (hPh : Pᴴ = P)
    (hAc : ∀ l, (A l).map ((↑) : ℝ → ℂ) * P = P * (A l).map ((↑) : ℝ → ℂ)) {S N M Gk : Λ → TKernel ι ι}
    (hS : BC A A S) (hN : BC A A N) (hM : BC A A M) (hG : ∀ l, IsCov (A l) (A l) (Gk l))
    (hTG : ∀ l, (S l + (e l ^ 2) • N l).mul (Gk l) = TKernel.one)
    {a c n₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hn : 0 < n₀)
    (Sh : ∀ l k, (rs (S l) k).IsHermitian) (S0 : ∀ l k v, 0 ≤ qf (rs (S l) k) v)
    (Sl : ∀ l, ∀ k ∈ kbox, ∀ v, a * (∑ i, k i ^ 2) * nsq v ≤ qf (rs (S l) k) v)
    (Sc : ∀ l v, c * nsq ((1 - P) *ᵥ v) ≤ qf (rs (S l) 0) v) (Sz : ∀ l, rs (S l) 0 * P = 0)
    (Nh : ∀ l k, (rs (N l) k).IsHermitian) (Nl : ∀ l, ∀ k ∈ kbox, ∀ v, n₀ * nsq v ≤ qf (rs (N l) k) v)
    (Mz : ∀ l, P * rs (M l) 0 * P = 0) : ∃ C : ℝ, ∀ l, |((Gk l).mul (M l)).Tr 2| ≤ C / e l := by
  obtain ⟨B, hB⟩ := hA.bdd
  have hT : BC A A fun l => S l + (e l ^ 2) • N l := hS.add (hN.smul (B := 1) fun l => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (he l).1.le (he l).2)
  choose Gz hGz using hG
  obtain ⟨Tz, hTz, hTb⟩ := hT
  obtain ⟨Mz', hMz, hMb⟩ := id hM
  have eT : ∀ l k, tSymbol (Tz l) 0 k = rs (S l) k + ((e l ^ 2 : ℝ) : ℂ) • rs (N l) k := fun l k => by
    obtain ⟨Sz', hSz⟩ := hS.cov l
    obtain ⟨Nz', hNz⟩ := YMFlow.Lib.Misc.isCov_smul (e l ^ 2) (hN.cov l)
    rw [sym0_eq (hTz l)]
    exact (rs_add hCV hSz hNz k).trans (by rw [rs_smul])
  have h0 : W e P 1 1 2 0 fun l => tSymbol (Tz l) 0 :=
    ((W.of_nonneg he hPh hS.os0 Sh S0 Sz 2).add (W.esq he (hN.os0 2))).congr eT
  obtain ⟨c', hc', hw⟩ := weighted_box he hP hPh hS.os0 hN.os0 ha hc hn Sh S0 Sl Sc Sz Nh Nl
  have hG0 : W e P (-1) (-1) 0 0 fun l => tSymbol (Gz l) 0 := by
    refine ⟨fun l => sm_cov (hGz l) 0, fun s t => ⟨fun l => ((sm_const _).mul (sm_cov (hGz l) 0)).mul (sm_const _),
      YMFlow.Lib.Misc.mb (pj P s) * (Fintype.card ι * (Fintype.card ι * c'⁻¹)) * YMFlow.Lib.Misc.mb (pj P t),
      fun l k hk => ?_⟩⟩
    have := block_inv_le hP hPh hc' (jw_pos (he l).1 k) (hw l k hk)
      (by rw [← eT]; exact (inv_rec (hTz l) (hGz l) (hTG l) k).1) s t
    rwa [show -(wz s) - wz t = 0 + -1 * wz s + -1 * wz t by ring] at this
  obtain ⟨g0, g1, g2⟩ := G_orders he hP hB hAc hTz hGz hTG h0 (hTb 1 1) (hTb 2 0) hG0
  have m0 : W e P 1 1 0 (-1) fun l => tSymbol (Mz' l) 0 := W.of_van he (hMb 0) fun l => by rw [sym0_eq (hMz l)]; exact Mz l
  have m1 : W e P 1 1 0 (-3) fun l => tSymbol (Mz' l) 1 := W.of_bdd he (hMb 1 0) (by norm_num)
  have m2 : W e P 1 1 0 (-5) fun l => tSymbol (Mz' l) 2 := W.of_bdd he (hMb 2 0) (by norm_num)
  have z' : (-1 : ℤ) + 1 = 0 := by norm_num
  have p0 := (g0.pred.pred.mul he hP z' m2).mono he (q := -5) (by norm_num)
  have p1 := (g1.pred.mul he hP z' m1).mono he (q := -5) (by norm_num)
  have p2 := (g2.mul he hP z' m0).mono he (q := -5) (by norm_num)
  obtain ⟨C, hC0, hC⟩ := ((p0.add p1).add p2).trace he hP
  refine ⟨((2 * Real.pi) ^ 4)⁻¹ * (C * (4 * Real.pi ^ 2 / 3)), fun l => ?_⟩
  have hi := YMFlow.Lib.Misc.trace_mul_integral (hGz l) (hMz l) 2
  have hn1 := box_integral_le hC0 (he l).1 (hC l)
  have e1 : (∫ k in kbox, ∑ a : Fin 3, ∑ b : Fin 3,
      if (a : ℕ) + b = ((2 : Fin 3) : ℕ) then (tSymbol (Gz l) a k * tSymbol (Mz' l) b k).trace else 0) =
      ∫ k in kbox, (tSymbol (Gz l) 0 k * tSymbol (Mz' l) 2 k + tSymbol (Gz l) 1 k * tSymbol (Mz' l) 1 k +
        tSymbol (Gz l) 2 k * tSymbol (Mz' l) 0 k).trace := by
    congr 1; funext k
    simp [Fin.sum_univ_three, Matrix.trace_add]
  rw [e1] at hi
  have h2 := congrArg norm hi
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h2
  rw [h2, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hn1 (by positivity)

end YMFlow.M2.Proofs.BlockSymbols
