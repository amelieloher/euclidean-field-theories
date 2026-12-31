module

public import YMFlow.M3.Proofs.Reproduction.Expand
public import YMFlow.Lib.Torus.Torus14
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.M2.Statements.Flow

/-!
# The coefficients for the actions `W_0, W_1, W_2` and for `W_0, …, W_q`

The actions `W_h`, `h ≥ 3`, change `-log laplaceIntV` by at most `Mβ^{-2}` (they are bounded on the region of
integration), so the coefficients `F_0, F_1, F_2` of the two expansions differ by constants near the flat field
(`F_sub_const`; uniqueness of expansions in `β`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace YMFlow.M3.Proofs.Reproduction

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- Two positive integrals of functions comparable up to the factor `e^a` have logarithms at distance `≤ a`. -/
theorem abs_log_integral_sub_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {a : ℝ}
    (hf : 0 < ∫ x, f x ∂μ) (hg : 0 < ∫ x, g x ∂μ)
    (hgf : ∀ x, g x ≤ Real.exp a * f x) (hfg : ∀ x, f x ≤ Real.exp a * g x) :
    |Real.log (∫ x, g x ∂μ) - Real.log (∫ x, f x ∂μ)| ≤ a := by
  have hfi : Integrable f μ := by
    by_contra h; rw [integral_undef h] at hf; exact lt_irrefl _ hf
  have hgi : Integrable g μ := by
    by_contra h; rw [integral_undef h] at hg; exact lt_irrefl _ hg
  have h1 : ∫ x, g x ∂μ ≤ Real.exp a * ∫ x, f x ∂μ := by
    rw [← integral_const_mul]; exact integral_mono hgi (hfi.const_mul _) hgf
  have h2 : ∫ x, f x ∂μ ≤ Real.exp a * ∫ x, g x ∂μ := by
    rw [← integral_const_mul]; exact integral_mono hfi (hgi.const_mul _) hfg
  have l1 := Real.log_le_log hg h1
  have l2 := Real.log_le_log hf h2
  rw [Real.log_mul (Real.exp_pos a).ne' hf.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos a).ne' hg.ne', Real.log_exp] at l2
  rw [abs_le]; constructor <;> linarith

/-- The sum over `Fin (q+1)` as the sum over the first three indices and the rest. -/
theorem sum_fin_split {q : ℕ} (hq : 2 ≤ q) (t : Fin (q + 1) → ℝ) :
    ∑ h : Fin (q + 1), t h = ∑ h : Fin 3, t ⟨h, by omega⟩ +
      ∑ k ∈ Ico 3 (q + 1), (if hk : k < q + 1 then t ⟨k, hk⟩ else 0) := by
  set t' : ℕ → ℝ := fun k => if hk : k < q + 1 then t ⟨k, hk⟩ else 0 with ht'
  have e1 : ∑ h : Fin (q + 1), t h = ∑ k ∈ range (q + 1), t' k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun h _ => by rw [ht']; dsimp only; rw [dif_pos h.isLt]
  have e2 : ∑ h : Fin 3, t ⟨h, by omega⟩ = ∑ k ∈ range 3, t' k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun h _ => by rw [ht']; dsimp only; rw [dif_pos (by omega)]
  rw [e1, e2, sum_range_add_sum_Ico _ (by omega : 3 ≤ q + 1)]

/-- On the region of integration, the field `treeOne U` is `exp A` with `|A_e| ≤ 2c'`. -/
theorem exists_log_treeOne (K : Construction N ε) {Lf : ℕ+} {c' : ℝ} (hc' : 0 ≤ c')
    (hlog : ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V)
    (U : Field (Torus Lf) (SU N)) (hR : ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c') :
    ∃ A : Field (Torus Lf) (Lie N), ‖A‖ ≤ 2 * c' ∧ treeOne K.b U = expField A := by
  choose lg hlg using hlog
  refine ⟨fun e => if he : inTreeT K.b e then 0 else lg (U e) (hR e he), ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => ?_
    by_cases he : inTreeT K.b e
    · simp only [he, dite_true, norm_zero]; positivity
    · simp only [he, dite_false]; exact (hlg _ _).1
  · funext e
    by_cases he : inTreeT K.b e
    · simp [treeOne, expField, he, YMFlow.Lib.SUChart.expSU_zero']
    · simp only [treeOne, expField, he, if_false, dite_false]; exact (hlg _ _).2.symm

/-- **The actions `W_h`, `h ≥ 3`, change `log laplaceIntV` by `O(β^{-2})`.** -/
theorem abs_log_laplaceIntV_sub_le (K : Construction N ε) {q : ℕ} (hq : 2 ≤ q)
    (W' : Fin (q + 1) → LocalAction N c Cj) (L : ℕ+) {c' M : ℝ} (hc' : 0 ≤ c')
    (hlog : ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V)
    (hM : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide L)) (Lie N)), ‖A‖ ≤ 2 * c' →
      |(W' h).onTorus (expField A)| ≤ M)
    {β : ℝ} (hβ : 1 ≤ β) (V : Field (Torus L) (SU N))
    (h2 : 0 < laplaceIntV K (fun h : Fin 3 => W' ⟨h, by omega⟩) L c' β V)
    (hq' : 0 < laplaceIntV K W' L c' β V) :
    |Real.log (laplaceIntV K W' L c' β V) -
        Real.log (laplaceIntV K (fun h : Fin 3 => W' ⟨h, by omega⟩) L c' β V)| ≤
      (q + 1) * M * β ^ (-2 : ℝ) := by
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by rw [norm_zero]; positivity))
  -- the bound of the rest of the sum
  have hrest : ∀ T : Field (Torus (K.fineSide L)) (SU N), (∃ A, ‖A‖ ≤ 2 * c' ∧ T = expField A) →
      |∑ k ∈ Ico 3 (q + 1), (if hk : k < q + 1 then
        β ^ ((1 : ℝ) - ((⟨k, hk⟩ : Fin (q + 1)) : ℕ)) * (W' ⟨k, hk⟩).onTorus T else 0)| ≤
        (q + 1) * M * β ^ (-2 : ℝ) := by
    rintro T ⟨A, hA, rfl⟩
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Ico 3 (q + 1), |if hk : k < q + 1 then
        β ^ ((1 : ℝ) - ((⟨k, hk⟩ : Fin (q + 1)) : ℕ)) * (W' ⟨k, hk⟩).onTorus (expField A) else 0| ≤
        M * β ^ (-2 : ℝ) := by
      intro k hk
      have hk3 := (mem_Ico.1 hk).1
      rw [dif_pos (mem_Ico.1 hk).2, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hβ0 _), mul_comm]
      gcongr
      · exact hM _ A hA
      · show (1 : ℝ) - ((k : ℕ) : ℝ) ≤ -2
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        linarith
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : ((q + 1 - 3 : ℕ) : ℝ) ≤ q + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have : 0 ≤ M * β ^ (-2 : ℝ) := by positivity
    nlinarith
  unfold laplaceIntV at h2 hq' ⊢
  refine abs_log_integral_sub_le h2 hq' (fun U => ?_) (fun U => ?_)
  all_goals
    by_cases hR : ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c'
    · rw [if_pos hR, if_pos hR, sum_fin_split hq, ← Real.exp_add, Real.exp_le_exp]
      have := abs_le.1 (hrest (treeOne K.b U) (by
        obtain ⟨A, hA, hTA⟩ := exists_log_treeOne K hc' hlog U hR
        exact ⟨A, hA, hTA⟩))
      linarith [this.1, this.2]
    · rw [if_neg hR, if_neg hR, mul_zero]

/-- **The coefficients `F_0, F_1, F_2` for the actions `W_0, W_1, W_2` and `γ_0, γ_1, γ_2` for `W_0, …, W_q`
differ by constants near the flat field.** -/
theorem F_sub_const (K : Construction N ε) (hLR : _root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) {q : ℕ}
    (hq : 2 ≤ q) (W' : Fin (q + 1) → LocalAction N c Cj) (L : ℕ+) {F : Fin 4 → Field (Torus L) (SU N) → ℝ}
    (hF : IsLaplaceCoeffs K (fun h : Fin 3 => W' ⟨h, by omega⟩) L F)
    {γ : Fin 4 → Field (Torus L) (Lie N) → ℝ} (hγ : YMFlow.Lib.Laplace.NiceExp K W' L γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : Fin 4, (h : ℕ) ≤ 2 → ∀ B : Field (Torus L) (Lie N), ‖B‖ ≤ r →
      F h (expField B) - γ h B = F h (expField 0) - γ h 0 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨ε₀, hε₀, -, -, ⟨-, hchart⟩, -⟩ := hLR c Cj 0
  obtain ⟨rF, hrF, hcont, -⟩ := YMFlow.Lib.Torus.exists_rF K
  obtain ⟨-, c₀F, hc₀F, -, hFe⟩ := hF
  obtain ⟨-, c₀γ, hc₀γ, -, hγe⟩ := hγ
  set c' := min (min c₀F c₀γ) (min ε₀ (rF / 4)) with hc'
  have hc'p : 0 < c' := lt_min (lt_min hc₀F hc₀γ) (lt_min hε₀ (by positivity))
  have hc'ε : c' ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hc'r : 2 * c' < rF := by
    have : c' ≤ rF / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hlog : ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V :=
    fun V hV => (hchart c' hc'p hc'ε V hV).exists
  have hMh : ∀ h : Fin (q + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ A : Field (Torus (K.fineSide L)) (Lie N),
      ‖A‖ ≤ 2 * c' → |(W' h).onTorus (expField A)| ≤ M := fun h =>
    YMFlow.Lib.Torus.bound_onTorus (W' h).toLocalTerms (K.fineSide L) (hcont (W' h).toLocalTerms _) hc'r
  choose Mh hMh0 hMh using hMh
  set M := ∑ h, Mh h with hM
  have hMb : ∀ h A, ‖A‖ ≤ 2 * c' → |(W' h).onTorus (expField A)| ≤ M := fun h A hA =>
    (hMh h A hA).trans (single_le_sum (fun i _ => hMh0 i) (mem_univ h))
  obtain ⟨c'', CF, βF, κF, hc'', hβF, hFexp⟩ :=
    hFe c' hc'p ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨r, Cγ, βγ, κγ, hr, hβγ, hγexp⟩ :=
    hγe c' hc'p ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨min r c'', lt_min hr hc'', fun h hh B hB => ?_⟩
  -- the bound at one coarse field
  set S : (Fin 4 → ℝ) → ℝ → ℝ := fun g β => ∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * g i with hS
  set D := |CF| + |Cγ| + (q + 1) * M with hD
  have one : ∀ B' : Field (Torus L) (Lie N), ‖B'‖ ≤ min r c'' → ∀ β, max (max βF βγ) 1 ≤ β →
      |S (fun i => γ i B') β - S (fun i => F i (expField B')) β + κγ β - κF β| ≤ D * β ^ (-2 : ℝ) := by
    intro B' hB' β hβ
    have hβ1 : 1 ≤ β := (le_max_right _ _).trans hβ
    have hβF : βF ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
    have hβγ : βγ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
    have hV : ∀ f, absSU (expField B' f) ≤ c'' := fun f =>
      (YMFlow.Lib.SUChart.absSU_expSU_le hN (B' f)).trans
        ((norm_le_pi_norm B' f).trans (hB'.trans (min_le_right _ _)))
    obtain ⟨hI2, hF2⟩ := hFexp β hβF (expField B') hV
    obtain ⟨hIq, hγ2⟩ := hγexp β hβγ B' (hB'.trans (min_le_left _ _))
    have hcmp := abs_log_laplaceIntV_sub_le K hq W' L hc'p.le hlog hMb hβ1 (expField B') hI2 hIq
    have h32 : β ^ (-3 : ℝ) ≤ β ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    have hp : 0 ≤ β ^ (-2 : ℝ) := by positivity
    have hF2' := abs_le.1 hF2
    have hγ2' := abs_le.1 hγ2
    have hcmp' := abs_le.1 hcmp
    have b1 : CF * β ^ (-3 : ℝ) ≤ |CF| * β ^ (-2 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self CF) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h32 (abs_nonneg _))
    have b2 : Cγ * β ^ (-3 : ℝ) ≤ |Cγ| * β ^ (-2 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cγ) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h32 (abs_nonneg _))
    rw [abs_le, hD]
    simp only [hS] at *
    constructor <;> nlinarith
  have hβ₀ := le_refl (max (max βF βγ) (1 : ℝ))
  have hdiff := YMFlow.Lib.Misc.beta_coeffs_zero3
    (fun i => (γ i B - F i (expField B)) - (γ i 0 - F i (expField 0))) (2 * D) (max (max βF βγ) 1)
    (fun β hβ => by
      have h1 := one B hB β hβ
      have h0 := one 0 (by rw [norm_zero]; exact (lt_min hr hc'').le) β hβ
      have e : ∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) *
          ((γ i B - F i (expField B)) - (γ i 0 - F i (expField 0))) =
          (S (fun i => γ i B) β - S (fun i => F i (expField B)) β + κγ β - κF β) -
          (S (fun i => γ i 0) β - S (fun i => F i (expField 0)) β + κγ β - κF β) := by
        simp only [hS, mul_sub, sum_sub_distrib]; ring
      rw [e]
      calc _ ≤ _ := abs_sub _ _
        _ ≤ D * β ^ (-2 : ℝ) + D * β ^ (-2 : ℝ) := add_le_add h1 h0
        _ = 2 * D * β ^ (-2 : ℝ) := by ring) h hh
  linarith

end YMFlow.M3.Proofs.Reproduction
