module

public import YMFlow.M2.Statements.Main

/-!
# p.local: the coefficients are determined by the expansion (12:379)

For fixed `m`, the exit data of c.exit give flows with `m < M` and `β_m` as large as we like
(`exists_flow_large`). Two expansions of orders `q`, `q'` then give a polynomial in `x = β_m⁻¹` which is
`O(x^{min q q' + 1})` along a sequence `x → 0`, so its coefficients up to `min q q'` vanish
(`coeff_eq_zero_of_small`).
-/

public section

open Filter

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ} {ε : ℝ}

/-- If `|Σ_{i≤D} d_i x^i| ≤ A x^{p+1}` for arbitrarily small `x > 0`, then `d_k = 0` for `k ≤ p`. -/
theorem coeff_eq_zero_of_small (d : ℕ → ℝ) (D p : ℕ) (A : ℝ) (hpD : p ≤ D)
    (h : ∀ η : ℝ, 0 < η → ∃ x : ℝ, 0 < x ∧ x < η ∧
      |∑ i ∈ Finset.range (D + 1), d i * x ^ i| ≤ A * x ^ (p + 1)) :
    ∀ k, k ≤ p → d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  set S := ∑ i ∈ Finset.range (D + 1), |d i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  have key : ∀ x : ℝ, 0 < x → x ≤ 1 →
      |∑ i ∈ Finset.range (D + 1), d i * x ^ i| ≤ A * x ^ (p + 1) → |d k| ≤ (|A| + S) * x := by
    intro x hx0 hx1 hb
    have hterm : ∀ i ∈ Finset.range (D + 1),
        |d i * x ^ i - (if i = k then d k * x ^ k else 0)| ≤ |d i| * x ^ (k + 1) := by
      intro i _
      rcases lt_trichotomy i k with hik | hik | hik
      · rw [ih i hik (by omega), if_neg hik.ne]
        simp only [zero_mul, sub_zero, abs_zero]
        positivity
      · subst hik
        simp only [if_true, sub_self, abs_zero]
        positivity
      · rw [if_neg hik.ne', sub_zero, abs_mul, abs_of_pos (pow_pos hx0 i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 hik) (abs_nonneg _)
    have hsum : |∑ i ∈ Finset.range (D + 1), d i * x ^ i - d k * x ^ k| ≤ S * x ^ (k + 1) := by
      have hk' : k ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
      have hsplit : d k * x ^ k =
          ∑ i ∈ Finset.range (D + 1), (if i = k then d k * x ^ k else 0) := by
        rw [Finset.sum_ite_eq' _ k]
        simp [hk']
      rw [hsplit, ← Finset.sum_sub_distrib, hSdef, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    have hpk : x ^ (p + 1) ≤ x ^ (k + 1) := pow_le_pow_of_le_one hx0.le hx1 (by omega)
    have hA : A * x ^ (p + 1) ≤ |A| * x ^ (k + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpk (abs_nonneg A))
    have htri := abs_sub_abs_le_abs_sub (d k * x ^ k) (∑ i ∈ Finset.range (D + 1), d i * x ^ i)
    rw [abs_sub_comm] at htri
    have h1 : |d k| * x ^ k ≤ ((|A| + S) * x) * x ^ k := by
      rw [abs_mul, abs_of_pos (pow_pos hx0 k)] at htri
      have : ((|A| + S) * x) * x ^ k = (|A| + S) * x ^ (k + 1) := by ring
      rw [this]
      nlinarith
    exact le_of_mul_le_mul_right h1 (pow_pos hx0 k)
  by_contra hne
  have hdk : 0 < |d k| := abs_pos.2 hne
  set η := min 1 (|d k| / (|A| + S + 1)) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hdk (by positivity))
  obtain ⟨x, hx0, hxη, hb⟩ := h η hη0
  have hx1 : x ≤ 1 := (hxη.trans_le (min_le_left _ _)).le
  have h2 := key x hx0 hx1 hb
  have h3 : x < |d k| / (|A| + S + 1) := hxη.trans_le (min_le_right _ _)
  have h4 : (|A| + S + 1) * x < |d k| := by
    rw [lt_div_iff₀ (by positivity)] at h3
    linarith
  nlinarith [abs_nonneg A]

/-- `log β ≤ 2 √β`. -/
private theorem log_le_two_sqrt {β : ℝ} (hβ : 0 ≤ β) : Real.log β ≤ 2 * Real.sqrt β := by
  have h := Real.log_le_rpow_div hβ (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

/-- `Φ(β) = β - θκ log β` tends to infinity. -/
private theorem exitPhiTh_large (N : ℕ) (θ T : ℝ) :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β : ℝ, β₁ ≤ β → T ≤ exitPhiTh N θ β := by
  set A := |θ| * kappa N with hA
  have hκ : 0 ≤ kappa N := by unfold kappa; positivity
  have hA0 : 0 ≤ A := mul_nonneg (abs_nonneg θ) hκ
  refine ⟨(2 * A + |T| + 1) ^ 2, by nlinarith [abs_nonneg T], fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  set y := Real.sqrt β with hy
  have hyy : y * y = β := Real.mul_self_sqrt hβ0
  have hy0 : 0 ≤ y := Real.sqrt_nonneg β
  have hyb : 2 * A + |T| + 1 ≤ y := by
    rw [hy, show 2 * A + |T| + 1 = Real.sqrt ((2 * A + |T| + 1) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hβ
  have hβ1 : 1 ≤ β := le_trans (by nlinarith [abs_nonneg T]) hβ
  have hlog0 : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlog : Real.log β ≤ 2 * y := log_le_two_sqrt hβ0
  have h1 : θ * kappa N * Real.log β ≤ A * Real.log β := by
    rw [hA]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self θ) hκ) hlog0
  have h2 : A * Real.log β ≤ A * (2 * y) := mul_le_mul_of_nonneg_left hlog hA0
  unfold exitPhiTh
  nlinarith [abs_nonneg T, le_abs_self T]

/-- The number of steps `n(β)` tends to infinity. -/
theorem exitStepsTh_large (K : Construction N ε) (θ T : ℝ) :
    ∃ β₁ : ℝ, ∀ β : ℝ, β₁ ≤ β → T ≤ (K.exitStepsTh θ β : ℝ) := by
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have hκ : 0 < kappa N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast K.two_le_N
    unfold kappa; positivity
  have hkl : 0 < kappa N * Real.log K.b := mul_pos hκ (Real.log_pos hb)
  obtain ⟨β₁, -, h⟩ := exitPhiTh_large N θ (K.βstar + T * (kappa N * Real.log K.b))
  refine ⟨β₁, fun β hβ => ?_⟩
  have h1 := h β hβ
  have h2 : T ≤ (exitPhiTh N θ β - K.βstar) / (kappa N * Real.log K.b) := by
    rw [le_div_iff₀ hkl]
    linarith
  exact h2.trans (Nat.le_ceil _)

/-- For exit data of c.exit, a level `m` and a bound `B`, there is a flow of the exit data with
`m + 1 ≤ M` and `β_m ≥ B`. -/
theorem exists_flow_large (K : Construction N ε) {θ C₀ βss δ : ℝ} {j : ℕ} {βbar : ℝ}
    (hX : K.ExitAtTh θ C₀ βss δ j βbar) (m : ℕ) (B : ℝ) :
    ∃ β : ℝ, βbar ≤ β ∧ ∃ M : ℕ, K.IsExitLevelTh θ δ β M ∧ ∃ Fl : Flow K, Fl.IsExitFlowTh θ j β M ∧
      m + 1 ≤ M ∧ B ≤ Fl.βs m := by
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have hκ : 0 < kappa N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast K.two_le_N
    unfold kappa; positivity
  have hkl : 0 < kappa N * Real.log K.b := mul_pos hκ (Real.log_pos hb)
  have hβs : (3 : ℝ) ≤ K.βstar := K.three_le_βstar
  obtain ⟨β₁, hβ₁⟩ := exitStepsTh_large K θ ((m : ℝ) + 1 + j + 2 * |B| / (kappa N * Real.log K.b))
  set β := max βbar β₁ with hβdef
  have hβ : βbar ≤ β := le_max_left _ _
  have hn := hβ₁ β (le_max_right _ _)
  obtain ⟨M, hM, hMn, hnM, hlo, hhi⟩ := hX.1.2.2 β hβ
  set n := K.exitStepsTh θ β with hndef
  have hn1 : 1 ≤ n := by omega
  have hL : K.L₀ ∣ ((K.sideA j M : ℕ+) : ℕ) := by
    simp only [Construction.sideA, PNat.mk_coe]
    exact Dvd.intro (K.b ^ j * K.b ^ M) (by ring)
  obtain ⟨Fl, hFn, hFL, hF0⟩ := Flow.exists_flow K n hn1 (K.sideA j M) hL β hlo hhi
  have hFl : Fl.IsExitFlowTh θ j β M := by
    refine ⟨hFn, hF0, ?_⟩
    show ((K.sideA j M : ℕ+) : ℕ) ∣ ((sideAt K.b K.b_pos Fl.n Fl.L' 0 : ℕ+) : ℕ)
    rw [hFL]
    simp only [sideAt, PNat.mk_coe]
    exact Dvd.intro_left _ rfl
  have hnR : ((m : ℝ) + 1 + j) ≤ n := by
    have : 0 ≤ 2 * |B| / (kappa N * Real.log K.b) := by positivity
    linarith
  have hmM : m + 1 ≤ M := by
    have : m + 1 + j ≤ n := by exact_mod_cast hnR
    omega
  obtain ⟨-, hhM, -, -, hdef, -⟩ := hX.2.2 β hβ M hM Fl hFl
  have hseqM : 0 < hseq N K.b K.βstar Fl.n M := by
    unfold hseq
    have : (M : ℝ) ≤ Fl.n := by rw [hFn]; exact_mod_cast hMn.le
    have : 0 ≤ kappa N * ((Fl.n : ℝ) - M) * Real.log K.b := by
      have := Real.log_pos hb
      have : 0 ≤ (Fl.n : ℝ) - M := by linarith
      positivity
    linarith
  have hC₀ : 0 < C₀ := hX.2.1
  have hdef1 : Fl.Def (m + 1) := by
    apply hdef
    have : 0 ≤ Fl.βs M / C₀ := div_nonneg (by linarith) hC₀.le
    have : ((m + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hmM
    linarith
  have hlo_m := (hdef1.2 m (Nat.lt_succ_self m)).1
  refine ⟨β, hβ, M, hM, Fl, hFl, hmM, ?_⟩
  have hnm : 2 * |B| / (kappa N * Real.log K.b) ≤ (Fl.n : ℝ) - m := by
    rw [hFn]
    have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have h1 : 2 * |B| ≤ kappa N * ((Fl.n : ℝ) - m) * Real.log K.b := by
    rw [div_le_iff₀ hkl] at hnm
    linarith
  unfold hseq at hlo_m
  linarith [le_abs_self B]

/-- `Σ_{i≤D} (if i ≤ q then g i else 0) = Σ_{i≤q} g i` for `q ≤ D`. -/
private theorem sum_range_ite (g : ℕ → ℝ) {q D : ℕ} (h : q ≤ D) :
    ∑ i ∈ Finset.range (D + 1), (if i ≤ q then g i else 0) = ∑ i ∈ Finset.range (q + 1), g i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **The part `Unique` of p.local** (12:379), from c.exit. -/
theorem unique (K : Construction N ε) (hExit : M2.Exit.Stmt N ε K) : M2.LocalExp.Unique N ε K := by
  intro θ hθ q q' F f f' hf hf' m i hi
  obtain ⟨C₀, hC₀, hX⟩ := hExit θ hθ
  obtain ⟨δ, j, βbar, hXa⟩ := hX 0
  obtain ⟨C, hC⟩ := hf C₀ hC₀
  obtain ⟨C', hC'⟩ := hf' C₀ hC₀
  set d : ℕ → ℝ := fun i => (if i ≤ q then f m i else 0) - (if i ≤ q' then f' m i else 0) with hd
  have hz := coeff_eq_zero_of_small d (max q q') (min q q') (|C| + |C'|) (min_le_max) ?_ i hi
  · have hiq : i ≤ q := le_trans hi (min_le_left _ _)
    have hiq' : i ≤ q' := le_trans hi (min_le_right _ _)
    simp only [hd, if_pos hiq, if_pos hiq'] at hz
    linarith
  intro η hη
  obtain ⟨β, hβ, M, hM, Fl, hFl, hmM, hlarge⟩ := exists_flow_large K hXa m (max 1 (2 / η))
  have hβm1 : 1 ≤ Fl.βs m := le_trans (le_max_left _ _) hlarge
  have hβm0 : 0 < Fl.βs m := by linarith
  obtain ⟨hm, -, hb⟩ := hC 0 δ j βbar hXa β hβ M hM Fl hFl m (by omega)
  obtain ⟨hm', -, hb'⟩ := hC' 0 δ j βbar hXa β hβ M hM Fl hFl m (by omega)
  set x := (Fl.βs m)⁻¹ with hx
  have hx0 : 0 < x := inv_pos.2 hβm0
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ hβm1
  have hpow : ∀ k : ℕ, Fl.βs m ^ (-(k : ℤ)) = x ^ k := by
    intro k
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hpow1 : ∀ k : ℕ, Fl.βs m ^ (-((k : ℤ) + 1)) = x ^ (k + 1) := by
    intro k
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hpow (k + 1)
  refine ⟨x, hx0, ?_, ?_⟩
  · rw [hx, inv_lt_comm₀ hβm0 hη]
    have : 2 / η ≤ Fl.βs m := le_trans (le_max_right _ _) hlarge
    have : η⁻¹ < 2 / η := by
      rw [div_eq_mul_inv]
      have := inv_pos.2 hη
      linarith
    linarith
  · simp only [hpow, hpow1] at hb hb'
    have hsum : ∑ i ∈ Finset.range (max q q' + 1), d i * x ^ i =
        ∑ i ∈ Finset.range (q + 1), f m i * x ^ i - ∑ i ∈ Finset.range (q' + 1), f' m i * x ^ i := by
      simp only [hd, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      rw [sum_range_ite (fun i => f m i * x ^ i) (le_max_left q q'),
        sum_range_ite (fun i => f' m i * x ^ i) (le_max_right q q')]
    rw [hsum]
    have hq : x ^ (q + 1) ≤ x ^ (min q q' + 1) :=
      pow_le_pow_of_le_one hx0.le hx1 (by have := min_le_left q q'; omega)
    have hq' : x ^ (q' + 1) ≤ x ^ (min q q' + 1) :=
      pow_le_pow_of_le_one hx0.le hx1 (by have := min_le_right q q'; omega)
    have hC1 : C * x ^ (q + 1) ≤ |C| * x ^ (min q q' + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hq (abs_nonneg C))
    have hC2 : C' * x ^ (q' + 1) ≤ |C'| * x ^ (min q q' + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)).trans
        (mul_le_mul_of_nonneg_left hq' (abs_nonneg C'))
    have := abs_sub_le (∑ i ∈ Finset.range (q + 1), f m i * x ^ i) (expM Fl m hm F)
      (∑ i ∈ Finset.range (q' + 1), f' m i * x ^ i)
    rw [abs_sub_comm (∑ i ∈ Finset.range (q + 1), f m i * x ^ i) (expM Fl m hm F)] at this
    calc _ ≤ _ := this
      _ ≤ C * x ^ (q + 1) + C' * x ^ (q' + 1) := add_le_add hb hb'
      _ ≤ _ := by rw [add_mul]; exact add_le_add hC1 hC2

end YMFlow.M2.Proofs.LocalExp
