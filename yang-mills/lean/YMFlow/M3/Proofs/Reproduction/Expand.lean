module

public import YMFlow.M3.Proofs.Reproduction.Uniq
public import YMFlow.Lib.Laplace.RQ14
public import YMFlow.Paper.Defs.S11Crit

/-!
# The coefficients of the block average from Laplace's expansion at a coarse field

`NiceExp K W L γ`: Laplace's expansion `-log laplaceIntV(exp B) = κ(β) + Σ_{h<4} β^{1-h}γ_h(B) + O(β^{-3})` for small
`B`, with smooth `γ_h` (what Laplace's method gives in the coordinates `V = exp B`). Inserting `B ↦ β^{-1/2}B` and
comparing with the expansion of `IsTorusBlockAverage` (`J = 4`) gives, by the uniqueness of expansions in `s = β^{-1/2}`,
`P_j(B) = Σ_{2h+1 ≤ j+2} taylorCoeff (j+2-2h) (s ↦ γ_h(sB))` for `j ≤ 4` (`ptor_eq`; B:45-53).
-/

@[expose] public section

noncomputable section

open Finset Set

namespace YMFlow.M3.Proofs.Reproduction

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {L : ℕ+}

theorem laplaceInt_eq_V (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (L : ℕ+)
    (c' β : ℝ) (B : Field (Torus L) (Lie N)) :
    laplaceInt K W L c' β B = laplaceIntV K W L c' β (expField (β ^ (-(1 : ℝ) / 2) • B)) := rfl

/-- `s² β^{1-h} = s^{2h}` for `β = s^{-2}`. -/
theorem sq_mul_rpow_one_sub {s : ℝ} (hs : 0 < s) (h : ℕ) :
    s ^ 2 * ((s ^ 2)⁻¹ : ℝ) ^ ((1 : ℝ) - h) = s ^ (2 * h) := by
  rw [YMFlow.Lib.Misc.rpow_one_sub_nat (by positivity), inv_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    ← pow_mul]

/-- The Taylor coefficients of `s ↦ γ(sB)`. -/
private def tc (γ : Fin 4 → Field (Torus L) (Lie N) → ℝ) (B : Field (Torus L) (Lie N)) (h : Fin 4) (k : ℕ) : ℝ :=
  iteratedDeriv k (fun s : ℝ => γ h (s • B)) 0 / k.factorial

private theorem tc_zero (γ : Fin 4 → Field (Torus L) (Lie N) → ℝ) (B : Field (Torus L) (Lie N)) (h : Fin 4) :
    tc γ B h 0 = γ h 0 := by
  simp [tc]

/-- The polynomial identity behind the comparison of the two expansions. -/
private theorem poly_identity (T : Fin 4 → ℕ → ℝ) (P : ℕ → ℝ) (s : ℝ) :
    ∑ m ∈ range (6 + 1), ((∑ h : Fin 4, if 2 * (h : ℕ) + 1 ≤ m then T h (m - 2 * h) else 0) -
        (if 2 ≤ m then P (m - 2) else 0)) * s ^ m =
      ∑ h : Fin 4, s ^ (2 * (h : ℕ)) *
          (∑ k ∈ range (6 - 2 * (h : ℕ) + 1), T h k * s ^ k - T h 0) -
        ∑ j ∈ range (4 + 1), s ^ (j + 2) * P j := by
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- **The coefficients of the block average** (j ≤ 4) from Laplace's expansion. -/
theorem ptor_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (L : ℕ+)
    {γ : Fin 4 → Field (Torus L) (Lie N) → ℝ} (hγ : YMFlow.Lib.Laplace.NiceExp K W L γ)
    {P : ℕ → Field (Torus L) (Lie N) → ℝ} (hP : IsTorusBlockAverage K W L P) {j : ℕ} (hj : j ≤ 4)
    (B : Field (Torus L) (Lie N)) :
    P j B = ∑ h : Fin 4, if 2 * (h : ℕ) + 1 ≤ j + 2 then
      taylorCoeff (j + 2 - 2 * h) (fun s : ℝ => γ h (s • B)) else 0 := by
  obtain ⟨hγs, c₀, hc₀, -, hγe⟩ := hγ
  obtain ⟨-, c₁, hc₁, -, hPe⟩ := hP
  obtain ⟨r, C, β₀, κ, hr, hβ₀, hexp⟩ := hγe (min c₀ c₁) (lt_min hc₀ hc₁) (min_le_left _ _)
  obtain ⟨C₁, β₁, hβ₁, hP4⟩ := hPe (min c₀ c₁) (lt_min hc₀ hc₁) (min_le_right _ _) B 4
  have hD : ∀ h : Fin 4, ∃ D, ∀ s ∈ Icc (0 : ℝ) 1, |γ h (s • B) -
      ∑ k ∈ range (6 - 2 * (h : ℕ) + 1), tc γ B h k * s ^ k| ≤ D * s ^ (6 - 2 * (h : ℕ) + 1) := by
    intro h
    obtain ⟨D, hD⟩ := YMFlow.Lib.Laplace.taylor_slice_bound (G := fun p : Field (Torus L) (Lie N) × ℝ => γ h (p.2 • p.1))
      ((hγs h).comp (contDiff_snd.smul contDiff_fst)) (isCompact_singleton (x := B)) 1 (6 - 2 * (h : ℕ))
    exact ⟨D, fun s hs => hD B rfl s hs⟩
  choose D hD using hD
  set c' := min c₀ c₁
  -- the threshold in `s`
  set β₂ := max (max β₀ β₁) 1 with hβ₂
  have hβ₂p : 0 < β₂ := lt_max_of_lt_right one_pos
  set s₀ := min ((β₂)⁻¹ ^ ((1 : ℝ) / 2)) (r / (‖B‖ + 1)) with hs₀
  have hs₀p : 0 < s₀ := lt_min (Real.rpow_pos_of_pos (inv_pos.2 hβ₂p) _) (by positivity)
  set a : ℕ → ℝ := fun m => (∑ h : Fin 4, if 2 * (h : ℕ) + 1 ≤ m then tc γ B h (m - 2 * h) else 0) -
    (if 2 ≤ m then P (m - 2) B else 0) with ha
  set C' : ℝ := |C₁| + 2 * |C| + ∑ h, |D h| with hC'
  have key : ∀ s : ℝ, 0 < s → s ≤ s₀ → |∑ m ∈ range (6 + 1), a m * s ^ m| ≤ C' * s ^ (6 + 1) := by
    intro s hs hss
    have hs1 : s ≤ 1 := by
      have h1 : s ≤ (β₂)⁻¹ ^ ((1 : ℝ) / 2) := hss.trans (min_le_left _ _)
      have h2 : (β₂)⁻¹ ^ ((1 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (inv_nonneg.2 hβ₂p.le) (inv_le_one_of_one_le₀ (le_max_right _ _)) (by norm_num)
      linarith
    set β : ℝ := (s ^ 2)⁻¹ with hβ
    have hβs : β ^ (-(1 : ℝ) / 2) = s := by
      rw [YMFlow.Lib.Laplace.inv_sq_rpow_nat hs _ 1 (by ring), pow_one]
    have hβ₂le : β₂ ≤ β := by
      have h1 : s ≤ (β₂)⁻¹ ^ ((1 : ℝ) / 2) := hss.trans (min_le_left _ _)
      have h2 : s ^ 2 ≤ (β₂)⁻¹ := by
        have := pow_le_pow_left₀ hs.le h1 2
        rwa [← Real.rpow_natCast ((β₂)⁻¹ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (inv_nonneg.2 hβ₂p.le),
          show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at this
      exact (le_inv_comm₀ (pow_pos hs 2) hβ₂p).1 h2
    have hβ0 : β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ₂le)
    have hβ1 : β₁ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ₂le)
    have hsB : ‖s • B‖ ≤ r := by
      have h1 : s ≤ r / (‖B‖ + 1) := hss.trans (min_le_right _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      calc s * ‖B‖ ≤ r / (‖B‖ + 1) * ‖B‖ := by gcongr
        _ ≤ r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg B]
    have E1 := hP4 β hβ1
    have E2 := (hexp β hβ0 (s • B) hsB).2
    have E3 := (hexp β hβ0 0 (by rw [norm_zero]; exact hr.le)).2
    rw [laplaceInt_eq_V, laplaceInt_eq_V, hβs, smul_zero] at E1
    -- everything in powers of `s`, multiplied by `s²`
    set X := s ^ 2 * (-Real.log (laplaceIntV K W L c' β (expField (s • B))) +
      Real.log (laplaceIntV K W L c' β (expField 0))) with hX
    set Pj := ∑ j ∈ range (4 + 1), s ^ (j + 2) * P j B with hPj
    set Gd := ∑ h : Fin 4, s ^ (2 * (h : ℕ)) * (γ h (s • B) - γ h 0) with hGd
    set Pol := ∑ h : Fin 4, s ^ (2 * (h : ℕ)) *
      (∑ k ∈ range (6 - 2 * (h : ℕ) + 1), tc γ B h k * s ^ k - tc γ B h 0) with hPol
    have hs2 : 0 < s ^ 2 := by positivity
    have b1 : |X - Pj| ≤ |C₁| * s ^ 7 := by
      have e : X - Pj = s ^ 2 * ((-Real.log (laplaceIntV K W L c' β (expField (s • B))) +
          Real.log (laplaceIntV K W L c' β (expField 0))) -
          ∑ j ∈ range (4 + 1), β ^ (-(j : ℝ) / 2) * P j B) := by
        rw [hX, hPj, mul_sub, mul_sum]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [YMFlow.Lib.Laplace.inv_sq_rpow_nat hs _ j (by ring), pow_add]
        ring
      rw [e, abs_mul, abs_of_pos hs2]
      have h5 : β ^ (-((4 : ℕ) + 1 : ℝ) / 2) = s ^ 5 := YMFlow.Lib.Laplace.inv_sq_rpow_nat hs _ 5 (by norm_num)
      calc s ^ 2 * |_| ≤ s ^ 2 * (C₁ * β ^ (-((4 : ℕ) + 1 : ℝ) / 2)) := by gcongr; exact_mod_cast E1.2.2
        _ = C₁ * s ^ 7 := by rw [h5]; ring
        _ ≤ |C₁| * s ^ 7 := by gcongr; exact le_abs_self _
    have b2 : |X - Gd| ≤ 2 * |C| * s ^ 7 := by
      have e : X - Gd = s ^ 2 * ((-Real.log (laplaceIntV K W L c' β (expField (s • B))) - κ β -
            ∑ h : Fin 4, β ^ ((1 : ℝ) - (h : ℕ)) * γ h (s • B)) -
          (-Real.log (laplaceIntV K W L c' β (expField 0)) - κ β -
            ∑ h : Fin 4, β ^ ((1 : ℝ) - (h : ℕ)) * γ h 0)) := by
        have hsum : ∀ g : Fin 4 → ℝ, s ^ 2 * ∑ h : Fin 4, β ^ ((1 : ℝ) - (h : ℕ)) * g h =
            ∑ h : Fin 4, s ^ (2 * (h : ℕ)) * g h := by
          intro g
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by rw [← mul_assoc, sq_mul_rpow_one_sub hs]
        have := hsum fun h => γ h (s • B)
        have h0 := hsum fun h => γ h 0
        rw [hX, hGd]
        simp only [mul_sub, sum_sub_distrib] at this h0 ⊢
        linarith
      rw [e, abs_mul, abs_of_pos hs2]
      have h6 : β ^ (-3 : ℝ) = s ^ 6 := YMFlow.Lib.Laplace.inv_sq_rpow_nat hs _ 6 (by norm_num)
      have hsub := abs_sub _ _ |>.trans (add_le_add E2 E3)
      calc s ^ 2 * |_| ≤ s ^ 2 * (C * β ^ (-3 : ℝ) + C * β ^ (-3 : ℝ)) := by gcongr
        _ = 2 * C * s ^ 8 := by rw [h6]; ring
        _ ≤ 2 * |C| * s ^ 7 := by
          have h87 : s ^ 8 ≤ s ^ 7 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
          have hC : C ≤ |C| := le_abs_self C
          have : 0 ≤ s ^ 8 := by positivity
          nlinarith [abs_nonneg C]
    have b3 : |Pol - Gd| ≤ (∑ h, |D h|) * s ^ 7 := by
      rw [hPol, hGd, ← sum_sub_distrib, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
      have hh : (h : ℕ) ≤ 3 := by omega
      have e : s ^ (2 * (h : ℕ)) * (∑ k ∈ range (6 - 2 * (h : ℕ) + 1), tc γ B h k * s ^ k - tc γ B h 0) -
          s ^ (2 * (h : ℕ)) * (γ h (s • B) - γ h 0) =
          -(s ^ (2 * (h : ℕ)) * (γ h (s • B) - ∑ k ∈ range (6 - 2 * (h : ℕ) + 1), tc γ B h k * s ^ k)) := by
        rw [tc_zero]; ring
      rw [e, abs_neg, abs_mul, abs_of_pos (by positivity)]
      calc s ^ (2 * (h : ℕ)) * |_| ≤ s ^ (2 * (h : ℕ)) * (D h * s ^ (6 - 2 * (h : ℕ) + 1)) := by
            gcongr; exact hD h s ⟨hs.le, hs1⟩
        _ = D h * s ^ 7 := by
            rw [mul_left_comm, ← pow_add, show 2 * (h : ℕ) + (6 - 2 * (h : ℕ) + 1) = 7 by omega]
        _ ≤ |D h| * s ^ 7 := by gcongr; exact le_abs_self _
    rw [poly_identity (tc γ B) (fun j => P j B) s]
    calc |Pol - Pj| = |(Pol - Gd) - (X - Gd) + (X - Pj)| := by ring_nf
      _ ≤ |Pol - Gd| + |X - Gd| + |X - Pj| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ (∑ h, |D h|) * s ^ 7 + 2 * |C| * s ^ 7 + |C₁| * s ^ 7 := by gcongr
      _ = C' * s ^ (6 + 1) := by rw [hC']; ring
  have hz := YMFlow.Lib.Misc.coeffs_zero_of_bound 6 a C' s₀ hs₀p key (j + 2) (by omega)
  simp only [ha, if_pos (show 2 ≤ j + 2 by omega), Nat.add_sub_cancel] at hz
  rw [← sub_eq_zero.1 hz]
  rfl

end YMFlow.M3.Proofs.Reproduction
