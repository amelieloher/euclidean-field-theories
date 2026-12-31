module

public import YMFlow.M3.Proofs.Compositions.Gain0
public import YMFlow.Lib.Misc.Misc15

/-!
# l.compositions, helper: the gain of `J` times a lead

`Ψ_j = T_{00j} + Σ_{(m,i) ≠ (0,0)} T_{mik}`. The terms with `m + 2i ≥ g` gain `W^{-g}`; `T_{00j}` gains `W^{-1}` if
`J⁰` annihilates the constants and `T_{00j} - ρ|s|Φ_j(i)` gains `W^{-2}` if it maps the affine fields to `ρ` times
themselves; then also `T_{10k}` gains `W^{-2}` relative to `j = k + 1`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

variable {N : ℕ}

/-! ## Splitting the sums over `(m,i,k)` -/

/-- `(m,i,k)` with `m + i + k = j`, `(m,i) ≠ (0,0)`. -/
def pr1 (j : Fin 3) : Fin 3 → Fin 3 → Fin 3 → Bool := fun m i k =>
  decide ((m : ℕ) + i + k = j ∧ ¬((m : ℕ) = 0 ∧ (i : ℕ) = 0))

/-- `(m,i,k) = (1,0,j-1)`. -/
def pr10 (j : Fin 3) : Fin 3 → Fin 3 → Fin 3 → Bool := fun m i k =>
  decide ((m : ℕ) + i + k = j ∧ (m : ℕ) = 1 ∧ (i : ℕ) = 0)

/-- `(m,i,k)` with `m + i + k = j`, `m + 2i ≥ 2`. -/
def pr2 (j : Fin 3) : Fin 3 → Fin 3 → Fin 3 → Bool := fun m i k =>
  decide ((m : ℕ) + i + k = j ∧ 2 ≤ (m : ℕ) + 2 * i)

theorem sum3_split1 (j : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, (if (m : ℕ) + i + k = j then f m i k else 0) =
      f 0 0 j + ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, (if pr1 j m i k then f m i k else 0) := by
  fin_cases j <;> simp [pr1, Fin.sum_univ_three] <;> ring

theorem sum3_split2 (j : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, (if pr1 j m i k then f m i k else 0) =
      ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, (if pr10 j m i k then f m i k else 0) +
        ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, (if pr2 j m i k then f m i k else 0) := by
  fin_cases j <;> simp [pr1, pr10, pr2, Fin.sum_univ_three] <;> ring

section Gain

variable {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace} {J : TKer N κ.Ty κ₀.Ty} {R C e0 CJ cJ : ℝ}
  {Kp : Fin 3 → ℕ → ℝ}
  {Φ : Fin 3 → Option Dir → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}

theorem nonneg_B (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (m k : Fin 3) (q : ℕ) (E : ℝ) (w : Dir → ℝ) :
    0 ≤ mx (Lib.Misc.Am X m) * CJ * tA (Kp k) q * KcW κ₀ H.hb H.hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C) *
      Lib.Series.Wt w ^ E * Lib.Series.LRw R w ^ C := by
  have htA : 0 ≤ tA (Kp k) q := Finset.sum_nonneg fun i _ => by have := H.hKp k (q - i); positivity
  have := KcW_nonneg κ₀ H.hb H.hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C)
  have := mx_nonneg (Lib.Misc.Am X m)
  have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
  have := Lib.Series.Wt_rpow_pos E w
  have := H.hCJ
  positivity

/-- **The terms with `m + 2i ≥ g`.** -/
theorem GHyp.rest (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (j : Fin 3) (g : ℕ) (pr : Fin 3 → Fin 3 → Fin 3 → Bool)
    (hpr : ∀ m i k, pr m i k = true → (m : ℕ) + i + k = j ∧ g ≤ (m : ℕ) + 2 * i) (s : κ.Ty) (r : κ'.Ty)
    (α β : LieIdx N) :
    ContDiff ℝ ∞ (fun w => ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
      if pr m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) ∧
    ∀ q w, ‖iteratedFDeriv ℝ q (fun w => ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
      if pr m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) w‖ ≤
        PK X κ₀ H.hb H.hcJ CJ e0 C Kp q * Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - g - q) * Lib.Series.LRw R w ^ C := by
  have hT := fun m i k γ => trm_spec X H.hb κ κ₀ κ' J (Gof b κ₀ κ' Φ) H.hR H.hC
    (fun k s' r γ β => H.dbound_G k s' r γ β) H.hKp H.hCJ H.hcJ H.hJ m i k γ s r α β
  set B : Fin 3 → Fin 3 → Fin 3 → ℕ → (Dir → ℝ) → ℝ := fun m _ k q w => mx (Lib.Misc.Am X m) * CJ * tA (Kp k) q *
    KcW κ₀ H.hb H.hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C) * Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - g - q) *
      Lib.Series.LRw R w ^ C with hB
  have hS : ∀ (m i k : Fin 3), ContDiff ℝ ∞ (fun w => if pr m i k then
      ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) ∧ ∀ q w, ‖iteratedFDeriv ℝ q (fun w =>
        if pr m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) w‖ ≤
          ∑ _γ : LieIdx N, B m i k q w := by
    intro m i k
    by_cases hp : pr m i k = true
    · refine ite_bound _ (ContDiff.sum fun γ _ => (hT m i k γ).1) _ fun q w => ?_
      refine ((fsum_bound Finset.univ (fun γ => (hT m i k γ).1) _ fun γ => (hT m i k γ).2.2.2).2 q w).trans ?_
      refine Finset.sum_le_sum fun γ _ => ?_
      obtain ⟨hj, hg⟩ := hpr m i k hp
      have htA : 0 ≤ tA (Kp k) q := Finset.sum_nonneg fun i _ => by have := H.hKp k (q - i); positivity
      have := KcW_nonneg κ₀ H.hb H.hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C)
      have := mx_nonneg (Lib.Misc.Am X m)
      have := H.hCJ
      have hL := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
      have hexp : ((m : ℕ) : ℝ) + (e0 + 2 * ((k : ℕ) : ℝ)) - q ≤ e0 + 2 * ((j : ℕ) : ℝ) - g - q := by
        have h' : ((m : ℕ) : ℝ) + (i : ℕ) + (k : ℕ) = (j : ℕ) := by exact_mod_cast hj
        have h'' : (g : ℝ) ≤ ((m : ℕ) : ℝ) + 2 * (i : ℕ) := by exact_mod_cast hg
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Wt_rpow_mono hexp w) (by positivity)) hL.le
    · simp only [hp, Bool.false_eq_true, if_false]
      refine ⟨contDiff_const, fun q w => ?_⟩
      rw [Lib.Resolvent.iteratedFDeriv_eventually_zero (f := fun _ => (0 : ℝ)) Filter.EventuallyEq.rfl q, norm_zero]
      exact Finset.sum_nonneg fun γ _ => nonneg_B H m k q _ w
  have h3 := fun m i => fsum_bound Finset.univ (fun k => (hS m i k).1) _ fun k => (hS m i k).2
  have h2 := fun m => fsum_bound Finset.univ (fun i => (h3 m i).1) _ fun i => (h3 m i).2
  have h1 := fsum_bound Finset.univ (fun m => (h2 m).1) _ fun m => (h2 m).2
  refine ⟨h1.1, fun q w => (h1.2 q w).trans (le_of_eq ?_)⟩
  simp only [hB, PK, Finset.sum_mul]

end Gain

/-! ## The constants -/

section Consts

variable (X : Lie N) (κ₀ : JSpace) {b : ℕ} (hb : 1 ≤ b) {cJ : ℝ} (hcJ : 0 < cJ) (CJ e0 C : ℝ)
  (Kp : Fin 3 → ℕ → ℝ)

/-- The constants of the gain `W^{-1}`. -/
def PA (q : ℕ) : ℝ := PK X κ₀ hb hcJ CJ e0 C Kp q + ∑ j : Fin 3, (Fintype.card (LieIdx N) : ℝ) *
  (CJ * Kp j (q + 1) * KcW κ₀ hb hcJ (1 + |e0 + 2 * (j : ℕ) - (q + 1 : ℕ)| + C))

/-- The constants of the terms `(1,0,k)`. -/
def P10 (q : ℕ) : ℝ := ∑ _m : Fin 3, ∑ _i : Fin 3, ∑ k : Fin 3, (Fintype.card (LieIdx N × Dir) : ℝ) *
  (mx (Lib.Misc.Am X 1) * CJ * KA hcJ * tA (Kp k) (q + 1) *
    KcW κ₀ hb (half_pos hcJ) (1 + |e0 + 2 * (k : ℕ) + 1 - (q + 1 : ℕ)| + C))

/-- The constants of the gain `W^{-2}`. -/
def PB (q : ℕ) : ℝ := PK X κ₀ hb hcJ CJ e0 C Kp q + ∑ j : Fin 3, (Fintype.card (LieIdx N) : ℝ) *
  (CJ * Kp j (q + 2) * KcW κ₀ hb hcJ (2 + |e0 + 2 * (j : ℕ) - (q + 2 : ℕ)| + C)) + P10 X κ₀ hb hcJ CJ e0 C Kp q

variable {X κ₀ hb hcJ CJ e0 C Kp}

theorem PK_nonneg (hCJ : 0 ≤ CJ) (hKp : ∀ k q, 0 ≤ Kp k q) (q : ℕ) : 0 ≤ PK X κ₀ hb hcJ CJ e0 C Kp q := by
  refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun γ _ => ?_
  have htA : 0 ≤ tA (Kp k) q := Finset.sum_nonneg fun i _ => by have := hKp k (q - i); positivity
  have := KcW_nonneg κ₀ hb hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C)
  have := mx_nonneg (Lib.Misc.Am X m)
  positivity

theorem PA_nonneg (hCJ : 0 ≤ CJ) (hKp : ∀ k q, 0 ≤ Kp k q) (q : ℕ) : 0 ≤ PA X κ₀ hb hcJ CJ e0 C Kp q := by
  refine add_nonneg (PK_nonneg hCJ hKp q) (Finset.sum_nonneg fun j _ => ?_)
  have := KcW_nonneg κ₀ hb hcJ (1 + |e0 + 2 * (j : ℕ) - (q + 1 : ℕ)| + C)
  have := hKp j (q + 1)
  positivity

theorem P10_nonneg (hCJ : 0 ≤ CJ) (hKp : ∀ k q, 0 ≤ Kp k q) (q : ℕ) : 0 ≤ P10 X κ₀ hb hcJ CJ e0 C Kp q := by
  refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
  have htA : 0 ≤ tA (Kp k) (q + 1) := Finset.sum_nonneg fun i _ => by have := hKp k (q + 1 - i); positivity
  have := KcW_nonneg κ₀ hb (half_pos hcJ) (1 + |e0 + 2 * (k : ℕ) + 1 - (q + 1 : ℕ)| + C)
  have := mx_nonneg (Lib.Misc.Am X 1)
  have := (KA_spec hcJ).1
  positivity

theorem PB_nonneg (hCJ : 0 ≤ CJ) (hKp : ∀ k q, 0 ≤ Kp k q) (q : ℕ) : 0 ≤ PB X κ₀ hb hcJ CJ e0 C Kp q := by
  refine add_nonneg (add_nonneg (PK_nonneg hCJ hKp q) (Finset.sum_nonneg fun j _ => ?_))
    (P10_nonneg hCJ hKp q)
  have := KcW_nonneg κ₀ hb hcJ (2 + |e0 + 2 * (j : ℕ) - (q + 2 : ℕ)| + C)
  have := hKp j (q + 2)
  positivity

end Consts

section Gain2

variable {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace} {J : TKer N κ.Ty κ₀.Ty} {R C e0 CJ cJ : ℝ}
  {Kp : Fin 3 → ℕ → ℝ}
  {Φ : Fin 3 → Option Dir → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}

/-- **Gain `W^{-1}`** if `J⁰` annihilates the constants. -/
theorem GHyp.gainA (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (hK : ConstMom b J) (j : Fin 3) (s : κ.Ty)
    (r : κ'.Ty) (α β : LieIdx N) :
    ContDiff ℝ ∞ (Psi X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) j s r α β) ∧ ∀ q w,
      ‖iteratedFDeriv ℝ q (Psi X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) j s r α β) w‖ ≤
        PA X κ₀ H.hb H.hcJ CJ e0 C Kp q * Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 1 - q) * Lib.Series.LRw R w ^ C := by
  have H0 := H.ser00 j s (κ'.typ b r) α β
  have hR1 := H.rest (κ' := κ') j 1 (pr1 j) (fun m i k h => by simp [pr1] at h; omega) s r α β
  set Rest := fun w => ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
    if pr1 j m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0 with hRest
  set T := tser (fun γ p => J 0 s p α γ * κ₀.len b p) (uu b κ κ₀ s)
    (fun γ p => Φ j (κ₀.dir p) (κ'.typ b r) γ β) with hT
  have e : Psi X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) j s r α β = T + Rest := by
    funext w
    simp only [Psi, Pi.add_apply, hRest]
    rw [sum3_split1 j (fun m i k => ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w), hT,
      ← congrFun (t00_eq (Φ := Φ) j s r α β) w]
  rw [e]
  refine ⟨H0.spec.1.add hR1.1, fun q w => ?_⟩
  rw [iteratedFDeriv_add_apply (H0.spec.1.contDiffAt.of_le (by exact_mod_cast le_top))
    (hR1.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans ?_
  have h1 := H0.cancel1 (fun q w v => H.hk00A hK j s (κ'.typ b r) α β q w v) q w
  have h2 := hR1.2 q w
  have ex : Lib.Series.Wt w ^ (e0 + 2 * ((j : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) = Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 1 - q) := by
    congr 1; push_cast; ring
  have ex2 : Lib.Series.Wt w ^ (e0 + 2 * ((j : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - q) = Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 1 - q) := by
    norm_num
  rw [ex] at h1
  rw [ex2] at h2
  have hWL : 0 ≤ Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 1 - q) * Lib.Series.LRw R w ^ C := by
    have := Lib.Series.Wt_rpow_pos (e0 + 2 * (j : ℕ) - 1 - q) w
    have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
    positivity
  have hs := Finset.single_le_sum (f := fun j : Fin 3 => (Fintype.card (LieIdx N) : ℝ) *
    (CJ * Kp j (q + 1) * KcW κ₀ H.hb H.hcJ (1 + |e0 + 2 * (j : ℕ) - (q + 1 : ℕ)| + C)))
    (fun j _ => by
      have := KcW_nonneg κ₀ H.hb H.hcJ (1 + |e0 + 2 * (j : ℕ) - (q + 1 : ℕ)| + C)
      have := H.hKp j (q + 1); have := H.hCJ
      positivity) (Finset.mem_univ j)
  simp only [PA]
  nlinarith [mul_le_mul_of_nonneg_right hs hWL]

/-- **The terms `(1,0,k)`** if `J⁰` maps the affine fields to multiples of themselves. -/
theorem GHyp.rest10 (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) {ρ : ℝ} (hK : AffMom b J ρ) (j : Fin 3) (s : κ.Ty)
    (r : κ'.Ty) (α β : LieIdx N) :
    ContDiff ℝ ∞ (fun w => ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
      if pr10 j m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) ∧
    ∀ q w, ‖iteratedFDeriv ℝ q (fun w => ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
      if pr10 j m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) w‖ ≤
        P10 X κ₀ H.hb H.hcJ CJ e0 C Kp q * Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 2 - q) * Lib.Series.LRw R w ^ C := by
  set B : Fin 3 → Fin 3 → Fin 3 → ℕ → (Dir → ℝ) → ℝ := fun _ _ k q w => (Fintype.card (LieIdx N × Dir) : ℝ) *
    (mx (Lib.Misc.Am X 1) * CJ * KA H.hcJ * tA (Kp k) (q + 1) *
      KcW κ₀ H.hb (half_pos H.hcJ) (1 + |e0 + 2 * (k : ℕ) + 1 - (q + 1 : ℕ)| + C)) *
        Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 2 - q) * Lib.Series.LRw R w ^ C with hB
  have hBn : ∀ m i k q w, 0 ≤ B m i k q w := fun m i k q w => by
    have htA : 0 ≤ tA (Kp k) (q + 1) := Finset.sum_nonneg fun i _ => by have := H.hKp k (q + 1 - i); positivity
    have := KcW_nonneg κ₀ H.hb (half_pos H.hcJ) (1 + |e0 + 2 * (k : ℕ) + 1 - (q + 1 : ℕ)| + C)
    have := mx_nonneg (Lib.Misc.Am X 1)
    have := (KA_spec H.hcJ).1
    have := H.hCJ
    have := Lib.Series.Wt_rpow_pos (e0 + 2 * (j : ℕ) - 2 - q) w
    have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
    simp only [hB]
    positivity
  have hS : ∀ (m i k : Fin 3), ContDiff ℝ ∞ (fun w => if pr10 j m i k then
      ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) ∧ ∀ q w, ‖iteratedFDeriv ℝ q (fun w =>
        if pr10 j m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0) w‖ ≤
          B m i k q w := by
    intro m i k
    by_cases hp : pr10 j m i k = true
    · have hp' := hp
      simp only [pr10, decide_eq_true_eq] at hp'
      obtain ⟨hj, hm, hi⟩ := hp'
      obtain rfl : m = 1 := Fin.ext hm
      obtain rfl : i = 0 := Fin.ext hi
      have hjk : ((j : ℕ) : ℝ) = (k : ℕ) + 1 := by
        have : (j : ℕ) = (k : ℕ) + 1 := by simp at hj; omega
        exact_mod_cast this
      have H1 := H.ser10 k s (κ'.typ b r) α β
      have e := H.t10_eq (κ' := κ') k s r α β
      refine ite_bound _ (by rw [e]; exact H1.spec.1) _ fun q w => ?_
      rw [e]
      refine (H1.cancel1 (fun q w v => H.hk10 hK k s (κ'.typ b r) α β q w v) q w).trans (le_of_eq ?_)
      have ex : Lib.Series.Wt w ^ (e0 + 2 * ((k : ℕ) : ℝ) + 1 - ((q + 1 : ℕ) : ℝ)) =
          Lib.Series.Wt w ^ (e0 + 2 * ((j : ℕ) : ℝ) - 2 - q) := by
        congr 1; rw [hjk]; push_cast; ring
      rw [ex]
    · simp only [hp, Bool.false_eq_true, if_false]
      refine ⟨contDiff_const, fun q w => ?_⟩
      rw [Lib.Resolvent.iteratedFDeriv_eventually_zero (f := fun _ => (0 : ℝ)) Filter.EventuallyEq.rfl q, norm_zero]
      exact hBn m i k q w
  have h3 := fun m i => fsum_bound Finset.univ (fun k => (hS m i k).1) _ fun k => (hS m i k).2
  have h2 := fun m => fsum_bound Finset.univ (fun i => (h3 m i).1) _ fun i => (h3 m i).2
  have h1 := fsum_bound Finset.univ (fun m => (h2 m).1) _ fun m => (h2 m).2
  refine ⟨h1.1, fun q w => (h1.2 q w).trans (le_of_eq ?_)⟩
  simp only [hB, P10, Finset.sum_mul]

/-- **Gain `W^{-2}`** after subtracting `ρ|s|Φ_j(i)`, if `J⁰` maps the affine fields to `ρ` times themselves. -/
theorem GHyp.gainB (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) {ρ : ℝ} (hK : AffMom b J ρ) (j : Fin 3) (s : κ.Ty)
    (r : κ'.Ty) (α β : LieIdx N) :
    ContDiff ℝ ∞ (fun w => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) j s r α β w -
      ρ * κ.len b s * Φ j (κ.dir s) (κ'.typ b r) α β w) ∧ ∀ q w,
      ‖iteratedFDeriv ℝ q (fun w => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) j s r α β w -
        ρ * κ.len b s * Φ j (κ.dir s) (κ'.typ b r) α β w) w‖ ≤
        PB X κ₀ H.hb H.hcJ CJ e0 C Kp q * Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 2 - q) * Lib.Series.LRw R w ^ C := by
  have H0 := H.ser00 j s (κ'.typ b r) α β
  have hhc : ContDiff ℝ ∞ (fun w => ρ * κ.len b s * Φ j (κ.dir s) (κ'.typ b r) α β w) :=
    contDiff_const.mul (H.hΦ j _ _ α β).1
  have hR10 := H.rest10 (κ' := κ') hK j s r α β
  have hR2 := H.rest (κ' := κ') j 2 (pr2 j) (fun m i k h => by simp [pr2] at h; omega) s r α β
  set R10 := fun w => ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
    if pr10 j m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0 with hR10d
  set R2 := fun w => ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
    if pr2 j m i k then ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w else 0 with hR2d
  set T := tser (fun γ p => J 0 s p α γ * κ₀.len b p) (uu b κ κ₀ s)
    (fun γ p => Φ j (κ₀.dir p) (κ'.typ b r) γ β) with hT
  have e : (fun w => Psi X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) j s r α β w -
      ρ * κ.len b s * Φ j (κ.dir s) (κ'.typ b r) α β w) =
      (fun w => T w - ρ * κ.len b s * Φ j (κ.dir s) (κ'.typ b r) α β w) + (R10 + R2) := by
    funext w
    simp only [Psi, Pi.add_apply, hR10d, hR2d]
    rw [sum3_split1 j (fun m i k => ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w),
      sum3_split2 j (fun m i k => ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) m i k γ s r α β w), hT,
      ← congrFun (t00_eq (Φ := Φ) j s r α β) w]
    ring
  rw [e]
  refine ⟨(H0.spec.1.sub hhc).add (hR10.1.add hR2.1), fun q w => ?_⟩
  rw [iteratedFDeriv_add_apply (g := R10 + R2) ((H0.spec.1.sub hhc).contDiffAt.of_le (by exact_mod_cast le_top))
    ((hR10.1.add hR2.1).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_add_apply (hR10.1.contDiffAt.of_le (by exact_mod_cast le_top))
    (hR2.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans ?_
  have h1 := H0.cancel2 hhc (fun q w v => H.hk00B hK j s (κ'.typ b r) α β q w v) q w
  have h2 := hR10.2 q w
  have h3 := hR2.2 q w
  have h23 := (norm_add_le (iteratedFDeriv ℝ q R10 w) (iteratedFDeriv ℝ q R2 w)).trans (add_le_add h2 h3)
  have ex : Lib.Series.Wt w ^ (e0 + 2 * ((j : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) = Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 2 - q) := by
    congr 1; push_cast; ring
  have ex2 : Lib.Series.Wt w ^ (e0 + 2 * ((j : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - q) = Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 2 - q) := by
    norm_num
  rw [ex] at h1
  rw [ex2] at h23
  have hWL : 0 ≤ Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - 2 - q) * Lib.Series.LRw R w ^ C := by
    have := Lib.Series.Wt_rpow_pos (e0 + 2 * (j : ℕ) - 2 - q) w
    have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
    positivity
  have hs := Finset.single_le_sum (f := fun j : Fin 3 => (Fintype.card (LieIdx N) : ℝ) *
    (CJ * Kp j (q + 2) * KcW κ₀ H.hb H.hcJ (2 + |e0 + 2 * (j : ℕ) - (q + 2 : ℕ)| + C)))
    (fun j _ => by
      have := KcW_nonneg κ₀ H.hb H.hcJ (2 + |e0 + 2 * (j : ℕ) - (q + 2 : ℕ)| + C)
      have := H.hKp j (q + 2); have := H.hCJ
      positivity) (Finset.mem_univ j)
  simp only [PB]
  nlinarith [mul_le_mul_of_nonneg_right hs hWL]

end Gain2

end YMFlow.M3.Proofs.Compositions
