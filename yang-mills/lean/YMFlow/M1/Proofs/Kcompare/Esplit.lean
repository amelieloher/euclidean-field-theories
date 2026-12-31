module

public import YMFlow.M1.Proofs.Kcompare.Gap

/-!
# Kcompare, helper: the energy side (Step 3)

`H_{m+1} = (H_{m+1} - S_{m+1}) + β_{m+1} W̃_{m+1} + E_{m+1}`; the second derivative of
`B' ↦ H_{m+1}(ι(exp(sB')))` at `B` is the sum of the three second derivatives, bounded by
`gap_part`, `w_part` and `em_part`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The second derivative of a sum of three functions along a slice where each is `C²`. -/
theorem dirDeriv_add3 {L : ℕ+} (f g h : Field (Torus L) (Lie N) → ℝ) (B : Field (Torus L) (Lie N))
    (es : Fin 2 → Link (Torus L)) (Xs : Fin 2 → Lie N)
    (hf : ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ => f (B + ∑ i, t i • atLink (es i) (Xs i))) 0)
    (hg : ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ => g (B + ∑ i, t i • atLink (es i) (Xs i))) 0)
    (hh : ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ => h (B + ∑ i, t i • atLink (es i) (Xs i))) 0) :
    dirDeriv (fun B' => f B' + g B' + h B') B es Xs =
      dirDeriv f B es Xs + dirDeriv g B es Xs + dirDeriv h B es Xs := by
  unfold dirDeriv
  have e1 : (fun t : Fin 2 → ℝ => (fun B' => f B' + g B' + h B') (B + ∑ i, t i • atLink (es i) (Xs i))) =
      (fun t : Fin 2 → ℝ => f (B + ∑ i, t i • atLink (es i) (Xs i))) +
        (fun t : Fin 2 → ℝ => g (B + ∑ i, t i • atLink (es i) (Xs i))) +
        (fun t : Fin 2 → ℝ => h (B + ∑ i, t i • atLink (es i) (Xs i))) := rfl
  have hfg : ContDiffAt ℝ 2 ((fun t : Fin 2 → ℝ => f (B + ∑ i, t i • atLink (es i) (Xs i))) +
      (fun t : Fin 2 → ℝ => g (B + ∑ i, t i • atLink (es i) (Xs i)))) 0 := hf.add hg
  rw [e1, iteratedFDeriv_add_apply hfg hh, iteratedFDeriv_add_apply hf hg]
  rfl

/-- `PartDW` with `D = 0`, `j = 2`, as a real sum. -/
theorem dw_real (hDW : Data.PartDW N ε K) : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (y : Field (Torus (F.side m)) (Lie N)) (e₁ : Link (Torus (F.side m))) (Xs : Fin 3 → Lie N),
    (∀ i, ‖Xs i‖ ≤ 1) → ∑ es : Fin 2 → Link (Torus (F.side m)),
      |dirDeriv (fun A' : Field (Torus (F.side m)) (Lie N) =>
          F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A'))) y
        (Fin.cons e₁ es : Fin 3 → Link (Torus (F.side m))) Xs| ≤
        Cw * F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ 3 := by
  obtain ⟨C, hC⟩ := hDW 0 le_rfl
  refine ⟨max C 0, le_max_right _ _, fun F m hm y e₁ Xs hXs => ?_⟩
  have h := hC F m hm 2 (by norm_num) y e₁ Xs hXs
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
  have hα0 : 0 < F.βs m := by have := (F.adm m hm).three_le; linarith
  have hs0 : 0 ≤ F.βs m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hα0.le _
  set f := fun A' : Field (Torus (F.side m)) (Lie N) =>
    F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A'))
  have hsum : ∑ es : Fin 2 → Link (Torus (F.side m)),
      ‖dirDeriv f y (Fin.cons e₁ es : Fin 3 → Link (Torus (F.side m))) Xs‖ₑ =
      ENNReal.ofReal (∑ es : Fin 2 → Link (Torus (F.side m)),
        |dirDeriv f y (Fin.cons e₁ es : Fin 3 → Link (Torus (F.side m))) Xs|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun es _ => ?_
    rw [Real.enorm_eq_ofReal_abs]
  rw [hsum] at h
  have hnn : 0 ≤ ∑ es : Fin 2 → Link (Torus (F.side m)),
      |dirDeriv f y (Fin.cons e₁ es : Fin 3 → Link (Torus (F.side m))) Xs| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 h) with h' | h'
  · refine h'.trans ?_
    have : C * F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ (2 + 1) ≤
        max C 0 * F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ 3 := by
      have := le_max_left C 0
      have hp : 0 ≤ F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ 3 := by positivity
      nlinarith
    exact this
  · have : 0 ≤ max C 0 * F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ 3 := by
      have := le_max_right C 0
      positivity
    linarith

/-- **Step 3**: the second derivative of `B' ↦ H_{m+1}(ι(exp(sB')))`. -/
theorem energy_bound (hData : Data.Stmt N ε K) (hSbar : Sbar.Stmt N ε K)
    (hSE : SmoothEnergy.Stmt N ε K) (hHinv : Hinv.Stmt N ε K) (hPR : PerRule.Stmt N)
    (hKF : KForm.Stmt N ε K) (hN : Normal.Stmt N ε K) :
    ∃ CE CEm c' C' Cw : ℝ, 0 ≤ CE ∧ 0 ≤ CEm ∧ 0 < c' ∧ 0 ≤ Cw ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (logW : SU N → Lie N),
    (∀ V, expSU (logW V) = V) →
    ∀ (P : Link (Torus (F.side (m + 1))) → Prop) [DecidablePred P]
    (W : Field (Torus (F.side (m + 1))) (SU N)) (e₁ e₂ : Link (Torus (F.side (m + 1)))),
    P e₁ → P e₂ → ∀ X₁ X₂ : Lie N, ‖X₁‖ ≤ 1 → ‖X₂‖ ≤ 1 →
    ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) (V : Field (Torus (F.side (m + 1))) (SU N))
      (g : Gauge (Torus (F.side (m + 1))) N),
      iotaV P W (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B)) = gaugeAct g V →
    ∀ ρ : ℝ, (∀ e, P e → ‖B e‖ ≤ ρ) → 0 ≤ ρ →
    ∀ R : ℝ, 0 ≤ R → (∀ g, ¬ P g → R ≤ (ldist e₁ g : ℝ)) →
      |dirDeriv (fun B' => F.energyAt (m + 1) hm1
          (iotaV P W (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B')))) B ![e₁, e₂] ![X₁, X₂] -
        F.βs (m + 1) / F.βs m *
          (perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂ * inner ℝ X₁ X₂)| ≤
        CE * (F.βs m ^ (-(1 / 2 : ℝ))) ^ 2 * coordSum F m hm1 e₁ e₂ V +
        CEm * (F.βs (m + 1))⁻¹ +
        F.βs (m + 1) / F.βs m * (2 * max (C' * F.βs (m + 1) ^ C' *
            Real.exp (-(c' * R) / (1 + Real.log (F.βs (m + 1)) ^ 2))) 0 +
          (Module.finrank ℝ (Lie N) : ℝ) *
            (F.βs m ^ (-(1 / 2 : ℝ)) / F.βs (m + 1) ^ (-(1 / 2 : ℝ)) * ρ) *
            (Cw * F.βs (m + 1) * (F.βs (m + 1) ^ (-(1 / 2 : ℝ))) ^ 3)) := by
  obtain ⟨hDA, -, hDC, -, hDW, hDE⟩ := hData
  obtain ⟨CE, hCE⟩ := gap_part (K := K) hDE
  obtain ⟨CEm, hCEm0, hCEm⟩ := em_part (K := K) hDE
  obtain ⟨cS, CS, hcS, hfam⟩ := hSbar.1
  obtain ⟨c', C', hc', hPC⟩ := hDC cS CS hcS
  obtain ⟨Cw, hCw0, hCw⟩ := dw_real hDW
  obtain ⟨Cse, hCse⟩ := hSE.1 1 le_rfl
  refine ⟨max CE 0, CEm, c', C', Cw, le_max_right _ _, hCEm0, hc', hCw0,
    fun F m hm1 logW hlogW P _ W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ B V g hV ρ hB hρ R hR hfar => ?_⟩
  set s := F.βs m ^ (-(1 / 2 : ℝ)) with hs
  have hα3 : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hα0 : 0 < F.βs m := by linarith
  have hl0 : 0 < s := Real.rpow_pos_of_pos hα0 _
  have hl1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  -- the three parts
  obtain ⟨hgc, hgb⟩ := hCE F m hm1 (hCse F (m + 1) hm1).1 (gaugeInv_gap hHinv.2 F (m + 1) hm1)
    P W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ s hl0 hl1 B V g hV
  obtain ⟨hec, heb⟩ := hCEm F m hm1 (hDA.1 F m hm1).2.le P W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ B
  obtain ⟨e, he⟩ := hfam F (m + 1) hm1
  obtain ⟨-, hT, -, -, hEv, -⟩ := hPC F (m + 1) hm1 e he
  obtain ⟨hwc, hwb⟩ := w_part hPR hKF hN F m hm1 _ hT hEv
    (fun y e₁ Xs hXs => hCw F (m + 1) hm1 y e₁ Xs hXs) logW hlogW P W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ B
    hB hρ hR hfar
  -- the split
  have hsplit : (fun B' => F.energyAt (m + 1) hm1 (iotaV P W (expField (s • B')))) =
      fun B' => SmoothEnergy.gap F (m + 1) hm1 (iotaV P W (expField (s • B'))) +
        F.βs (m + 1) * F.Wt (m + 1) hm1 (iotaV P W (expField (s • B'))) +
        F.Em (m + 1) hm1 (iotaV P W (expField (s • B'))) := by
    funext B'
    simp only [SmoothEnergy.gap, Flow.S]
    ring
  rw [hsplit, dirDeriv_add3 _ _ _ B _ _ hgc hwc hec]
  have hgb' : |dirDeriv (fun B' => SmoothEnergy.gap F (m + 1) hm1 (iotaV P W (expField (s • B')))) B
      ![e₁, e₂] ![X₁, X₂]| ≤ max CE 0 * s ^ 2 * coordSum F m hm1 e₁ e₂ V := by
    refine hgb.trans ?_
    by_cases hCE0 : 0 ≤ CE
    · rw [max_eq_left hCE0]
    · -- then the bound is a negative multiple of a nonnegative sum: it is `≤ 0`, hence `= 0`
      push Not at hCE0
      have hcs : 0 ≤ coordSum F m hm1 e₁ e₂ V :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => abs_nonneg _
      have : CE * s ^ 2 * coordSum F m hm1 e₁ e₂ V ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hCE0.le (sq_nonneg _)) hcs
      rw [max_eq_right hCE0.le]
      simpa using this
  set Kp := F.βs (m + 1) / F.βs m *
    (perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂ * inner ℝ X₁ X₂)
  have htri : ∀ a b c : ℝ, |a + b + c - Kp| ≤ |a| + |c| + |b - Kp| := by
    intro a b c
    have h1 := abs_add_le (a + c) (b - Kp)
    have h2 := abs_add_le a c
    have : a + b + c - Kp = a + c + (b - Kp) := by ring
    rw [this]
    linarith
  refine (htri _ _ _).trans ?_
  linarith

end YMFlow.M1.Kcompare
