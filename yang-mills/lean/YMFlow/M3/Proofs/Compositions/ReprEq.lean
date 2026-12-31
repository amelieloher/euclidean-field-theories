module

public import YMFlow.M3.Proofs.Compositions.Repr
public import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Taylor.Taylor08

/-!
# l.compositions, helper: `fc(JF) = Ψ` and the absolute convergence of `JF`
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

variable {N : ℕ}

theorem lin_sig (x y z : Dir → ℝ) : lin (x - y) (x - z) = Lib.Resolvent.sig x y z := by
  rw [lin_apply, Lib.Resolvent.sig_eq]
  simp only [Pi.sub_apply]
  ring

theorem mx_le_card {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) {B : ℝ} (hA : ∀ α β, |A α β| ≤ B) :
    mx A ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  calc mx A ≤ ∑ _α : ι, ∑ _β : ι, B := Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hA α β
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem mat_tsum_apply {ι κ : Type} (M : ι → Matrix κ κ ℝ) (hM : ∀ α β, Summable fun i => M i α β)
    (α β : κ) : (∑' i, M i) α β = ∑' i, M i α β := by
  have h : Summable M := Pi.summable.mpr fun α => Pi.summable.mpr fun β => hM α β
  exact (Pi.hasSum.mp (Pi.hasSum.mp h.hasSum α) β).tsum_eq.symm

/-- The weights of a middle site. -/
theorem weights_mid (x y z : Dir → ℝ) {E C R : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C) (hR : 2 ≤ R) :
    (1 + |Lib.Misc.kU x y|) ^ 2 ≤ 9 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 4 * Lib.Series.Wt (x - y) ^ 4 ∧
    (1 + |Lib.Misc.kU y z|) ^ 2 ≤ 9 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 6 * Lib.Series.Wt (x - y) ^ 6 ∧
    Lib.Series.Wt (y - z) ^ E ≤ (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ E * Lib.Series.Wt (x - y) ^ E ∧
    Lib.Series.LRw R (y - z) ^ C ≤ Lib.Series.LRw R (x - z) ^ C * Lib.Series.Wt (x - y) ^ C := by
  have hx := Lib.Series.one_le_Wt x
  have hw := Lib.Series.one_le_Wt (x - z)
  have hu := Lib.Series.one_le_Wt (x - y)
  have hy : Lib.Series.Wt y ≤ Lib.Series.Wt x * Lib.Series.Wt (x - y) := by
    have := Lib.Series.Wt_sub_le x (x - y); rwa [sub_sub_cancel] at this
  have hyz : Lib.Series.Wt (y - z) ≤ Lib.Series.Wt (x - z) * Lib.Series.Wt (x - y) := by
    have := Lib.Series.Wt_sub_le (x - z) (x - y); rwa [sub_sub_sub_cancel_left] at this
  have hQ : 1 ≤ Lib.Series.Wt x * Lib.Series.Wt (x - z) := one_le_mul_of_one_le_of_one_le hx hw
  have k1 := abs_kU_le x y
  have k2 := abs_kU_le y z
  have hyz1 := Lib.Series.one_le_Wt (y - z)
  have hy1 := Lib.Series.one_le_Wt y
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 1 + |Lib.Misc.kU x y| ≤ 3 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 2 * Lib.Series.Wt (x - y) ^ 2 := by
      have h1 : Lib.Series.Wt x ≤ (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 2 :=
        (le_mul_of_one_le_right (by linarith) hw).trans (by nlinarith)
      have h2 : 2 * Lib.Series.Wt x * Lib.Series.Wt (x - y) ^ 2 ≤ 2 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 2 * Lib.Series.Wt (x - y) ^ 2 := by gcongr
      have h3 : 1 ≤ (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 2 * Lib.Series.Wt (x - y) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ) (one_le_pow₀ hu)
      linarith
    calc (1 + |Lib.Misc.kU x y|) ^ 2 ≤ (3 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 2 * Lib.Series.Wt (x - y) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  · have h1 : |Lib.Misc.kU y z| ≤ 2 * (Lib.Series.Wt x * Lib.Series.Wt (x - y)) * (Lib.Series.Wt (x - z) * Lib.Series.Wt (x - y)) ^ 2 := by
      refine k2.trans ?_
      have : Lib.Series.Wt (y - z) ^ 2 ≤ (Lib.Series.Wt (x - z) * Lib.Series.Wt (x - y)) ^ 2 := pow_le_pow_left₀ (by linarith) hyz 2
      have h0 : 0 ≤ Lib.Series.Wt y := by linarith
      calc 2 * Lib.Series.Wt y * Lib.Series.Wt (y - z) ^ 2 ≤ 2 * (Lib.Series.Wt x * Lib.Series.Wt (x - y)) * (Lib.Series.Wt (x - z) * Lib.Series.Wt (x - y)) ^ 2 := by gcongr
        _ = _ := rfl
    have : 1 + |Lib.Misc.kU y z| ≤ 3 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 3 * Lib.Series.Wt (x - y) ^ 3 := by
      have h2 : Lib.Series.Wt x * Lib.Series.Wt (x - z) ^ 2 ≤ (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 3 := by
        have : Lib.Series.Wt x * Lib.Series.Wt (x - z) ^ 2 = (Lib.Series.Wt x * Lib.Series.Wt (x - z)) * Lib.Series.Wt (x - z) := by ring
        rw [this, pow_succ]
        gcongr
        · nlinarith
        · exact le_mul_of_one_le_left (by linarith) hx
      have h3 : 1 ≤ (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 3 * Lib.Series.Wt (x - y) ^ 3 := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hQ) (one_le_pow₀ hu)
      have e : 2 * (Lib.Series.Wt x * Lib.Series.Wt (x - y)) * (Lib.Series.Wt (x - z) * Lib.Series.Wt (x - y)) ^ 2 =
          2 * (Lib.Series.Wt x * Lib.Series.Wt (x - z) ^ 2) * Lib.Series.Wt (x - y) ^ 3 := by ring
      have h4 : 2 * (Lib.Series.Wt x * Lib.Series.Wt (x - z) ^ 2) * Lib.Series.Wt (x - y) ^ 3 ≤
          2 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 3 * Lib.Series.Wt (x - y) ^ 3 := by gcongr
      linarith
    calc (1 + |Lib.Misc.kU y z|) ^ 2 ≤ (3 * (Lib.Series.Wt x * Lib.Series.Wt (x - z)) ^ 3 * Lib.Series.Wt (x - y) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  · rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by linarith) (hyz.trans ?_) hE
    nlinarith
  · rw [← Real.mul_rpow (Lib.Series.LRw_pos hR _).le (by positivity)]
    have := Lib.Series.LRw_sub_le hR (x - z) (x - y)
    rw [sub_sub_sub_cancel_left] at this
    exact Real.rpow_le_rpow (Lib.Series.LRw_pos hR _).le this hC

/-- **Absolute convergence of `JF`.** -/
theorem mulSummable_of_G (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (J : TKer N κ.Ty κ₀.Ty)
    (F : TKer N κ₀.Ty κ'.Ty) (G : Fin 3 → κ₀.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    {R C e0 CJ cJ : ℝ} {Kp : Fin 3 → ℕ → ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C)
    (hG : ∀ (k : Fin 3) s' r γ β, Lib.Resolvent.DBound (e0 + 2 * (k : ℕ)) C R (Kp k) (G k s' r γ β))
    (hKp : ∀ k p, 0 ≤ Kp k p) (hCJ : 0 ≤ CJ) (hcJ : 0 < cJ) (hJ : JDecay X b κ κ₀ J CJ cJ)
    (hGr : ∀ (k : Fin 3) s' s'', ∀ γ β, Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F k s' s'' γ β =
      G k s' s'' γ β ((κ₀.sites b).pos s' - (κ'.sites b).pos s'')) :
    J.MulSummable F := by
  intro a c s s'' α β
  set x := (κ.sites b).pos s
  set z := (κ'.sites b).pos s''
  set KK := ∑ k : Fin 3, Kp k 0
  have hKK : 0 ≤ KK := Finset.sum_nonneg fun k _ => hKp k 0
  set E := |e0| + 4
  have hE : 0 ≤ E := by positivity
  set M : ℝ := 10 + E + C
  set Q := Lib.Series.Wt x * Lib.Series.Wt (x - z)
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (Lib.Series.one_le_Wt _) (Lib.Series.one_le_Wt _)
  set K0 := (Fintype.card (LieIdx N) : ℝ) ^ 2 * (9 * Q ^ 4 * AA X * CJ) * (9 * Q ^ 6 * AA X * (KK * Q ^ E *
    Lib.Series.LRw R (x - z) ^ C))
  have hK0 : 0 ≤ K0 := by
    have := AA_nonneg X
    have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR (x - z)) C
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Q) E
    positivity
  refine Summable.of_norm_bounded (((KcW_spec κ₀ hb hcJ M x).1).mul_left K0) fun s' => ?_
  set y := (κ₀.sites b).pos s'
  obtain ⟨w1, w2, w3, w4⟩ := weights_mid x y z hE hC hR
  rw [Real.norm_eq_abs]
  have hu := Lib.Series.one_le_Wt (x - y)
  have hexp := Real.exp_nonneg (-(cJ * ‖x - y‖))
  -- the entries of `J`
  have hJb : ∀ α' γ, |J a s s' α' γ| ≤ 9 * Q ^ 4 * Lib.Series.Wt (x - y) ^ 4 * AA X * (CJ * Real.exp (-(cJ * ‖x - y‖))) := by
    intro α' γ
    refine (coef_bound X _ _ J a s s' (by positivity) (fun k hk α'' β'' => hJ k hk s s' α'' β'') α' γ).trans ?_
    have := AA_nonneg X
    gcongr
  -- the entries of `F`
  have hFb : ∀ γ β', |F c s' s'' γ β'| ≤
      9 * Q ^ 6 * Lib.Series.Wt (x - y) ^ 6 * AA X * (KK * (Q ^ E * Lib.Series.Wt (x - y) ^ E) * (Lib.Series.LRw R (x - z) ^ C * Lib.Series.Wt (x - y) ^ C)) := by
    intro γ β'
    have hB : ∀ (k : ℕ), k ≤ 2 → ∀ γ' β'', |Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F k s' s'' γ' β''| ≤
        KK * (Q ^ E * Lib.Series.Wt (x - y) ^ E) * (Lib.Series.LRw R (x - z) ^ C * Lib.Series.Wt (x - y) ^ C) := by
      intro k hk γ' β''
      have h := hGr ⟨k, by omega⟩ s' s'' γ' β''
      simp only at h
      rw [h]
      have hd := (hG ⟨k, by omega⟩ s' s'' γ' β'').2 0 (y - z)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at hd
      refine (hd.trans (le_of_eq rfl : _ ≤ Kp ⟨k, by omega⟩ 0 * Lib.Series.Wt (y - z) ^ (e0 + 2 * (k : ℝ)) *
        Lib.Series.LRw R (y - z) ^ C)).trans ?_
      have hk' : e0 + 2 * (k : ℝ) ≤ E := by
        have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        have := le_abs_self e0
        simp only [E]; linarith
      have h1 : Lib.Series.Wt (y - z) ^ (e0 + 2 * (k : ℝ)) ≤ Lib.Series.Wt (y - z) ^ E := Wt_rpow_mono hk' _
      have h2 : Kp ⟨k, by omega⟩ 0 ≤ KK :=
        Finset.single_le_sum (f := fun k => Kp k 0) (fun k _ => hKp k 0) (Finset.mem_univ _)
      have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR (y - z)) C
      have := Lib.Series.Wt_rpow_pos E (y - z)
      have := Lib.Series.Wt_rpow_pos (e0 + 2 * (k : ℝ)) (y - z)
      calc Kp ⟨k, by omega⟩ 0 * Lib.Series.Wt (y - z) ^ (e0 + 2 * (k : ℝ)) * Lib.Series.LRw R (y - z) ^ C
          ≤ KK * Lib.Series.Wt (y - z) ^ E * Lib.Series.LRw R (y - z) ^ C := by gcongr
        _ ≤ _ := by gcongr
    have hBn : 0 ≤ KK * (Q ^ E * Lib.Series.Wt (x - y) ^ E) * (Lib.Series.LRw R (x - z) ^ C * Lib.Series.Wt (x - y) ^ C) := by
      have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR (x - z)) C
      have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Q) E
      have := Lib.Series.Wt_rpow_pos E (x - y)
      have := Lib.Series.Wt_rpow_pos C (x - y)
      positivity
    refine (coef_bound X _ _ F c s' s'' hBn hB γ β').trans ?_
    have := AA_nonneg X
    have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR (x - z)) C
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Q) E
    gcongr
  have hJm := mx_le_card (J a s s') hJb
  have hFn : 0 ≤ 9 * Q ^ 6 * Lib.Series.Wt (x - y) ^ 6 * AA X * (KK * (Q ^ E * Lib.Series.Wt (x - y) ^ E) *
      (Lib.Series.LRw R (x - z) ^ C * Lib.Series.Wt (x - y) ^ C)) := by
    have := AA_nonneg X
    have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR (x - z)) C
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Q) E
    have := Lib.Series.Wt_rpow_pos E (x - y)
    have := Lib.Series.Wt_rpow_pos C (x - y)
    positivity
  have hprod := abs_mul_apply_le (J a s s') (F c s' s'') hFn hFb α β
  refine hprod.trans ?_
  have hAA := AA_nonneg X
  have hLC := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR (x - z)) C
  have hQE := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Q) E
  have e1 : Lib.Series.Wt (x - y) ^ M = (Lib.Series.Wt (x - y) ^ 4 * Lib.Series.Wt (x - y) ^ 6) * Lib.Series.Wt (x - y) ^ E * Lib.Series.Wt (x - y) ^ C := by
    simp only [M]
    rw [Real.rpow_add (Lib.Series.Wt_pos _), Real.rpow_add (Lib.Series.Wt_pos _), show (10 : ℝ) = (10 : ℕ) by norm_num,
      Real.rpow_natCast]
    ring
  calc mx (J a s s') * (9 * Q ^ 6 * Lib.Series.Wt (x - y) ^ 6 * AA X * (KK * (Q ^ E * Lib.Series.Wt (x - y) ^ E) *
        (Lib.Series.LRw R (x - z) ^ C * Lib.Series.Wt (x - y) ^ C)))
      ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * (9 * Q ^ 4 * Lib.Series.Wt (x - y) ^ 4 * AA X *
          (CJ * Real.exp (-(cJ * ‖x - y‖)))) * (9 * Q ^ 6 * Lib.Series.Wt (x - y) ^ 6 * AA X * (KK * (Q ^ E *
            Lib.Series.Wt (x - y) ^ E) * (Lib.Series.LRw R (x - z) ^ C * Lib.Series.Wt (x - y) ^ C))) := by
        refine mul_le_mul_of_nonneg_right hJm ?_
        have := Lib.Series.Wt_rpow_pos E (x - y)
        have := Lib.Series.Wt_rpow_pos C (x - y)
        positivity
    _ = K0 * (Lib.Series.Wt (x - y) ^ M * Real.exp (-(cJ * ‖x - y‖))) := by
        rw [e1]; simp only [K0]; ring

/-- **The coefficients of `JF` in transport frames are the values of `Ψ`.** -/
theorem fc_mul_eq_psi (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (J : TKer N κ.Ty κ₀.Ty)
    (F : TKer N κ₀.Ty κ'.Ty) (G : Fin 3 → κ₀.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    {R C e0 CJ cJ : ℝ} {Kp : Fin 3 → ℕ → ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C)
    (hG : ∀ (k : Fin 3) s' r γ β, Lib.Resolvent.DBound (e0 + 2 * (k : ℕ)) C R (Kp k) (G k s' r γ β))
    (hKp : ∀ k p, 0 ≤ Kp k p) (hCJ : 0 ≤ CJ) (hcJ : 0 < cJ) (hJ : JDecay X b κ κ₀ J CJ cJ)
    (hJC : J.CommColourX X) (hs : J.MulSummable F) {r : κ'.Ty}
    (hGr : ∀ (k : Fin 3) s' s'', κ'.typ b s'' = κ'.typ b r → ∀ γ β,
      Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F k s' s'' γ β = G k s' r γ β ((κ₀.sites b).pos s' - (κ'.sites b).pos s''))
    (j : Fin 3) (s : κ.Ty) {s'' : κ'.Ty} (h : κ'.typ b s'' = κ'.typ b r) (α β : LieIdx N) :
    Lib.Taylor.fc X (κ.sites b) (κ'.sites b) (J.mul F) j s s'' α β =
      Psi X b κ κ₀ κ' J G j s r α β ((κ.sites b).pos s - (κ'.sites b).pos s'') := by
  set x := (κ.sites b).pos s
  set z := (κ'.sites b).pos s''
  have hT := fun m i k γ α β => trm_spec X hb κ κ₀ κ' J G hR hC hG hKp hCJ hcJ hJ m i k γ s r α β
  have hsum : ∀ (m i k : Fin 3) γ α β, Summable fun s' => termFn (cfJ X b κ κ₀ J m i s s' α γ)
      (x - (κ₀.sites b).pos s') m (G k s' r γ β) (x - z) := fun m i k γ α β => by
    have := (hT m i k γ α β).2.1 0 (x - z)
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.of_norm
  -- the entries of one term of the product formula
  have hpt : ∀ s' α β, (∑ m : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, if (m : ℕ) + a + c = j then
      Lib.Resolvent.sig x ((κ₀.sites b).pos s') z ^ (m : ℕ) • (Lib.Misc.Am X m * Lib.Taylor.fc X (κ.sites b) (κ₀.sites b) J a s s' *
        Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F c s' s'') else 0) α β =
      ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, if (m : ℕ) + i + k = j then
        ∑ γ, termFn (cfJ X b κ κ₀ J m i s s' α γ) (x - (κ₀.sites b).pos s') m (G k s' r γ β) (x - z) else 0 := by
    intro s' α β
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [termFn, cfJ]
      rw [lin_sig, show x - z - (x - (κ₀.sites b).pos s') = (κ₀.sites b).pos s' - z by abel,
        ← hGr k s' s'' h γ β]
      ring
    · rfl
  rw [Lib.Resolvent.fc_mul (dS₀ := κ₀.sites b) hJC hs j s s'']
  have hM : ∀ α β, Summable fun s' : κ₀.Ty => (∑ m : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, if (m : ℕ) + a + c = j then
      Lib.Resolvent.sig x ((κ₀.sites b).pos s') z ^ (m : ℕ) • (Lib.Misc.Am X m * Lib.Taylor.fc X (κ.sites b) (κ₀.sites b) J a s s' *
        Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F c s' s'') else 0) α β := fun α β => by
    simp only [hpt]
    refine summable_sum fun m _ => summable_sum fun i _ => summable_sum fun k _ => ?_
    split_ifs
    · exact summable_sum fun γ _ => hsum m i k γ α β
    · exact summable_zero
  rw [mat_tsum_apply _ hM]
  simp only [hpt]
  have hS : ∀ m i k : Fin 3, Summable fun s' : κ₀.Ty => if (m : ℕ) + i + k = j then
      ∑ γ, termFn (cfJ X b κ κ₀ J m i s s' α γ) (x - (κ₀.sites b).pos s') m (G k s' r γ β) (x - z) else 0 := by
    intro m i k
    split_ifs
    · exact summable_sum fun γ _ => hsum m i k γ α β
    · exact summable_zero
  rw [Summable.tsum_finsetSum fun m _ => summable_sum fun i _ => summable_sum fun k _ => hS m i k]
  simp only [Psi, trm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Summable.tsum_finsetSum fun i _ => summable_sum fun k _ => hS m i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun k _ => hS m i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · exact Summable.tsum_finsetSum fun γ _ => hsum m i k γ α β
  · exact tsum_zero

end YMFlow.M3.Proofs.Compositions
