module

public import YMFlow.M2.Proofs.OnEvent.TformT
public import YMFlow.Lib.OneStep.XM2
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.M2.Proofs.OnEvent.EvNorm
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# OnEvent: the size of the polynomials `P_j` at the fields of the event (09:322-334)

`pj_le`: the derivatives of `P_j` on `ℤ⁴` at the field `B(V)` are at most a power of `log β_m` (l.graphs (i)).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open Finset YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

/-- The derivatives of `P_j` from the norms of its coefficients. -/
theorem pj_abs_le {Lc : ℕ+} {K : Construction N ε} {H : HaarChart N} {q : ℕ} {Kq : Kern} {G : ℕ → (l : ℕ) → Form N l}
    {n : ℕ} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C) (hG : ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
      (GprimeZ K H q Kq G h l).wnorm ν ≤ ENNReal.ofReal C) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {o : Pt ℤ} {R : ℕ}
    (hL : 2 * R + 1 < (Lc : ℕ)) {B : Field (Torus Lc) (Lie N)} (hB : ∀ g, ¬ LinkOfCubeT (proj Lc o) R g → B g = 0)
    {P : ℝ} (hP : 0 ≤ P) (hBP : ∀ f, ‖B f‖ ≤ P) {l : ℕ} {es : Fin l → Link ℤ} (he : ∀ i, es i ∈ cubeL o R)
    (as : Fin l → LieIdx N) :
    |PjDerivZ K H q Kq G j (cubeLift o R B) es (fun i => lieBasis N (as i))| ≤
      (n + 2) * ((1 + (cubeL o R).card * Fintype.card (LieIdx N) * P) ^ (n + 2) * C) := by
  classical
  set S := (Finset.Icc 1 (j + 2)).filter fun d => (j + 2 - d) % 2 = 0
  have hQ : 0 ≤ ((cubeL o R).card : ℝ) * Fintype.card (LieIdx N) * P := by positivity
  rw [PjDerivZ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul S _
    ((1 + (cubeL o R).card * Fintype.card (LieIdx N) * P) ^ (n + 2) * C) fun d hd => ?_).trans ?_)
  · obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
    have hd3 := Finset.mem_Icc.1 hd1
    have h1 := abs_deriv_sub_le (N := N) hL (d := d) (l := l) 0 (heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) j d)
      hP hC (fun s _ => ?_) hB hBP he as
    · have h0 : (if h : l ≤ d then ((d - l).factorial : ℝ)⁻¹ * ∑ cs, rest (0 : CKern (Link (Torus Lc)) N d) B
          (fun i => projLink Lc (es i)) as h cs else 0) = 0 := by
        split_ifs
        · simp [rest, CKern.symC]
        · rfl
      rw [h0, zero_sub, abs_neg] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hC)
      exact (pow_le_pow_left₀ hQ (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    · have hw : d + 2 * ((j + 2 - d) / 2) - 2 = j := by omega
      have h3 := hG ((j + 2 - d) / 2) d hd3.1 (by omega) (by omega)
      have e1 : heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) j d =
          Form.coordZ (GprimeZ K H q Kq G ((j + 2 - d) / 2) d) := by
        rw [GprimeZ, YMFlow.Lib.Misc.coordZ_toForm, if_neg (by omega), if_neg (by omega), hw]
      rw [e1, Pi.zero_apply, zero_sub, abs_neg]
      have h4 := YMFlow.Lib.Misc.coef_le_of_wnorm hd3.1 hC _ h3 fun i => (s i).1
      have h5 : ‖GprimeZ K H q Kq G ((j + 2 - d) / 2) d fun i => (s i).1‖ ≤ C :=
        le_trans (le_mul_of_one_le_left (ContinuousMultilinearMap.opNorm_nonneg _)
          (Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _)))) h4
      refine ((ContinuousMultilinearMap.le_opNorm (GprimeZ K H q Kq G ((j + 2 - d) / 2) d fun i => (s i).1)
        fun i => lieBasis N (s i).2).trans ?_).trans h5
      exact mul_le_of_le_one_right (ContinuousMultilinearMap.opNorm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => norm_basis _)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : S.card ≤ j + 2 := (Finset.card_filter_le _ _).trans (by simp)
    calc (S.card : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast h4
      _ ≤ n + 2 := by push_cast; exact_mod_cast (by omega : j + 2 ≤ n + 2)

/-- **The size of the polynomials** on the event: less than every power of `β_m`. -/
theorem pj_main {K : Construction N ε} (hGB : GraphsBound.PartBounds K) (H : HaarChart N) {c : ℝ} (hc : 0 < c)
    (Cj : ℕ → ℝ) (q n : ℕ) {u : ℝ} (CW : ℝ) (CR : ℝ → ℝ → ℝ) {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (hD6 : 6 ≤ D) {η₁ : ℝ}
    (hη₁ : 0 < η₁) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    ∀ o : Pt ℤ, proj (F.side (m + 1)) o = S.o → ∀ (l : ℕ) (es : Fin l → Link ℤ), (∀ i, es i ∈ cubeL o S.RY) →
    ∀ (V : F.Coarse m) (as : Fin l → LieIdx N), ∀ k ∈ Icc 1 n, |PjDerivZ K H q (W F m hm1.prev 0).kernel
      (actionForms (W F m hm1.prev)) k (cubeLift o S.RY (S.Bfld V)) es (fun i => lieBasis N (as i))| ≤
        A * F.βs m ^ η₁ := by
  obtain ⟨η, hη, hη1, hin⟩ := YMFlow.Lib.OneStep.inputs_unif (N := N) hc Cj q n CW
  obtain ⟨ν', C, hν', hA, -⟩ := hGB n η (c / 2) hη hη1 (half_pos hc)
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨A, hA1, hlog⟩ := polylog_le (5 * D * (n + 2 : ℕ)) (by positivity) hη₁
  set d : ℝ := ((Fintype.card (LieIdx N) : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨(n + 2) * ((1 + 4 * d) ^ (n + 2) * A * |C|), by positivity, ?_⟩
  intro W hW F m hm1 S o ho l es hes V as k hk
  have hβ3 := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hl1 := Lib.Gaussian.one_le_log hβ3
  obtain ⟨hcls, hinp⟩ := hin (W F m hm1.prev) (hW.2.2.1 F m hm1.prev)
  set P := Real.log (F.βs m) ^ D with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hl1 hD0
  have hBz : ∀ g, ¬ LinkOfCubeT (proj (F.side (m + 1)) o) S.RY g → S.Bfld V g = 0 := fun g hg => by
    rw [ho] at hg
    exact if_neg fun h => hg h.2
  have hcard : ((cubeL o S.RY).card : ℝ) ≤ P ^ 4 * 4 := by
    have h1 : ((cubeL o S.RY).card : ℝ) ≤ (2 * (S.RY : ℝ) + 1) ^ 4 * 4 := by exact_mod_cast card_cubeL o S.RY
    have h2 := pow_le_pow_left₀ (by positivity) S.RY_hi 4
    linarith
  have h1 := pj_abs_le (N := N) (n := n) (R := S.RY) hν'.le (abs_nonneg C) (fun h l h1 h2 h3 =>
    ((hA H q _ _ hcls hinp).2 h l h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))) (mem_Icc.1 hk).1
    (mem_Icc.1 hk).2 S.RY_side hBz (by linarith) (YMFlow.Lib.Graphs.norm_Bfld_le S V) hes as
  have h2 : 1 + (cubeL o S.RY).card * d * P ≤ (1 + 4 * d) * P ^ 5 := by
    calc _ ≤ P ^ 5 + P ^ 4 * 4 * d * P := by gcongr; exact one_le_pow₀ hP1
      _ = _ := by ring
  have h3 : (P ^ 5) ^ (n + 2) ≤ A * F.βs m ^ η₁ := by
    refine le_trans (le_of_eq ?_) (hlog _ hβ3)
    rw [hP, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; ring
  refine h1.trans ?_
  calc _ ≤ (n + 2) * (((1 + 4 * d) * P ^ 5) ^ (n + 2) * |C|) := by gcongr
    _ = (n + 2) * ((1 + 4 * d) ^ (n + 2) * (P ^ 5) ^ (n + 2) * |C|) := by rw [mul_pow]
    _ ≤ (n + 2) * ((1 + 4 * d) ^ (n + 2) * (A * F.βs m ^ η₁) * |C|) := by gcongr
    _ = _ := by ring

/-- The orders above `n₀` are small. -/
theorem tail_le {n₀ n : ℕ} {β A η₁ v : ℝ} (hβ : 1 ≤ β) (hA : 0 ≤ A) (hv : v ≤ ((n₀ : ℝ) + 1) / 2) (a : ℕ → ℝ)
    (ha : ∀ k ∈ Icc 1 n, |a k| ≤ A * β ^ η₁) (hn : n₀ ≤ n) :
    |∑ k ∈ Icc 1 n, β ^ (-(k : ℝ) / 2) * a k - ∑ k ∈ Icc 1 n₀, β ^ (-(k : ℝ) / 2) * a k| ≤
      n * A * β ^ (-v + η₁) := by
  classical
  have hβ0 : 0 < β := by linarith
  have hsub : Icc 1 n₀ ⊆ Icc 1 n := Finset.Icc_subset_Icc_right hn
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * β ^ (-v + η₁)) fun k hk => ?_).trans ?_)
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hk
    have h3 : n₀ + 1 ≤ k := by simp only [mem_Icc] at h1 h2; omega
    have h4 : (n₀ : ℝ) + 1 ≤ k := by exact_mod_cast h3
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hβ0 _)]
    calc _ ≤ β ^ (-v) * (A * β ^ η₁) := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hβ (by linarith)) (ha k h1)
          (abs_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_add hβ0]; ring
  · have h5 : (Icc 1 n \ Icc 1 n₀).card ≤ n := (Finset.card_le_card sdiff_subset).trans (by simp)
    rw [nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by positivity)

end YMFlow.M2.Proofs.OnEvent
