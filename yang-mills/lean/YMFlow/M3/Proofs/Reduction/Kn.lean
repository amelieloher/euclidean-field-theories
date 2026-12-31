module

public import YMFlow.M3.Proofs.Reduction.Two
public import YMFlow.M3.Proofs.Reduction.Ln
public import YMFlow.Lib.Misc.RS1

/-!
# l.reduction, helper: classes of lines

Polynomial growth (`GG`) and decay faster than every power (`DecL`) of lines: sums, transposes, the cutoff `χ_R`, and
compact support.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {A B : Type}

section Chi

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ)
include hχ

theorem chiR_nonneg (R : ℝ) (x : Dir → ℝ) : 0 ≤ chiR χ R x :=
  (hχ.2.1 (esq x / R ^ 2) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg R))).1

end Chi

theorem chiR_neg (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) : chiR χ R (-x) = chiR χ R x := by rw [chiR, chiR, Lib.Ward.esq_neg]

/-! ## Polynomial growth -/

section GGs

variable {α β : Type} {w : α → ℝ} {u : β → ℝ} (hw : ∀ a, 1 ≤ w a) (hu : ∀ b, 1 ≤ u b)

include hw hu in
theorem gg_mono {L : α → β → Lib.Ward.T3} {K K' : ℕ} {C : ℝ} (hC : 0 ≤ C) (hK : K ≤ K')
    (h : ∀ a b, Lib.Ward.n3 (L a b) ≤ C * (w a ^ K * u b ^ K)) : ∀ a b, Lib.Ward.n3 (L a b) ≤ C * (w a ^ K' * u b ^ K') := by
  intro a b
  refine (h a b).trans (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ (hw a) hK)
    (pow_le_pow_right₀ (hu b) hK) (pow_nonneg (zero_le_one.trans (hu b)) _)
    (pow_nonneg (zero_le_one.trans (hw a)) _)) hC)

include hw hu in
theorem gg_add {L L' : α → β → Lib.Ward.T3} (h : Lib.Ward.GG w u L) (h' : Lib.Ward.GG w u L') : Lib.Ward.GG w u fun a b => L a b + L' a b := by
  obtain ⟨K, C, hC, hk⟩ := h
  obtain ⟨K', C', hC', hk'⟩ := h'
  have e1 := gg_mono hw hu hC (Nat.le_add_right K K') hk
  have e2 := gg_mono hw hu hC' (Nat.le_add_left K' K) hk'
  exact ⟨K + K', C + C', add_nonneg hC hC', fun a b => (Lib.Ward.n3_add_le _ _).trans (by
    have := e1 a b; have := e2 a b; rw [add_mul]; linarith)⟩

include hw hu in
theorem gg_sub {L L' : α → β → Lib.Ward.T3} (h : Lib.Ward.GG w u L) (h' : Lib.Ward.GG w u L') : Lib.Ward.GG w u fun a b => L a b - L' a b := by
  simpa only [sub_eq_add_neg] using gg_add hw hu h (Lib.Ward.GG.neg h')

theorem gg_smul {L : α → β → Lib.Ward.T3} (h : Lib.Ward.GG w u L) {f : α → β → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a b, |f a b| ≤ B) :
    Lib.Ward.GG w u fun a b => f a b • L a b := by
  obtain ⟨K, C, hC, hk⟩ := h
  refine ⟨K, B * C, mul_nonneg hB hC, fun a b => ?_⟩
  rw [Lib.Ward.n3_smul, mul_assoc]
  exact mul_le_mul (hf a b) (hk a b) (Lib.Ward.n3_nonneg _) hB

end GGs

/-! ## Decay -/

section Decs

variable {α β : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ}

theorem decL_add {L L' : α → β → Lib.Ward.T3} (h : Lib.Ward.DecL pa pb L) (h' : Lib.Ward.DecL pa pb L') : Lib.Ward.DecL pa pb fun a b => L a b + L' a b := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  refine ⟨m + m', fun K => ?_⟩
  obtain ⟨C, hC, hk⟩ := hm K
  obtain ⟨C', hC', hk'⟩ := hm' K
  refine ⟨C + C', add_nonneg hC hC', fun a b => ?_⟩
  have w1 := Lib.Ward.wt_one (pa a)
  have p1 : (1 + enorm4 (pa a)) ^ m ≤ (1 + enorm4 (pa a)) ^ (m + m') := pow_le_pow_right₀ w1 (Nat.le_add_right _ _)
  have p2 : (1 + enorm4 (pa a)) ^ m' ≤ (1 + enorm4 (pa a)) ^ (m + m') := pow_le_pow_right₀ w1 (Nat.le_add_left _ _)
  have d0 : 0 ≤ Lib.Ward.dd (pa a) (pb b) ^ K := pow_nonneg (zero_le_one.trans (Lib.Ward.one_le_dd _ _)) _
  calc Lib.Ward.n3 (L a b + L' a b) * Lib.Ward.dd (pa a) (pb b) ^ K ≤ (Lib.Ward.n3 (L a b) + Lib.Ward.n3 (L' a b)) * Lib.Ward.dd (pa a) (pb b) ^ K :=
        mul_le_mul_of_nonneg_right (Lib.Ward.n3_add_le _ _) d0
    _ ≤ C * (1 + enorm4 (pa a)) ^ m + C' * (1 + enorm4 (pa a)) ^ m' := by rw [add_mul]; exact add_le_add (hk a b) (hk' a b)
    _ ≤ C * (1 + enorm4 (pa a)) ^ (m + m') + C' * (1 + enorm4 (pa a)) ^ (m + m') :=
        add_le_add (mul_le_mul_of_nonneg_left p1 hC) (mul_le_mul_of_nonneg_left p2 hC')
    _ = _ := by ring

theorem decL_neg {L : α → β → Lib.Ward.T3} (h : Lib.Ward.DecL pa pb L) : Lib.Ward.DecL pa pb fun a b => -L a b := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, fun K => let ⟨C, hC, hk⟩ := hm K; ⟨C, hC, fun a b => by rw [Lib.Ward.n3_neg]; exact hk a b⟩⟩

theorem decL_sub {L L' : α → β → Lib.Ward.T3} (h : Lib.Ward.DecL pa pb L) (h' : Lib.Ward.DecL pa pb L') : Lib.Ward.DecL pa pb fun a b => L a b - L' a b := by
  simpa only [sub_eq_add_neg] using decL_add h (decL_neg h')

/-- **Compact support.** A line of polynomial growth which vanishes at distances `> ρ` decays faster than every power. -/
theorem decL_of_supp {L : α → β → Lib.Ward.T3} (hL : Lib.Ward.GG (fun a => 1 + enorm4 (pa a)) (fun b => 1 + enorm4 (pb b)) L) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hs : ∀ a b, ρ < enorm4 (pa a - pb b) → L a b = 0) : Lib.Ward.DecL pa pb L := by
  obtain ⟨K, C, hC, hk⟩ := hL
  refine ⟨2 * K, fun K' => ⟨C * (1 + ρ) ^ (K + K'), by positivity, fun a b => ?_⟩⟩
  by_cases hab : ρ < enorm4 (pa a - pb b)
  · rw [hs a b hab, Lib.Ward.n3_zero, zero_mul]; have := Lib.Ward.wt_nn (pa a); positivity
  · push Not at hab
    have hd : Lib.Ward.dd (pa a) (pb b) ≤ 1 + ρ := by unfold Lib.Ward.dd; linarith
    have hw : 1 + enorm4 (pb b) ≤ (1 + enorm4 (pa a)) * (1 + ρ) :=
      (Lib.Ward.w_le_dd _ _).trans (mul_le_mul_of_nonneg_left hd (Lib.Ward.wt_nn _))
    have d1 := Lib.Ward.one_le_dd (pa a) (pb b)
    have w1 := Lib.Ward.wt_one (pa a)
    calc Lib.Ward.n3 (L a b) * Lib.Ward.dd (pa a) (pb b) ^ K' ≤ C * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pb b)) ^ K) * (1 + ρ) ^ K' :=
          mul_le_mul (hk a b) (pow_le_pow_left₀ (by linarith) hd K') (by positivity)
            (by have := Lib.Ward.wt_nn (pa a); have := Lib.Ward.wt_nn (pb b); positivity)
      _ ≤ C * ((1 + enorm4 (pa a)) ^ K * ((1 + enorm4 (pa a)) * (1 + ρ)) ^ K) * (1 + ρ) ^ K' := by
          gcongr
          · exact Lib.Ward.wt_nn _
      _ = C * (1 + ρ) ^ (K + K') * (1 + enorm4 (pa a)) ^ (2 * K) := by rw [mul_pow]; ring

end Decs

/-! ## The cutoff -/

section Cut

variable {dA : SiteData A} {dB : SiteData B} {χ : ℝ → ℝ} (hχ : IsCutoff χ) (R : ℝ)
include hχ

theorem gg_cut {L : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} (hL : Lib.Ward.GG (Lib.Ward.wS dA) (Lib.Ward.wS dB) L) :
    Lib.Ward.GG (Lib.Ward.wS dA) (Lib.Ward.wS dB) (cut dA dB (chiR χ R) L) :=
  gg_smul hL zero_le_one fun _ _ => Lib.Misc.chiR_abs hχ R _

theorem decL_cut {L : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} (hL : Lib.Ward.GG (Lib.Ward.wS dA) (Lib.Ward.wS dB) L) (hR : 0 < R) :
    Lib.Ward.DecL (fun p => dA.pos p.1) (fun q => dB.pos q.1) (cut dA dB (chiR χ R) L) :=
  decL_of_supp (gg_cut hχ R hL) (by linarith : (0 : ℝ) ≤ 2 * R) fun a b h => by
    show chiR χ R _ • _ = 0
    rw [Lib.Misc.chiR_zero hχ hR h.le, zero_smul]

end Cut

end YMFlow.M3.Proofs.Reduction
