module

public import YMFlow.M2.Proofs.PertConv.Graph
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep02

/-!
# x.pertconv, helper: l.graphs (i)-(ii) for `Ḡ'_m` (08:354-358)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

theorem kern_diff_le {m d : ℕ} {νK CK ν : ℝ} (hν : ν ≤ νK)
    (h : (Kseq K.params (m + d) - Kseq K.params m).wnorm νK ≤ ENNReal.ofReal (CK * ((K.b : ℝ)⁻¹) ^ m)) :
    (Kseq K.params (m + d) - Kseq K.params m).wnorm ν ≤
      ENNReal.ofReal (CK * Real.exp (-(Real.log K.params.b * m))) := by
  refine ((@Lib.OneStep.wnorm_mono _ _ _ hν)).trans (h.trans (le_of_eq ?_))
  have hb1 : (0 : ℝ) < K.params.b := by linarith [one_lt_b K]
  rw [← inv_pow_eq_exp hb1]
  rfl

/-- **`Ḡ'_m` converges.** -/
theorem gbar_prime {h l : ℕ} (hl : 2 ≤ l) (hw1 : 1 ≤ l + 2 * h - 2) (hq : l + 2 * h ≤ 2 * S.q + 3)
    (Gb : ℕ → (l : ℕ) → Form N l) {ν : ℝ} (hν : 0 < ν) (hGb : ConvF ν fun m => Gb m l)
    (hGbp : ∀ m, (Gb m l).IsSymm ∧ (Gb m l).TransInv)
    (hIH : ∀ h' l', h' ≤ S.q → 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 →
      (l' + 2 * h' - 2 < l + 2 * h - 2 ∨ (l' + 2 * h' - 2 = l + 2 * h - 2 ∧ l < l')) →
        ConvF ν fun m => S.G m h' l') :
    ∃ ν', 0 < ν' ∧ ConvF ν' fun m => GprimeZ K S.H S.q (Kseq K.params m) (S.Gin h l Gb m) h l := by
  set w := l + 2 * h - 2
  obtain ⟨C1, c1, hC1, hc1, hg⟩ := common_goodF (pairs S.q w) (d := fun x => x.2)
    (fun x m => S.Gin h l Gb m x.1 x.2) fun x hx => by
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      exact S.gin_conv hl Gb hGb hIH x.1 x.2 (by omega) hx.2.1 hx.2.2.1 hx.2.2.2
  have hg' : ∀ h' l', h' ≤ S.q → 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ w →
      GoodF ν C1 c1 fun m => S.Gin h l Gb m h' l' := fun h' l' a b c d =>
    hg (h', l') (mem_pairs (by omega) a b c d)
  obtain ⟨-, -, cK, νK, CK, hcK, hcK1, hνK, hCK, hm, -⟩ := S.hKm
  set ν1 := min ν νK
  have hν1 : 0 < ν1 := lt_min hν hνK
  set η := min cK (C1 + 1)⁻¹
  have hη : 0 < η := lt_min hcK (inv_pos.2 (by linarith))
  have hη1 : η ≤ 1 := (min_le_left _ _).trans hcK1
  have hηC : C1 ≤ η⁻¹ := by
    have : (C1 + 1)⁻¹⁻¹ ≤ η⁻¹ := inv_anti₀ hη (min_le_right _ _)
    rw [inv_inv] at this
    linarith
  have hcl : ∀ m, InClass η ν1 (Kseq K.params m) := fun m =>
    Lib.Misc.inClass_mono ((hm m 0).1.2.1) (min_le_left _ _) hη (min_le_right _ _)
  have hin : ∀ m, GraphsInput S.q w η ν1 (S.Gin h l Gb m) := fun m h' hh' l' h2 h1 hw' =>
    ⟨(S.gin_props Gb hGbp m h' l').1, (S.gin_props Gb hGbp m h' l').2,
      (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)).trans (((hg' h' l' hh' h2 h1 hw').2.1 m).trans
        (ENNReal.ofReal_le_ofReal hηC))⟩
  obtain ⟨ν', CB, hν', hB⟩ := S.hGB.2 w η ν1 hη hη1 hν1
  set CB' := max CB 0
  set cc := min c1 (Real.log K.params.b)
  have hcc : 0 < cc := lt_min hc1 (log_b_pos K)
  set D := max C1 CK
  refine ⟨ν', hν', max CB' (CB' * D), cc, hcc, le_max_of_le_left (le_max_right _ _), fun m => ?_,
    fun m n hmn => ?_⟩
  · exact ((hB.1 S.H S.q _ _ (hcl m) (hin m)).2 h l (by omega) hw1 le_rfl).trans
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _)))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    set δ := ENNReal.ofReal (D * Real.exp (-(cc * m)))
    have hK : (Kseq K.params (m + d) - Kseq K.params m).wnorm ν1 ≤ δ :=
      (kern_diff_le (K := K) (min_le_right _ _) (hm m d).2.2).trans (ENNReal.ofReal_le_ofReal
        (mul_exp_mono hCK.le (le_max_right _ _) (min_le_right _ _) m))
    have hG : ∀ h' ≤ S.q, ∀ l', 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ w →
        (S.Gin h l Gb (m + d) h' l' - S.Gin h l Gb m h' l').wnorm ν1 ≤ δ := fun h' hh' l' h2 h1 hw' =>
      (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)).trans (((hg' h' l' hh' h2 h1 hw').2.2 m (m + d) hmn).trans
        (ENNReal.ofReal_le_ofReal (mul_exp_mono hC1 (le_max_left _ _) (min_le_left _ _) m)))
    refine (hB.2 S.H S.q _ _ _ _ (hcl (m + d)) (hcl m) (hin (m + d)) (hin m) h l (by omega) hw1 le_rfl
      δ hK hG).trans ?_
    have hD : 0 ≤ D := le_max_of_le_right hCK.le
    calc ENNReal.ofReal CB * δ ≤ ENNReal.ofReal CB' * δ := by
          gcongr; exact le_max_left _ _
      _ = ENNReal.ofReal (CB' * D * Real.exp (-(cc * m))) := by
          rw [← ENNReal.ofReal_mul (le_max_right _ _), mul_assoc]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.exp_pos _).le)

end Setup

end YMFlow.M2.Proofs.PertConv
