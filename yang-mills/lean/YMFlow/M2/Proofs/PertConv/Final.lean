module

public import YMFlow.M2.Proofs.PertConv.Pair

/-!
# x.pertconv, helper: common constants and the limits (08:344-347)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- The pairs of the claim. -/
def range2 (q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (q + 2) ×ˢ Finset.range (2 * q + 4)).filter fun x => 1 ≤ x.2 ∧ x.2 + 2 * x.1 ≤ 2 * q + 3

theorem mem_range2 {q h l : ℕ} (h1 : 1 ≤ l) (hq : l + 2 * h ≤ 2 * q + 3) : (h, l) ∈ range2 q := by
  simp only [range2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem final :
    ∃ c' ν C : ℝ, 0 < c' ∧ 0 < ν ∧
      (∀ h l : ℕ, 1 ≤ l → l + 2 * h ≤ 2 * S.q + 3 → ∃ Ginf : Form N l, ∀ m : ℕ,
        Form.wnorm ν (actionForms (S.W m) h l) ≤ ENNReal.ofReal C ∧
          Form.wnorm ν (actionForms (S.W m) h l - Ginf) ≤ ENNReal.ofReal (C * Real.exp (-(c' * m)))) ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ S.q → ∃ ainf : ℝ, ∀ m : ℕ, |S.a m h - ainf| ≤ C * Real.exp (-(c' * m)) := by
  obtain ⟨ν, hν, hc⟩ := common_rate (range2 S.q) (d := fun x => x.2) (fun x m => S.G m x.1 x.2)
    fun x hx => by
      simp only [range2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      exact S.all_pairs _ x.1 x.2 hx.2.1 hx.2.2 rfl
  have hc' : ∀ h l, 1 ≤ l → l + 2 * h ≤ 2 * S.q + 3 → ConvF ν fun m => S.G m h l :=
    fun h l a b => hc (h, l) (mem_range2 a b)
  obtain ⟨C1, c1, hC1, hc1, hg⟩ := common_goodF (range2 S.q) (d := fun x => x.2)
    (fun x m => S.G m x.1 x.2) hc
  obtain ⟨C2, c2, hC2, hc2, ha⟩ := common_goodR (Finset.Icc 1 S.q) (fun h m => S.a m h)
    fun h hh => by
      rw [Finset.mem_Icc] at hh
      exact S.a_conv hh.1 (by omega) hν (fun h' l' a b => hc' h' l' (by omega) (by omega))
        (fun h' l' a b => hc' h' l' (by omega) (by omega))
  refine ⟨min c1 c2, ν, max C1 C2, lt_min hc1 hc2, hν, fun h l hl hq => ?_, fun h h1 hq => ?_⟩
  · have hG := hg (h, l) (mem_range2 hl hq)
    refine ⟨limF fun m => S.G m h l, fun m => ⟨(hG.2.1 m).trans (ENNReal.ofReal_le_ofReal
      (le_max_left _ _)), (hG.limit (by omega) hc1 m).trans (ENNReal.ofReal_le_ofReal
      (mul_exp_mono hC1 (le_max_left _ _) (min_le_left _ _) m))⟩⟩
  · obtain ⟨xinf, hx⟩ := (ha h (Finset.mem_Icc.2 ⟨h1, hq⟩)).limit hc2
    exact ⟨xinf, fun m => (hx m).trans (mul_exp_mono hC2 (le_max_right _ _) (min_le_right _ _) m)⟩

end Setup

end YMFlow.M2.Proofs.PertConv
