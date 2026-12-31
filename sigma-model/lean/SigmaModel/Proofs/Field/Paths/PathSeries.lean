module

public import SigmaModel.Proofs.Field.Paths.ProfilePaths
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Almost sure path convergence and the uniform second moment (L8293–L8295). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.FieldPaths

theorem path_limit_of_summable_differences {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] (P : Measure Ω) (X : ℕ → Ω → H)
    {a : ℝ} (ha : 0 ≤ a) (h₀ : eLpNorm (X 0) 2 P ≤ ENNReal.ofReal a)
    (b : ℕ → ℝ) (hb : ∀ l, 0 ≤ b l) (hbs : Summable b)
    (hd : ∀ l, eLpNorm (fun o => X (l + 1) o - X l o) 2 P ≤ ENNReal.ofReal (b l)) :
    ∃ Y : Ω → H, AEStronglyMeasurable Y P ∧
      (∀ᵐ o ∂P, Tendsto (fun l => X l o) atTop (𝓝 (Y o))) ∧
      (∫⁻ o, ‖Y o‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal ((a + ∑' l, b l) ^ 2) := by
  let D := fun l o => X (l + 1) o - X l o
  have hM (l : ℕ) : MemLp (D l) 2 P :=
    memLp_iff.2 ((hd l).trans_lt ENNReal.ofReal_lt_top)
  have hinit : MemLp (X 0) 2 P :=
    memLp_iff.2 (h₀.trans_lt ENNReal.ofReal_lt_top)
  let Z := fun l => (hM l).toLp (D l)
  let z₀ := hinit.toLp (X 0)
  let z := z₀ + ∑' l, Z l
  have hZ (l : ℕ) : ‖Z l‖ ≤ b l := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd l)).trans_eq
      (ENNReal.toReal_ofReal (hb l))
  have hzs : ∑' l, ‖Z l‖ₑ ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' l, b l)) ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg hb hbs]
    exact ENNReal.tsum_le_tsum fun l => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hZ l)
  have hz₀ : ‖z₀‖ ≤ a := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₀).trans_eq (ENNReal.toReal_ofReal ha)
  have hzn : ‖z‖ ≤ a + ∑' l, b l :=
    (norm_add_le _ _).trans (add_le_add hz₀
      ((norm_tsum_le_tsum_norm (tsum_enorm_ne_top_iff_summable_norm.1 hzs)).trans
        ((tsum_enorm_ne_top_iff_summable_norm.1 hzs).tsum_le_tsum hZ hbs)))
  refine ⟨z, Lp.aestronglyMeasurable z, ?_, ?_⟩
  · have hcoe : ∀ᵐ o ∂P, ∀ l, Z l o = D l o := ae_all_iff.mpr fun l => (hM l).coeFn_toLp
    filter_upwards [Lp.coeFn_add z₀ (∑' l, Z l), hinit.coeFn_toLp,
      Lp.hasSum_coeFn_tsum hzs, hcoe] with o ho hzero hsum hD
    have ht := hsum.tendsto_sum_nat
    rw [show z o = X 0 o + (∑' l, Z l) o from ho.trans (congrArg
      (fun v => v + (∑' l, Z l) o) hzero)]
    have htel (k : ℕ) : X k o = X 0 o + ∑ l ∈ Finset.range k, Z l o := by
      simp_rw [hD, D]
      induction k with
      | zero => simp
      | succ k hk =>
        rw [Finset.sum_range_succ, ← add_assoc, ← hk]
        abel
    rw [funext htel]
    exact tendsto_const_nhds.add ht
  · have hsum : 0 ≤ a + ∑' l, b l := add_nonneg ha (tsum_nonneg hb)
    have h := moment_eq_eLpNorm_pow P (⇑z) (by norm_num : (0 : ℝ) < 2)
      (Lp.aestronglyMeasurable z)
    simp only [ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat, ← Lp.enorm_def] at h
    rw [h, ← ofReal_norm, ENNReal.ofReal_pow hsum]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hzn) _

end SigmaModel.FieldPaths
