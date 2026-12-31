module

public import YMFlow.M1.Proofs.Fluctuation.PartI
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.Series.Series01

/-!
# Statement 4.9(v): the differences `Γ - Γ̃`, `J - J̃`, `K' - K̃'` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem kmul_sub_right {ι κ μ : Type} {X : ι → κ → ℝ} {Y Y' : κ → μ → ℝ} {S y y' : ℝ}
    (hX : Lib.Misc.RowB X S) (hy : 0 ≤ y) (hy' : 0 ≤ y') (hY : ∀ j k, |Y j k| ≤ y)
    (hY' : ∀ j k, |Y' j k| ≤ y') (i : ι) (k : μ) :
    kmul X Y i k - kmul X Y' i k = kmul X (Y - Y') i k := by
  unfold kmul
  rw [← Summable.tsum_sub (Lib.Misc.kact_bound hX hy (fun j => hY j k) i).1.of_abs
    (Lib.Misc.kact_bound hX hy' (fun j => hY' j k) i).1.of_abs]
  exact tsum_congr fun j => by simp only [Pi.sub_apply]; ring

/-- A bound `B e^{-α|e-e'|}` on `X` gives a bound on `Σ_{e' ∈ readSet f} X(e,e') T̄(f,e')`. -/
theorem read_decay (p : BlockParams) {X : Kern} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hX : ∀ e e', |X e e'| ≤ B * Real.exp (-(α * ldist e e'))) (e f : Link ℤ) :
    |∑ e' ∈ Lib.Resolvent.readSet p f, X e e' * p.TbKern f e'| ≤
      readCard p * Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) *
        Real.exp (-(α * pdist e.1 (coarseZ p.b f.1))) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hct := Lib.Resolvent.Ct_nonneg p
  have hpt : ∀ e' ∈ Lib.Resolvent.readSet p f, |X e e' * p.TbKern f e'| ≤
      Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * pdist e.1 (coarseZ p.b f.1))) :=
    fun e' he' => by
      rw [abs_mul]
      have h3 : pdist e.1 (coarseZ p.b f.1) ≤ ldist e e' + Lib.Resolvent.RT p :=
        (pdist_triangle _ _ _).trans (add_le_add le_rfl (Lib.Resolvent.readSet_dist p he'))
      have h4 := Setup.exp_shift hα h3
      calc |X e e'| * |p.TbKern f e'| ≤ (B * Real.exp (-(α * ldist e e'))) * Lib.Resolvent.Ct p :=
            mul_le_mul (hX e e') (Lib.Resolvent.abs_TbKern_le p f e') (abs_nonneg _) (by positivity)
        _ ≤ (B * (Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * pdist e.1 (coarseZ p.b f.1))))) * Lib.Resolvent.Ct p := by
            gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((Lib.Resolvent.readSet p f).card : ℝ) ≤ readCard p := by exact_mod_cast card_readSet_le p f
  have h0 : 0 ≤ Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * pdist e.1 (coarseZ p.b f.1))) := by
    positivity
  calc ((Lib.Resolvent.readSet p f).card : ℝ) * (Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) *
        Real.exp (-(α * pdist e.1 (coarseZ p.b f.1)))) ≤ readCard p * (Lib.Resolvent.Ct p * B *
        Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * pdist e.1 (coarseZ p.b f.1)))) :=
        mul_le_mul_of_nonneg_right this h0
    _ = _ := by ring

/-- A bound `B e^{-α|e - b f|}` on `Y(e,f)` gives a bound on `Σ_{e ∈ readSet f} T̄(f,e) Y(e,f')`. -/
theorem read_decay' (p : BlockParams) (hb : 1 ≤ p.b) {Y : Kern} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hY : ∀ e f, |Y e f| ≤ B * Real.exp (-(α * pdist e.1 (coarseZ p.b f.1)))) (f f' : Link ℤ) :
    |∑ e ∈ Lib.Resolvent.readSet p f, p.TbKern f e * Y e f'| ≤
      readCard p * Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * ldist f f')) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hct := Lib.Resolvent.Ct_nonneg p
  have hpt : ∀ e ∈ Lib.Resolvent.readSet p f, |p.TbKern f e * Y e f'| ≤
      Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * ldist f f')) := fun e he => by
    rw [abs_mul]
    have h1 := Lib.LatticeSym.pdist_le_coarse hb f.1 f'.1
    have h2 : pdist (coarseZ p.b f.1) (coarseZ p.b f'.1) ≤ pdist e.1 (coarseZ p.b f'.1) + Lib.Resolvent.RT p := by
      refine (pdist_triangle _ e.1 _).trans ?_
      rw [Lib.LatticeSym.pdist_comm' (coarseZ p.b f.1) e.1, add_comm]
      exact add_le_add le_rfl (Lib.Resolvent.readSet_dist p he)
    have h4 := Setup.exp_shift hα (h1.trans h2)
    calc |p.TbKern f e| * |Y e f'| ≤ Lib.Resolvent.Ct p * (B * Real.exp (-(α * pdist e.1 (coarseZ p.b f'.1)))) :=
          mul_le_mul (Lib.Resolvent.abs_TbKern_le p f e) (hY e f') (abs_nonneg _) hct
      _ ≤ Lib.Resolvent.Ct p * (B * (Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * ldist f f')))) := by
          gcongr; exact h4
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((Lib.Resolvent.readSet p f).card : ℝ) ≤ readCard p := by exact_mod_cast card_readSet_le p f
  have h0 : 0 ≤ Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * ldist f f')) := by positivity
  calc ((Lib.Resolvent.readSet p f).card : ℝ) * (Lib.Resolvent.Ct p * B * Real.exp (α * Lib.Resolvent.RT p) *
        Real.exp (-(α * ldist f f'))) ≤ readCard p * (Lib.Resolvent.Ct p * B *
        Real.exp (α * Lib.Resolvent.RT p) * Real.exp (-(α * ldist f f'))) := mul_le_mul_of_nonneg_right this h0
    _ = _ := by ring

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

/-- The bound `|Γ| ≤ 2c⁻¹`. -/
theorem Γ_bdd (e e' : Link ℤ) : |D.Γ e e'| ≤ 2 * D.c⁻¹ := by
  refine (D.Γdecay e e').trans ?_
  have := D.hc
  have h : Real.exp (-(D.a * ldist e e')) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := D.ha; have : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
    nlinarith
  calc 2 * D.c⁻¹ * Real.exp (-(D.a * ldist e e')) ≤ 2 * D.c⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * D.c⁻¹ := mul_one _

/-- `ΓM = 1` on the free links. -/
theorem ΓM_row (e e'' : Link ℤ) (he : ¬ inTree p.b e) (he'' : ¬ inTree p.b e'') :
    kmul D.Γ (Mker p K) e e'' = if e = e'' then 1 else 0 := by
  have h := D.MΓ e'' e he'' he
  unfold kmul
  rw [show (∑' e', D.Γ e e' * Mker p K e' e'') = ∑' e', Mker p K e'' e' * D.Γ e' e from
    tsum_congr fun e' => by rw [D.Γsymm, M_symm p D.Ksymm, mul_comm], h]
  by_cases h' : e = e''
  · subst h'; simp
  · rw [if_neg (Ne.symm h'), if_neg h']

end Setup

/-- The resolvent identity `Γ - Γ̃ = Γ(K̃ - K)Γ̃`. -/
theorem resolvent {p : BlockParams} {K K₂ : Kern} (D : Setup p K) (D₂ : Setup p K₂) (e e'' : Link ℤ) :
    D.Γ e e'' - D₂.Γ e e'' = kmul D.Γ (kmul (K₂ - K) D₂.Γ) e e'' := by
  by_cases h : inTree p.b e ∨ inTree p.b e''
  · rw [D.Γtree e e'' h, D₂.Γtree e e'' h, sub_zero]
    rcases h with h | h
    · unfold kmul
      exact ((tsum_congr fun e1 => by rw [D.Γtree e e1 (Or.inl h), zero_mul]).trans tsum_zero).symm
    · unfold kmul
      refine ((tsum_congr fun e1 => ?_).trans tsum_zero).symm
      rw [(tsum_congr fun e2 => by rw [D₂.Γtree e2 e'' (Or.inr h), mul_zero]).trans tsum_zero,
        mul_zero]
  · simp only [not_or] at h
    obtain ⟨he, he''⟩ := h
    have hG := D₂.Γ_bdd
    have hG0 : (0 : ℝ) ≤ 2 * D₂.c⁻¹ := by have := D₂.hc; positivity
    -- `Γ M₂ Γ₂ = Γ`
    have h1 : kmul D.Γ (kmul (Mker p K₂) D₂.Γ) e e'' = D.Γ e e'' := by
      unfold kmul
      rw [tsum_eq_single e'']
      · rw [show (∑' j, Mker p K₂ e'' j * D₂.Γ j e'') = 1 by
          have := D₂.MΓ e'' e'' he'' he''; rwa [if_pos rfl] at this, mul_one]
      · intro e1 h1
        by_cases ht : inTree p.b e1
        · rw [D.Γtree e e1 (Or.inr ht), zero_mul]
        · have := D₂.MΓ e1 e'' ht he''; rw [if_neg h1] at this; rw [this, mul_zero]
    -- `Γ M Γ₂ = Γ₂`
    have h2 : kmul D.Γ (kmul (Mker p K) D₂.Γ) e e'' = D₂.Γ e e'' := by
      rw [← kmul_assoc D.Γrow D.Mrow hG0 hG]
      unfold kmul
      rw [tsum_eq_single e]
      · have := D.ΓM_row e e he he; unfold kmul at this; rw [this, if_pos rfl, one_mul]
      · intro e2 h2
        by_cases ht : inTree p.b e2
        · rw [D₂.Γtree e2 e'' (Or.inl ht), mul_zero]
        · have := D.ΓM_row e e2 he ht; unfold kmul at this; rw [this, if_neg (Ne.symm h2), zero_mul]
    have hMb : ∀ (X : Kern) (S : ℝ), 0 ≤ S → Lib.Misc.RowB X S → ∀ j k, |kmul X D₂.Γ j k| ≤ S * (2 * D₂.c⁻¹) :=
      fun X S hS hX j k => by
        have := (Lib.Misc.kact_bound hX hG0 (fun j' => hG j' k) j).2; exact this
    rw [← h1, ← h2, kmul_sub_right D.Γrow (mul_nonneg D₂.SM_nonneg hG0) (mul_nonneg D.SM_nonneg hG0)
      (hMb _ _ D₂.SM_nonneg D₂.Mrow) (hMb _ _ D.SM_nonneg D.Mrow)]
    unfold kmul
    refine tsum_congr fun e1 => ?_
    congr 1
    simp only [Pi.sub_apply]
    rw [← Summable.tsum_sub (Lib.Misc.kact_bound D₂.Mrow hG0 (fun j => hG j e'') e1).1.of_abs
      (Lib.Misc.kact_bound D.Mrow hG0 (fun j => hG j e'') e1).1.of_abs]
    refine tsum_congr fun e2 => ?_
    rw [Mker_eq, Mker_eq]
    simp only [Pi.add_apply]
    ring

/-- The weighted norm of a difference. -/
theorem wnorm_sub_le (K K₂ : Kern) (ν : ℝ) : (K - K₂).wnorm ν ≤ K.wnorm ν + K₂.wnorm ν := by
  unfold Kern.wnorm
  refine iSup_le fun e => max_le ?_ ?_
  · calc ∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖(K - K₂) e e'‖₊ : ℝ≥0∞) ≤
        ∑' e', (ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞) +
          ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K₂ e e'‖₊ : ℝ≥0∞)) :=
          ENNReal.tsum_le_tsum fun e' => by
            rw [← mul_add]; gcongr
            exact_mod_cast nnnorm_sub_le (K e e') (K₂ e e')
      _ = _ := ENNReal.tsum_add
      _ ≤ _ := add_le_add ((le_max_left _ _).trans (le_iSup (fun e => max
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))) e))
          ((le_max_left _ _).trans (le_iSup (fun e => max
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K₂ e e'‖₊ : ℝ≥0∞))
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K₂ e' e‖₊ : ℝ≥0∞))) e))
  · calc ∑' e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖(K - K₂) e' e‖₊ : ℝ≥0∞) ≤
        ∑' e', (ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞) +
          ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K₂ e' e‖₊ : ℝ≥0∞)) :=
          ENNReal.tsum_le_tsum fun e' => by
            rw [← mul_add]; gcongr
            exact_mod_cast nnnorm_sub_le (K e' e) (K₂ e' e)
      _ = _ := ENNReal.tsum_add
      _ ≤ _ := add_le_add ((le_max_right _ _).trans (le_iSup (fun e => max
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))) e))
          ((le_max_right _ _).trans (le_iSup (fun e => max
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K₂ e e'‖₊ : ℝ≥0∞))
          (∑' e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K₂ e' e‖₊ : ℝ≥0∞))) e))

/-- The sandwich bound `|Γ Δ Γ̃| ≤ C w e^{-α|e-e''|/2}`. -/
theorem sandwich {p : BlockParams} {K K₂ : Kern} (D : Setup p K) (D₂ : Setup p K₂) {Δ : Kern}
    {ν α w : ℝ} (hα : 0 < α) (hαa : α ≤ D.a) (hαa₂ : α ≤ D₂.a) (hαν : α ≤ ν)
    (hΔ : ∀ e1, Summable (fun e2 => Real.exp (ν * ldist e1 e2) * |Δ e1 e2|) ∧
      ∑' e2, Real.exp (ν * ldist e1 e2) * |Δ e1 e2| ≤ w) (e e'' : Link ℤ) :
    |kmul D.Γ (kmul Δ D₂.Γ) e e''| ≤
      2 * D.c⁻¹ * (2 * D₂.c⁻¹) * w * (4 * Lib.SUChart.expSum (α / 2)) * Real.exp (-(α / 2) * ldist e e'') := by
  set G := 2 * D.c⁻¹
  set G₂ := 2 * D₂.c⁻¹
  have hG : 0 ≤ G := by have := D.hc; positivity
  have hG₂ : 0 ≤ G₂ := by have := D₂.hc; positivity
  have hw : 0 ≤ w := (tsum_nonneg fun _ => by positivity).trans (hΔ e).2
  -- the inner sums
  have hin : ∀ e1, Summable (fun e2 => |Δ e1 e2 * D₂.Γ e2 e''|) ∧
      |kmul Δ D₂.Γ e1 e''| ≤ G₂ * w * Real.exp (-α * ldist e1 e'') := fun e1 => by
    have hpt : ∀ e2, |Δ e1 e2 * D₂.Γ e2 e''| ≤
        G₂ * Real.exp (-α * ldist e1 e'') * (Real.exp (ν * ldist e1 e2) * |Δ e1 e2|) := fun e2 => by
      rw [abs_mul, mul_comm |Δ e1 e2|]
      have h1 := D₂.Γdecay e2 e''
      have hd : (ldist e1 e'' : ℝ) ≤ ldist e1 e2 + ldist e2 e'' := by
        exact_mod_cast Lib.Misc.ldist_triangle e1 e2 e''
      have hd0 : (0 : ℝ) ≤ ldist e1 e2 := Nat.cast_nonneg _
      have hd1 : (0 : ℝ) ≤ ldist e2 e'' := Nat.cast_nonneg _
      have h2 : Real.exp (-(D₂.a * ldist e2 e'')) ≤
          Real.exp (-α * ldist e1 e'') * Real.exp (ν * ldist e1 e2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
      calc |D₂.Γ e2 e''| * |Δ e1 e2| ≤ G₂ * Real.exp (-(D₂.a * ldist e2 e'')) * |Δ e1 e2| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ G₂ * (Real.exp (-α * ldist e1 e'') * Real.exp (ν * ldist e1 e2)) * |Δ e1 e2| := by
            gcongr
        _ = _ := by ring
    have hs := (hΔ e1).1.mul_left (G₂ * Real.exp (-α * ldist e1 e''))
    have hs1 : Summable (fun e2 => |Δ e1 e2 * D₂.Γ e2 e''|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs
    refine ⟨hs1, ?_⟩
    unfold kmul
    refine (Lib.Series.abs_tsum_le hs1).trans ((Summable.tsum_le_tsum hpt hs1 hs).trans ?_)
    rw [tsum_mul_left]
    calc G₂ * Real.exp (-α * ldist e1 e'') * ∑' e2, Real.exp (ν * ldist e1 e2) * |Δ e1 e2| ≤
        G₂ * Real.exp (-α * ldist e1 e'') * w := mul_le_mul_of_nonneg_left (hΔ e1).2 (by positivity)
      _ = _ := by ring
  obtain ⟨hcs, hcv⟩ := conv_exp α hα e e''
  have hpt : ∀ e1, |D.Γ e e1 * kmul Δ D₂.Γ e1 e''| ≤ G * (G₂ * w) *
      (Real.exp (-α * ldist e e1) * Real.exp (-α * ldist e1 e'')) := fun e1 => by
    rw [abs_mul]
    have h1 : |D.Γ e e1| ≤ G * Real.exp (-α * ldist e e1) := by
      refine (D.Γdecay e e1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hG)
      have : (0 : ℝ) ≤ ldist e e1 := Nat.cast_nonneg _
      nlinarith
    calc |D.Γ e e1| * |kmul Δ D₂.Γ e1 e''| ≤ (G * Real.exp (-α * ldist e e1)) *
          (G₂ * w * Real.exp (-α * ldist e1 e'')) :=
          mul_le_mul h1 (hin e1).2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hs2 := hcs.mul_left (G * (G₂ * w))
  have hs1 : Summable (fun e1 => |D.Γ e e1 * kmul Δ D₂.Γ e1 e''|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs2
  unfold kmul
  refine (Lib.Series.abs_tsum_le ?_).trans ?_
  · exact hs1
  refine (Summable.tsum_le_tsum hpt hs1 hs2).trans ?_
  rw [tsum_mul_left]
  calc G * (G₂ * w) * ∑' e1, Real.exp (-α * ldist e e1) * Real.exp (-α * ldist e1 e'') ≤
      G * (G₂ * w) * (4 * Lib.SUChart.expSum (α / 2) * Real.exp (-(α / 2) * ldist e e'')) :=
      mul_le_mul_of_nonneg_left hcv (by positivity)
    _ = _ := by ring

end YMFlow.M1.Fluctuation
