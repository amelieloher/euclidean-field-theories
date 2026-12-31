module

public import YMFlow.M1.Proofs.Fluctuation.PartV
import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart03

/-!
# Statement 4.9(v) for a pair of kernels (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {p : BlockParams} {K K₂ : Kern}

/-- The constant of `Γ - Γ̃`. -/
def CΓd (c0 α : ℝ) : ℝ := 2 * c0⁻¹ * (2 * c0⁻¹) * (4 * Lib.SUChart.expSum (α / 2))

/-- The constant of `J - J̃`. -/
def CJd (p : BlockParams) (c0 α : ℝ) : ℝ :=
  readCard p * Lib.Resolvent.Ct p * CΓd c0 α * Real.exp (α / 2 * Lib.Resolvent.RT p)

/-- The constant of `K' - K̃'`. -/
def CPd (p : BlockParams) (c0 α : ℝ) : ℝ :=
  readCard p * Lib.Resolvent.Ct p * CJd p c0 α * Real.exp (α / 2 * Lib.Resolvent.RT p)

theorem CΓd_nonneg {c0 α : ℝ} (hc : 0 < c0) : 0 ≤ CΓd c0 α := by
  unfold CΓd; have := Lib.SUChart.expSum_nonneg (α / 2); positivity

theorem CJd_nonneg (p : BlockParams) {c0 α : ℝ} (hc : 0 < c0) : 0 ≤ CJd p c0 α := by
  unfold CJd; have := CΓd_nonneg (α := α) hc; have := Lib.Resolvent.Ct_nonneg p; positivity

theorem CPd_nonneg (p : BlockParams) {c0 α : ℝ} (hc : 0 < c0) : 0 ≤ CPd p c0 α := by
  unfold CPd; have := CJd_nonneg p (α := α) hc; have := Lib.Resolvent.Ct_nonneg p; positivity

theorem exp_mono_rate {x y d : ℝ} (hxy : x ≤ y) (hd : 0 ≤ d) :
    Real.exp (-(y * d)) ≤ Real.exp (-(x * d)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- Statement 4.9(v) for a pair of kernels with setups of the same constants. -/
theorem partV_pair (D : Setup p K) (D₂ : Setup p K₂) (hcc : D₂.c = D.c) (haa : D₂.a = D.a)
    {ν : ℝ} (hν : 0 < ν) (hW : (K - K₂).wnorm ν ≠ ⊤) {c C : ℝ}
    (hcα : c ≤ min D.a ν / 4) (hC1 : CΓd D.c (min D.a ν) ≤ C) (hC2 : CJd p D.c (min D.a ν) ≤ C)
    (hC3 : CPd p D.c (min D.a ν) * (4 * Lib.SUChart.expSum (min D.a ν / 2 / 2)) ≤ C) :
    (∀ e e', ENNReal.ofReal |K.gamma p e e' - K₂.gamma p e e'| ≤
      ENNReal.ofReal (C * Real.exp (-(c * ldist e e'))) * (K - K₂).wnorm ν) ∧
    (∀ e f, ENNReal.ofReal |K.jmap p e f - K₂.jmap p e f| ≤
      ENNReal.ofReal (C * Real.exp (-(c * pdist e.1 (coarseZ p.b f.1)))) * (K - K₂).wnorm ν) ∧
    (K.prime p - K₂.prime p).wnorm c ≤ ENNReal.ofReal C * (K - K₂).wnorm ν := by
  set α := min D.a ν
  have hα : 0 < α := lt_min D.ha hν
  set w := ((K - K₂).wnorm ν).toReal
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hWw : (K - K₂).wnorm ν = ENNReal.ofReal w := (ENNReal.ofReal_toReal hW).symm
  have hΔ : ∀ e1, Summable (fun e2 => Real.exp (ν * ldist e1 e2) * |(K₂ - K) e1 e2|) ∧
      ∑' e2, Real.exp (ν * ldist e1 e2) * |(K₂ - K) e1 e2| ≤ w := fun e1 => by
    have h := Lib.OneStep.wrow hw0 (le_of_eq hWw) e1
    have he : ∀ e2, |(K₂ - K) e1 e2| = |(K - K₂) e1 e2| := fun e2 => abs_sub_comm _ _
    simp only [he]; exact h
  have hc0 := D.hc
  -- `Γ`
  have hG : ∀ e e', |D.Γ e e' - D₂.Γ e e'| ≤ CΓd D.c α * w * Real.exp (-(α / 2 * ldist e e')) :=
    fun e e' => by
      rw [resolvent D D₂]
      have := sandwich D D₂ hα (min_le_left _ _) (haa ▸ min_le_left _ _) (min_le_right _ _) hΔ e e'
      rw [hcc, neg_mul] at this
      unfold CΓd
      convert this using 1
      ring
  have hcα2 : c ≤ α / 2 := hcα.trans (by linarith)
  have hd : ∀ d : ℕ, Real.exp (-(α / 2 * d)) ≤ Real.exp (-(c * d)) := fun d =>
    exp_mono_rate hcα2 (Nat.cast_nonneg _)
  have hCΓ := CΓd_nonneg (α := α) hc0
  have hC0' : 0 ≤ C := hCΓ.trans hC1
  refine ⟨fun e e' => ?_, fun e f => ?_, ?_⟩
  · rw [D.gamma_eq, D₂.gamma_eq, hWw, ← ENNReal.ofReal_mul (mul_nonneg hC0' (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((hG e e').trans ?_)
    calc CΓd D.c α * w * Real.exp (-(α / 2 * ldist e e')) ≤ C * w * Real.exp (-(c * ldist e e')) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC1 hw0) (hd _) (Real.exp_pos _).le
            (mul_nonneg (hCΓ.trans hC1) hw0)
      _ = _ := by ring
  · rw [D.jmap_sum, D₂.jmap_sum, ← Finset.sum_sub_distrib, hWw, ← ENNReal.ofReal_mul
      (mul_nonneg (hCΓ.trans hC1) (Real.exp_pos _).le)]
    have h := read_decay p (X := fun e e' => D.Γ e e' - D₂.Γ e e') (mul_nonneg hCΓ hw0)
      (by positivity : (0 : ℝ) ≤ α / 2) hG e f
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (∑ e' ∈ Lib.Resolvent.readSet p f, (D.Γ e e' * p.TbKern f e' - D₂.Γ e e' * p.TbKern f e')) =
      ∑ e' ∈ Lib.Resolvent.readSet p f, (D.Γ e e' - D₂.Γ e e') * p.TbKern f e' from
      Finset.sum_congr rfl fun _ _ => by ring]
    refine h.trans ?_
    have hJ := CJd_nonneg p (α := α) hc0
    calc (readCard p : ℝ) * Lib.Resolvent.Ct p * (CΓd D.c α * w) * Real.exp (α / 2 * Lib.Resolvent.RT p) *
          Real.exp (-(α / 2 * pdist e.1 (coarseZ p.b f.1))) =
          CJd p D.c α * w * Real.exp (-(α / 2 * pdist e.1 (coarseZ p.b f.1))) := by
          unfold CJd; ring
      _ ≤ C * Real.exp (-(c * pdist e.1 (coarseZ p.b f.1))) * w := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hC2 (hd _) (Real.exp_pos _).le
            (hJ.trans hC2)) hw0
  · -- the kernel `K' - K̃'`
    have hJd : ∀ e f, |K.jmap p e f - K₂.jmap p e f| ≤
        CJd p D.c α * w * Real.exp (-(α / 2 * pdist e.1 (coarseZ p.b f.1))) := fun e f => by
      rw [D.jmap_sum, D₂.jmap_sum, ← Finset.sum_sub_distrib]
      rw [show (∑ e' ∈ Lib.Resolvent.readSet p f, (D.Γ e e' * p.TbKern f e' - D₂.Γ e e' * p.TbKern f e')) =
        ∑ e' ∈ Lib.Resolvent.readSet p f, (D.Γ e e' - D₂.Γ e e') * p.TbKern f e' from
        Finset.sum_congr rfl fun _ _ => by ring]
      refine (read_decay p (X := fun e e' => D.Γ e e' - D₂.Γ e e') (mul_nonneg hCΓ hw0)
        (by positivity : (0 : ℝ) ≤ α / 2) hG e f).trans (le_of_eq ?_)
      unfold CJd; ring
    have hP : ∀ f f', |(K.prime p - K₂.prime p) f f'| ≤
        0 * (if f = f' then 1 else 0) + CPd p D.c α * w * Real.exp (-(α / 2) * ldist f f') :=
      fun f f' => by
        have e1 : (K.prime p - K₂.prime p) f f' =
            -(∑ e ∈ Lib.Resolvent.readSet p f, p.TbKern f e * (K.jmap p e f' - K₂.jmap p e f')) := by
          show K.prime p f f' - K₂.prime p f f' = _
          rw [D.prime_eq, D₂.prime_eq]
          simp only
          have hs : ∀ (Kx : Kern), (∑' e, p.TbKern f e * Kx.jmap p e f') =
              ∑ e ∈ Lib.Resolvent.readSet p f, p.TbKern f e * Kx.jmap p e f' := fun Kx => by
            rw [tsum_eq_sum]; intro e he; rw [Lib.Resolvent.TbKern_eq_zero p he, zero_mul]
          rw [hs, hs]
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [e1, abs_neg, zero_mul, zero_add]
        have hJ0 := CJd_nonneg p (α := α) hc0
        refine (read_decay' p D.hb (Y := fun e f => K.jmap p e f - K₂.jmap p e f)
          (mul_nonneg hJ0 hw0) (by positivity : (0 : ℝ) ≤ α / 2) hJd f f').trans (le_of_eq ?_)
        unfold CPd; rw [neg_mul]; ring
    have hCP := CPd_nonneg p (α := α) hc0
    have h := wnorm_of_decay (X := K.prime p - K₂.prime p) (mul_nonneg hCP hw0)
      (by positivity : (0 : ℝ) < α / 2) (by linarith : c ≤ α / 2 / 2) hP
    refine h.trans ?_
    have hC0 : 0 ≤ C := (mul_nonneg hCP (by have := Lib.SUChart.expSum_nonneg (α / 2 / 2); positivity)).trans hC3
    rw [hWw, ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [zero_add]
    calc CPd p D.c α * w * (4 * Lib.SUChart.expSum (α / 2 / 2)) =
        CPd p D.c α * (4 * Lib.SUChart.expSum (α / 2 / 2)) * w := by ring
      _ ≤ C * w := mul_le_mul_of_nonneg_right hC3 hw0

end YMFlow.M1.Fluctuation
