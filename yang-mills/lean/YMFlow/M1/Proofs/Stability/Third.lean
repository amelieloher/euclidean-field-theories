module
public import YMFlow.M1.Proofs.Stability.Kernel
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Torus.Torus08

/-!
# Stability: the third clause, `ε_i ≤ C ‖K̃_{i+1} - (K̃_i)'‖_(4)` (Statement 4.6)
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open scoped ENNReal

theorem pull_sub (σ : PointSym) (X Y : Kern) : Kern.pull σ (X - Y) = Kern.pull σ X - Kern.pull σ Y := by
  funext e e'
  simp only [Kern.pull, Pi.sub_apply]
  ring

theorem vanishesOnGrad_sub {X Y : Kern} (hX : X.VanishesOnGrad) (hY : Y.VanishesOnGrad) :
    (X - Y).VanishesOnGrad := by
  intro φ e
  have hfin : ∀ K : Kern, Summable fun e' => K e e' * gradFin φ e' := by
    intro K
    refine summable_of_ne_finset_zero (s := (gradFin φ).support) fun e' he' => ?_
    simp [Finsupp.notMem_support_iff.1 he']
  simp only [Pi.sub_apply, sub_mul]
  rw [(hfin X).tsum_sub (hfin Y), hX φ e, hY φ e, sub_zero]

theorem hasMaxwell_sub {X Y : Kern} {π : ℝ} (hX : X.HasMaxwell π) (hY : Y.HasMaxwell π) :
    (X - Y).HasMaxwell 0 := by
  obtain ⟨hX1, C1, hX2⟩ := hX
  obtain ⟨hY1, C2, hY2⟩ := hY
  refine ⟨fun i i' => ?_, C1 + C2, fun k => ?_⟩
  · refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) ((hX1 i i').add (hY1 i i'))
    simp only [Pi.sub_apply]
    exact abs_sub _ _
  · rw [Lib.Torus.symbolK_sub X Y hX1 hY1]
    have : X.symbolK k - Y.symbolK k - ((0 : ℝ) : ℂ) • symbolK0 k =
        (X.symbolK k - (π : ℂ) • symbolK0 k) - (Y.symbolK k - (π : ℂ) • symbolK0 k) := by
      simp
    rw [this]
    refine (Lib.Misc.mnorm_sub _ _).trans ?_
    have h1 := hX2 k
    have h2 := hY2 k
    nlinarith [pow_nonneg (show 0 ≤ kEuc k from Real.sqrt_nonneg _) 3]

/-- The third clause for two kernels. -/
theorem third_clause (CQ : ℝ) (hCQ : 0 < CQ)
    (hq : ∀ F : Kern, F.IsSymm → F.TransInv → F.SymInv → F.VanishesOnGrad → F.norm4 ≠ ⊤ →
      (∃ π : ℝ, F.HasMaxwell π) ∧ ∀ π : ℝ, F.HasMaxwell π → |π| ≤ CQ * F.norm4.toReal ∧
        ∀ k : Dir → ℝ, mnorm (F.symbolK k - (π : ℂ) • symbolK0 k) ≤ CQ * F.norm4.toReal * kEuc k ^ 4)
    {X Y : Kern} {ηx νx ηy νy : ℝ}
    (hX : InClass ηx νx X) (hY : InClass ηy νy Y) (hηx : 0 < ηx) (hηy : 0 < ηy)
    (hXs : X.SymInv) (hYs : Y.SymInv) (hM : ∃ π : ℝ, X.HasMaxwell π ∧ Y.HasMaxwell π) :
    (⨆ (k : Dir → ℝ) (_ : k ≠ 0),
      ENNReal.ofReal (mnorm (X.symbolK k - Y.symbolK k) / kEuc k ^ 4)) ≤
        ENNReal.ofReal CQ * (X - Y).norm4 := by
  by_cases hn : (X - Y).norm4 = ⊤
  · rw [hn, ENNReal.mul_top (by simpa using hCQ)]
    exact le_top
  obtain ⟨π, hXm, hYm⟩ := hM
  have hFm := hasMaxwell_sub hXm hYm
  have hFs : (X - Y).IsSymm := fun e e' => by simp [Pi.sub_apply, hX.isSymm e e', hY.isSymm e e']
  have hFt : (X - Y).TransInv := fun v e e' => by
    simp only [Pi.sub_apply]
    rw [hX.transInv v e e', hY.transInv v e e']
  have hFi : (X - Y).SymInv := fun σ => by rw [pull_sub, hXs σ, hYs σ]
  have hFg := vanishesOnGrad_sub (Lib.Taylor.cls_vanishesOnGrad hX hηx) (Lib.Taylor.cls_vanishesOnGrad hY hηy)
  obtain ⟨-, hb⟩ := hq _ hFs hFt hFi hFg hn
  have hb0 := (hb 0 hFm).2
  refine iSup₂_le fun k hk0 => ?_
  have hkp := Lib.Misc.kEuc_pos hk0
  have h1 := hb0 k
  rw [Lib.Torus.symbolK_sub X Y hXm.1 hYm.1] at h1
  simp only [Complex.ofReal_zero, zero_smul, sub_zero] at h1
  rw [← ENNReal.ofReal_toReal hn, ← ENNReal.ofReal_mul hCQ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  calc mnorm (X.symbolK k - Y.symbolK k) ≤ CQ * (X - Y).norm4.toReal * kEuc k ^ 4 := h1
    _ = _ := by ring

end YMFlow.M1.Stability
