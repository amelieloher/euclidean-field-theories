module

public import Phi44Eps.Defs.S19.Block
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Statements.P1a.LateCoupling

/-!
# A good torus at a late length

Paper `paper/phi44eps.tex`, line 8199. `LateFacts` collects what the bounds in a block use of Theorem A (e.thm.A, e.thm.Alate) and of the good tori (e.vol.zero, e.vol.zero4, e.vol.row) at one
late length, with constants that are chosen before `δ`, `g_w` and `R_*`. `forUpperConstants_of_late` puts them into the order of the constants of Section 19.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.BlockLate

open GoodBounds

/-- The facts at a late length `ℓ` up to which the torus is good, with the constants `C` and `c`. -/
structure LateFacts (C c ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (N : ℕ) [NeZero N] (ℓ : ℝ) : Prop where
  one_le : 1 ≤ ℓ
  coupling_pos : 0 < runningCoupling ε g (criticalMass ε g) ℓ
  coupling_le : runningCoupling ε g (criticalMass ε g) ℓ ≤ 2 * Real.pi ^ 2 / 9 * ε + C * ε ^ 2
  mass_pos : 0 < cutMass ε ℓ
  mass_mul_le : cutMass ε ℓ * ℓ ^ alphaExp ε ≤ C
  critical_lower : 1 ≤ cutMass ε ℓ * cutChi ε g (criticalMass ε g) ℓ
  critical_upper : cutMass ε ℓ * cutChi ε g (criticalMass ε g) ℓ ≤ 1 + C * runningCoupling ε g (criticalMass ε g) ℓ
  chi_sub : |∑ x : TorusSite N, twoPoint (torusCutLaw N ε g lam ℓ 0) x - cutChi ε g (criticalMass ε g) ℓ| ≤ runningCoupling ε g (criticalMass ε g) ℓ ^ 2 * ℓ ^ alphaExp ε
  chi_lower : ℓ ^ alphaExp ε ≤ C * ∑ x : TorusSite N, twoPoint (torusCutLaw N ε g lam ℓ 0) x
  row : ∑ x : TorusSite N, Real.exp (c * torusNorm x / ℓ) * twoPoint (torusCutLaw N ε g lam ℓ 0) x ≤ C * ℓ ^ alphaExp ε
  cumulant_le : ∑ x : Fin 3 → TorusSite N, signedCumulant (torusCutLaw N ε g lam ℓ 0) ![0, x 0, x 1, x 2] ≤
    6 * runningCoupling ε g (criticalMass ε g) ℓ * cutChi ε g (criticalMass ε g) ℓ ^ 4 * ℓ ^ (-ε) + runningCoupling ε g (criticalMass ε g) ℓ ^ 2 * ℓ ^ (3 + 2 * alphaExp ε)

variable {K : GoodTorusConstants} {Rstar ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {N : ℕ} [NeZero N] {ℓ : ℝ}

/-- The families `(0, x₂, x₃, x₄)`. -/
private def pinEquiv (X : Type) [Zero X] : (Fin 3 → X) ≃ PinnedFamily X 4 where
  toFun x := ⟨![0, x 0, x 1, x 2], fun i hi => by obtain rfl : i = 0 := Fin.ext hi; rfl⟩
  invFun y := ![y.1 1, y.1 2, y.1 3]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (y.2 0 rfl).symm
    all_goals rfl

/-- (e.vol.zero4) and the definition of `g_r`. -/
private theorem cumulant_sum_le (hG : IsGoodUpTo K Rstar ε g lam N ℓ) (hℓ : 0 < ℓ) (hX : 0 < cutChi ε g (criticalMass ε g) ℓ)
    (hs : Summable fun x : PinnedFamily Site 4 => signedCumulant (criticalCutLaw ε g ℓ 0) x.1) :
    ∑ x : Fin 3 → TorusSite N, signedCumulant (torusCutLaw N ε g lam ℓ 0) ![0, x 0, x 1, x 2] ≤
      6 * runningCoupling ε g (criticalMass ε g) ℓ * cutChi ε g (criticalMass ε g) ℓ ^ 4 * ℓ ^ (-ε) + runningCoupling ε g (criticalMass ε g) ℓ ^ 2 * ℓ ^ (3 + 2 * alphaExp ε) := by
  obtain ⟨i1, b1⟩ := hG.fourthCumulant ℓ ⟨hG.Rstar_le, le_rfl⟩
  have H := abs_sum_sub_tsum_le (ρ := (repFamily : PinnedFamily (TorusSite N) 4 → PinnedFamily Site 4)) (F := fun x => signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal ℓ) 0) x.1)
    repFamily_injective (fun x hx => ?_)
    (fun x => Real.one_le_exp (div_nonneg (mul_nonneg K.c_pos.le Metric.diam_nonneg) hℓ.le)) hs.hasSum i1 b1
  · simp only [signedCumulant_rep, ObsLaws.cutLawTop_ofReal hℓ] at H
    have e1 : ∑ x : Fin 3 → TorusSite N, signedCumulant (torusCutLaw N ε g lam ℓ 0) ![0, x 0, x 1, x 2] = ∑ x : PinnedFamily (TorusSite N) 4, signedCumulant (torusCutLaw N ε g lam ℓ 0) x.1 :=
      (pinEquiv (TorusSite N)).sum_comp fun x => signedCumulant (torusCutLaw N ε g lam ℓ 0) x.1
    have e2 : ∑' x : PinnedFamily Site 4, signedCumulant (criticalCutLaw ε g ℓ 0) x.1 = 6 * runningCoupling ε g (criticalMass ε g) ℓ * cutChi ε g (criticalMass ε g) ℓ ^ 4 * ℓ ^ (-ε) := by
      have h1 := FlowRunning.coupling_eq ε g (criticalMass ε g) ℓ
      have h2 : FlowRunning.cumulantSum ε g (criticalMass ε g) 2 ℓ = ∑' x : PinnedFamily Site 4, signedCumulant (criticalCutLaw ε g ℓ 0) x.1 := rfl
      have h3 : ℓ ^ ε ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
      rw [h1, ← h2, Real.rpow_neg hℓ.le]
      field_simp
    rw [e1, ← e2]
    linarith [(abs_le.1 H).2]
  · by_contra h0
    refine hx ⟨⟨fun i => torusProj N (x.1 i), fun i hi => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · change torusProj N (x.1 i) = 0
      rw [x.2 i hi]
      funext k
      simp [torusProj]
    · by_contra h1
      exact h0 (Limits.signedCumulant_torusFieldLaw_of_notMem (j := i) h1)

/-- The facts hold at every late length, with constants that depend on `C_w` and on the constants of the good tori only. -/
theorem exists_lateFacts : ∀ᶠ Cw in atTop, ∀ K : GoodTorusConstants, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ForStaticConstants Cw fun A => 1 ≤ A.Rstar ∧ ∃ εstar ∈ Set.Ioo (0 : ℝ) 1, εstar ≤ 1 / 10 ∧
    ∀ ε ∈ Set.Ioo 0 εstar, ∀ (g : ℝ≥0∞) (lam : ℝ) (N : ℕ) [NeZero N] (ℓ : ℝ), lateLength A.Rstar ε g ≤ ℓ → IsGoodUpTo K A.Rstar ε g lam N ℓ → LateFacts C c ε g lam N ℓ := by
  obtain ⟨m, hm, M, -, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  filter_upwards [lateCoupling, criticalMassFlowCritical, goodTorusBounds] with Cw ⟨C₁, h1⟩ ⟨C₂, h2⟩ h3 K
  obtain ⟨c, C₃, hc, hC₃, h3⟩ := h3 K
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  refine ⟨|C₁| + |C₂| + C₃ + m⁻¹ + c⁻¹, by positivity, c, hc, ?_⟩
  set C := |C₁| + |C₂| + C₃ + m⁻¹ + c⁻¹ with hC
  refine (((h1.and h2).and h3).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_
  rintro A - ⟨⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ε₃, hε₃, h3⟩, -, -, hA⟩
  refine ⟨hA, min (min ε₁ ε₂) (min ε₃ (1 / 10)), ⟨lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (by norm_num)), ?_⟩, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  intro ε hε g lam N _ ℓ hℓ hG
  obtain ⟨h0, hε⟩ := hε
  have l1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε < ε₃ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε < 1 / 10 := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hg := hG.ferroParam.1
  have hℓ1 : 1 ≤ ℓ := hA.trans hG.Rstar_le
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hlate : lateLengthWith 2 A.Rstar ε g ≤ ℓ := (lateLengthWith_mono g (by norm_num) (zero_le_one.trans hA) h0 (by linarith)).trans hℓ
  have k1 := (abs_le.1 ((h1 ε h0 l1 g hg).2 ℓ hlate).2).2
  obtain ⟨hwd, -, -, k2, -⟩ := h2 ε h0.le l2 g hg
  replace k2 := k2 ℓ hG.Rstar_le
  obtain ⟨b1, -, b2, -, b3, b4, -⟩ := (h3 ε h0 l3 g hg lam N ℓ hG).1 ℓ ⟨hG.Rstar_le, le_rfl⟩
  have hγ := (hΓ (1 - alphaExp ε / 2) ⟨by unfold alphaExp; linarith, by unfold alphaExp; linarith⟩).1
  have hp : 0 < ℓ ^ alphaExp ε := Real.rpow_pos_of_pos hℓ0 _
  have hd : 0 < cutMass ε ℓ := div_pos (Real.rpow_pos_of_pos hℓ0 _) (hm.trans_le hγ)
  have hX : 0 < cutChi ε g (criticalMass ε g) ℓ := (mul_pos_iff_of_pos_left hd).1 (zero_lt_one.trans_le k2.1)
  have e1 : C₁ ≤ C := (le_abs_self C₁).trans (by rw [hC]; linarith)
  have e2 : C₂ ≤ C := (le_abs_self C₂).trans (by rw [hC]; linarith)
  have e3 : C₃ ≤ C := by rw [hC]; linarith
  have e4 : m⁻¹ ≤ C := by rw [hC]; linarith
  have e5 : c⁻¹ ≤ C := by rw [hC]; linarith
  exact
    { one_le := hℓ1
      coupling_pos := b1
      coupling_le := by
        have := mul_le_mul_of_nonneg_right e1 (sq_nonneg ε)
        linarith
      mass_pos := hd
      mass_mul_le := by
        have e : cutMass ε ℓ * ℓ ^ alphaExp ε = (Real.Gamma (1 - alphaExp ε / 2))⁻¹ := by
          rw [cutMass, Real.rpow_neg hℓ0.le]
          field_simp
        rw [e]
        exact (inv_anti₀ hm hγ).trans e4
      critical_lower := k2.1
      critical_upper := k2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right e2 b1.le) 1)
      chi_sub := b3
      chi_lower := by
        have h4 : 0 ≤ ∑ x : TorusSite N, twoPoint (torusCutLaw N ε g lam ℓ 0) x := (mul_pos hc hp).le.trans b4
        refine le_trans ?_ (mul_le_mul_of_nonneg_right e5 h4)
        rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
        exact b4
      row := b2.trans (mul_le_mul_of_nonneg_right e3 hp.le)
      cumulant_le := cumulant_sum_le hG hℓ0 hX (hwd.summable_cumulants ℓ hℓ0 2 (by norm_num)) }

/-- A statement of Section 19 follows from the facts at late lengths. -/
theorem forUpperConstants_of_late {P : (T : GoodTorusConstants) → (Rstar C c ε : ℝ) → Prop}
    (H : ∀ (T : GoodTorusConstants) (C c : ℝ), 0 < C → 0 < c → ∃ C' > (0 : ℝ), ∀ Rstar ε : ℝ, 1 ≤ Rstar → 0 < ε → ε ≤ 1 / 10 →
      (∀ (g : ℝ≥0∞) (lam : ℝ) (N : ℕ) [NeZero N] (ℓ : ℝ), lateLength Rstar ε g ≤ ℓ → IsGoodUpTo T Rstar ε g lam N ℓ → LateFacts C c ε g lam N ℓ) → P T Rstar C' 1 ε) :
    ForUpperConstants P := by
  refine exists_lateFacts.mono fun Cw h T => ?_
  obtain ⟨C, hC, c, hc, h⟩ := h T
  obtain ⟨C', hC', H⟩ := H T C c hC hc
  refine ⟨C', hC', 1, one_pos, h.mono fun A _ hA => ?_⟩
  obtain ⟨hA, εs, hs, hs1, h⟩ := hA
  exact ⟨εs, hs, fun ε hε => H A.Rstar ε hA hε.1 (hε.2.le.trans hs1) (h ε hε)⟩

/-- The two lengths of a block are late, and the torus is good up to both. -/
theorem of_setting {T : GoodTorusConstants} {Rstar : ℝ} {B : UpperBlock} (hB : B.Setting T Rstar) (h1 : 1 ≤ Rstar) (h0 : 0 < B.ε) (h : B.ε ≤ 1 / 10) :
    Rstar ≤ B.r ∧ IsGoodUpTo T Rstar B.ε B.g B.lam B.N B.r := by
  have h2 : Rstar ≤ B.r := (le_lateLength B.g (zero_le_one.trans h1) h0 (by linarith)).trans hB.late
  exact ⟨h2, hB.good.mono h2 hB.lt.le⟩

end Phi44Eps.Proofs.BlockLate
