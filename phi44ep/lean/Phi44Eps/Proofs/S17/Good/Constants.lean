module

public import Phi44Eps.Defs.S17.Definitions

/-!
# The constants at a good rate

Paper `paper/phi44eps.tex`, table of line 6825 and (e.junc.cond). A statement with constants of Section 16 is a statement of Section 17 (`toJunction`), and `Λ` is large, `ḡ`, `δ` and `ε` are small, depending on a
number `A` that is chosen before `k` and `Λ` (`basics`).
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.GoodRate

/-- A statement with constants of Section 16 is a statement of Section 17, for a constant that is chosen before `k` and `Λ`. -/
theorem toJunction {K : GoodTorusConstants} {P : ObsModel → ℝ → ℝ → Prop} {g₀ : ℝ} (hg₀ : 0 < g₀)
    (h : ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (M : ObsModel) (gbar Rmax : ℝ), gbar ≤ g₀ → ObsSetting K Rstar εstar gbar Rmax M → P M gbar Rmax) :
    ForJunctionSettings K fun J M Rmax => P M J.gbar Rmax := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 h
  have hsmall := forJunctionConstants_small hg₀
  unfold ForJunctionConstants at hsmall
  refine ⟨r₀, ?_⟩
  filter_upwards [hsmall] with k hk
  filter_upwards [hk] with Λ hΛ Rs hRs
  obtain ⟨ε₀, hε₀, H⟩ := hr₀ Rs hRs
  obtain ⟨s, hs⟩ := hΛ.exists
  exact ⟨ε₀, hε₀, fun M Rm hM => H M _ Rm hs.1.2 hM⟩

/-- `Λ` is large and `ḡ`, `δ`, `δΛ` are small, depending on `A`; the model is admissible, with `s₀ ≥ 2` and `ε ≤ 1/10`. -/
structure Basics (A : ℝ) (J : JunctionConstants) (M : ObsModel) : Prop where
  adm : M.IsAdmissible
  two_le : 2 ≤ M.s₀
  ε_le : M.ε ≤ 1 / 10
  A_le : A ≤ J.Λ
  one_le : 1 ≤ J.Λ
  gbar_pos : 0 < J.gbar
  gbar_le : A * J.gbar ≤ 1
  slope_pos : 0 < J.slope
  slope_le : A * J.slope ≤ 1
  slope_le_one : J.slope ≤ 1
  slope_mul_le : A * (J.slope * J.Λ) ≤ 1

theorem basics (K : GoodTorusConstants) (A : ℝ) : ForJunctionSettings K fun J M _ => Basics A J M := by
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with k hk
  filter_upwards [eventually_ge_atTop (max A 1)] with Λ hΛ Rs hRs
  refine ⟨1 / 10, by norm_num, fun M Rm hM => ?_⟩
  have hA : A ≤ Λ := (le_max_left _ _).trans hΛ
  have h1 : 1 ≤ Λ := (le_max_right _ _).trans hΛ
  have h0 : 0 < Λ := by linarith
  have key (q : ℝ) (hq : 1 ≤ q) : A * Λ ^ (-q) ≤ 1 := by
    calc A * Λ ^ (-q) ≤ Λ ^ (1 : ℝ) * Λ ^ (-q) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg h0.le _)
      _ = Λ ^ (1 - q) := by rw [← Real.rpow_add h0, sub_eq_add_neg]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have hk1 : 1 ≤ k := by linarith
  have e : Λ ^ (-k) * Λ = Λ ^ (-(k - 1)) := by
    nth_rewrite 2 [← Real.rpow_one Λ]
    rw [← Real.rpow_add h0]
    congr 1
    ring
  refine ⟨hM.isAdmissible (by norm_num) (by linarith), hRs.trans hM.Rstar_le, hM.ε_le, hA, h1, Real.rpow_pos_of_pos h0 _, key _ (by nlinarith), Real.rpow_pos_of_pos h0 _, key _ hk1,
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith), ?_⟩
  change A * (Λ ^ (-k) * Λ) ≤ 1
  rw [e]
  exact key _ (by linarith)

theorem alpha_mem {M : ObsModel} (hM : M.IsAdmissible) : 3 / 2 ≤ M.α ∧ M.α ≤ 8 / 5 := by
  have h1 := hM.ε_nonneg
  have h2 := hM.ε_le
  rw [ObsModel.α, alphaExp]
  constructor <;> linarith

end Phi44Eps.Proofs.GoodRate
