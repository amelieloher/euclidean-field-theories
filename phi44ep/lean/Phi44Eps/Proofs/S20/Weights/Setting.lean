module

public import Phi44Eps.Statements.S20.WeightStatements
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S20.Kernels.Levels

/-!
# The setting of Section 20: what the weights need

Paper `paper/phi44eps.tex`, lines 8656, 8785. For all blocks with `ε < ε₁` the levels `-1 ≤ t ≤ K-1` have lengths in `[max(1,R_*), min(R,n)]`, the running coupling is at most `C ε` (e.thm.Alate), `(r_t/R_*)^{-1/4} ≤ ε` (e.Rg),
`d_t r_t^α ≤ C`, and the bound e.vol.row holds. `Facts` collects these properties; `eventually_facts` proves them in the order of the constants of the section.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.MovingWeights

/-- The properties of a block that are used in the proofs of Section 20.2. -/
structure Facts (S : StaticConstants) (G : GoodTorusConstants) (c C : ℝ) (B : LowerBlock) (R : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 5
  r_pos : 0 < B.r₀
  good : IsGoodUpTo G S.Rstar B.ε B.g B.lam B.N R
  Rstar_le : ∀ t ∈ Set.Icc (-1) B.last, S.Rstar ≤ B.len t
  one_le : ∀ t ∈ Set.Icc (-1) B.last, 1 ≤ B.len t
  le_R : ∀ t ∈ Set.Icc (-1) B.last, B.len t ≤ R
  coupling_pos : ∀ t ∈ Set.Icc (-1) B.last, 0 < runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t)
  coupling_le : ∀ t ∈ Set.Icc (-1) B.last, runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) ≤ C * B.ε
  tail_le : ∀ t ∈ Set.Icc (-1) B.last, (B.len t / S.Rstar) ^ (-(1 / 4 : ℝ)) ≤ B.ε
  row : ∀ t ∈ Set.Icc (-1) B.last,
    ∑ x : TorusSite B.N, Real.exp (c * torusNorm x / B.len t) * twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x ≤ C * B.len t ^ alphaExp B.ε
  mass_le : ∀ t, B.d t * B.len t ^ alphaExp B.ε ≤ C

theorem Facts.le_side {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ} (h : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) :
    B.len t ≤ B.N := (h.le_R t ht).trans h.good.le_side

theorem Facts.mem {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ} (h : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) :
    B.len t ∈ Set.Icc S.Rstar R := ⟨h.Rstar_le t ht, h.le_R t ht⟩

theorem Facts.param {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ} (h : Facts S G c C B R) : IsFerroParam B.g (-B.lam) := h.good.ferroParam

theorem Facts.d_pos {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ} (h : Facts S G c C B R) (t : ℝ) : 0 < B.d t :=
  LowerKernel.d_pos h.ε_pos h.ε_le h.r_pos t

/-- (e.Rg): beyond the late length `(r/R_*)^{-1/4} ≤ ε`. -/
private theorem tail_bound {Rstar ε r : ℝ} {g : ℝ≥0∞} (hR : 0 < Rstar) (hε : 0 < ε) (hε1 : ε ≤ 3 / 4) (h : lateLength Rstar ε g ≤ r) : (r / Rstar) ^ (-(1 / 4 : ℝ)) ≤ ε := by
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 (by linarith))
  have hP : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
  have h1 : Real.exp (4 * Real.log (1 / ε)) ≤ r / Rstar := by
    rw [le_div_iff₀ hR, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hR.le) h
    have h2 : 4 ≤ 3 / ε := (le_div_iff₀ hε).2 (by linarith)
    exact mul_le_mul h2 (le_add_of_nonneg_right hP) hL (by positivity)
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h1 (by norm_num)).trans_eq ?_
  rw [← Real.exp_mul, show 4 * Real.log (1 / ε) * -(1 / 4 : ℝ) = Real.log ε by rw [one_div, Real.log_inv]; ring, Real.exp_log hε]

/-- `d_r r^α = 1/Γ(1-α/2)` is bounded. -/
private theorem exists_mass_bound : ∃ C : ℝ, 0 < C ∧ ∀ ε r : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → 0 < r → cutMass ε r * r ^ alphaExp ε ≤ C := by
  obtain ⟨m, hm, M, -, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨m⁻¹, inv_pos.2 hm, fun ε r h0 h1 hr => ?_⟩
  have h2 := (hΓ (1 - alphaExp ε / 2) ⟨by unfold alphaExp; linarith, by unfold alphaExp; linarith⟩).1
  rw [cutMass, div_mul_eq_mul_div, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_div]
  exact inv_anti₀ hm h2

/-- The properties `Facts` hold in the setting of the section, for all blocks with `ε < ε₁`. -/
theorem eventually_facts : ForLowerConstants fun S G => 1 ≤ S.Rstar ∧ ∃ c C ε₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₁ ∧ ∀ (B : LowerBlock) (R : ℝ), B.Setting S G ε₁ R → Facts S G c C B R := by
  obtain ⟨M, hM, hmass⟩ := exists_mass_bound
  filter_upwards [goodTorusBounds, lateCoupling] with Cw h1 ⟨C₂, h2⟩ G
  obtain ⟨c, C₁, hc, hC₁, h1⟩ := h1 G
  refine ((h1.and h2).and (forStaticConstants_bounds Cw (δ₀ := 1) one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_
  rintro S - ⟨⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, -, hS⟩
  have hS0 : 0 < S.Rstar := one_pos.trans_le hS
  have hπ : 0 < 2 * Real.pi ^ 2 / 9 := by positivity
  refine ⟨hS, c, C₁ + (2 * Real.pi ^ 2 / 9 + |C₂|) + M, min (min ε₁ ε₂) (1 / 5), hc, by positivity, by positivity, fun B R hB => ?_⟩
  have hε : B.ε < 1 / 5 := hB.ε_lt.trans_le (min_le_right _ _)
  have he : B.ε < min ε₁ ε₂ := hB.ε_lt.trans_le (min_le_left _ _)
  have hg := hB.good.ferroParam.1
  have h0 := hB.ε_pos
  have hlast : S.Rstar ≤ B.len B.last := (le_lateLength B.g hS0.le h0 (by linarith)).trans hB.late
  have hr0 : 0 < B.r₀ := pos_of_mul_pos_left (hS0.trans_le hlast) (Real.exp_pos _).le
  have hlen (t : ℝ) : 0 < B.len t := B.len_pos hr0 t
  have hlate (t : ℝ) (ht : t ∈ Set.Icc (-1) B.last) : lateLength S.Rstar B.ε B.g ≤ B.len t := hB.late.trans (LowerKernel.len_anti hr0 ht.2)
  have hle (t : ℝ) (ht : t ∈ Set.Icc (-1) B.last) : B.len t ≤ R := (LowerKernel.len_anti hr0 ht.1).trans hB.le_R
  have hge (t : ℝ) (ht : t ∈ Set.Icc (-1) B.last) : S.Rstar ≤ B.len t := hlast.trans (LowerKernel.len_anti hr0 ht.2)
  have hrow (t : ℝ) (ht : t ∈ Set.Icc (-1) B.last) := (h1 B.ε h0 (he.trans_le (min_le_left _ _)) B.g hg B.lam B.N R hB.good).1 (B.len t) ⟨hge t ht, hle t ht⟩
  refine ⟨h0, hε.le, hr0, hB.good, hge, fun t ht => hS.trans (hge t ht), hle, fun t ht => (hrow t ht).1, fun t ht => ?_,
    fun t ht => tail_bound hS0 h0 (by linarith) (hlate t ht), fun t ht => (hrow t ht).2.2.1.trans ?_, fun t => (hmass B.ε _ h0.le hε.le (hlen t)).trans ?_⟩
  · have h3 := ((h2 B.ε h0 (he.trans_le (min_le_right _ _)) B.g hg).2 (B.len t) ((lateLengthWith_mono B.g (by norm_num) hS0.le h0 (by linarith)).trans (hlate t ht))).2
    have h4 : C₂ * B.ε ^ 2 ≤ |C₂| * B.ε := by
      have h5 : B.ε ^ 2 ≤ B.ε := by nlinarith
      exact mul_le_mul (le_abs_self _) h5 (sq_nonneg _) (abs_nonneg _)
    have h6 := (abs_le.1 (h3.trans h4)).2
    nlinarith [mul_pos hC₁ h0, mul_pos hM h0]
  · exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₂]) (Real.rpow_nonneg (hlen t).le _)
  · linarith [abs_nonneg C₂]

/-- `Ξ ≥ 2` for `ε ≤ 2^{-1/c_Ξ}`. -/
theorem two_le_Ξ {B : LowerBlock} (hc : B.cΞ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < B.ε) (h : B.ε ≤ (2 : ℝ) ^ (-B.cΞ⁻¹)) : 2 ≤ B.Ξ := by
  have h2 : ((2 : ℝ) ^ (-B.cΞ⁻¹)) ^ (-B.cΞ) = 2 := by
    rw [← Real.rpow_mul zero_le_two, neg_mul_neg, inv_mul_cancel₀ hc.1.ne', Real.rpow_one]
  exact h2.symm.le.trans (Real.rpow_le_rpow_of_nonpos hε h (by linarith [hc.1]))

/-- A statement that holds for all blocks with `Facts`, with a constant that depends on `c`, `C` and on parameters `i`, has the form `ForLowerConstants … ForLowerBlocks …`. The exponent `c_Ξ` enters only through `Ξ ≥ 2`. -/
theorem forLowerBlocks_of_facts {ι : Sort*} {P : ι → ℝ → LowerBlock → Prop}
    (h : ∀ (S : StaticConstants) (G : GoodTorusConstants) (c C : ℝ), 1 ≤ S.Rstar → 0 < c → 0 < C → ∀ i : ι, ∃ C' : ℝ, 0 < C' ∧
      ∀ (B : LowerBlock) (R : ℝ), Facts S G c C B R → 2 ≤ B.Ξ → P i C' B) :
    ForLowerConstants fun S G => ∀ i : ι, ForLowerBlocks S G (P i) := by
  refine eventually_facts.mono fun Cw hCw G => (hCw G).mono fun S _ ⟨hS, c, C, ε₁, hc, hC, hε₁, hF⟩ i => ?_
  obtain ⟨C', hC', h⟩ := h S G c C hS hc hC i
  refine ⟨C', hC', fun cΞ hcΞ => ⟨min ε₁ (2 ^ (-cΞ⁻¹) : ℝ), by positivity, fun B R hBc hB => ?_⟩⟩
  refine h B R (hF B R (hB.mono (min_le_left _ _))) ?_
  exact two_le_Ξ (hBc ▸ hcΞ) hB.ε_pos (hBc ▸ (hB.ε_lt.trans_le (min_le_right _ _)).le)

end Phi44Eps.Proofs.MovingWeights
