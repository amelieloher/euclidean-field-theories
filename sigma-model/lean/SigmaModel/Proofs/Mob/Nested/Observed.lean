module

public import SigmaModel.Statements.Mob.Cells
public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Proofs.Mob.Nested.DirectionMoment
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Mob.Nested.Admission

/-! MobObservedDirection, p.mob.direction/i (L5273, L5282), admission at L5149–L5150. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel



open MobNested

theorem MobObservedDirection.proof_of (mean : SpinMeanCloseness.Stmt) :
    MobObservedDirection.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₀, hL₀, mean⟩ := mean n hn φ hφ F
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL hdy K A σ hA hr κ Cfree O ε P D M₀ hP hM
  have hL₃ : 3 ≤ L := hL₀.trans hL
  refine ⟨2, le_rfl, ?_⟩
  intro H hH p hp
  let p' : ℝ≥0 := p.toNNReal
  have hpval : (p' : ℝ) = p := Real.coe_toNNReal _ (by linarith)
  have hp' : 1 ≤ p' := by
    change (1 : ℝ) ≤ (p' : ℝ)
    rw [hpval]
    linarith
  obtain ⟨C, P₀, hC, hP₀, hm⟩ := mean L hL hdy K σ A P D H M₀ hA 1 p' le_rfl hp'
  refine ⟨4 * C, max P₀ 5, by positivity, by positivity, ?_⟩
  intro Pper hPper
  obtain ⟨B₀, hB₀, hm⟩ := hm Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Bext, hBext, ext⟩ := LocPrefixExtension.proof n L hn (by omega)
    (max 3 A) (le_max_left _ _) P D M₀ H hM.le hH 1 1 (by norm_num)
    (by norm_num) Pper (by linarith [(le_max_right P₀ 5).trans hPper])
  let Bmin := max (max B₀ Bext) (2 * M₀ + 2)
  refine ⟨Bmin, hB₀.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro β b B Y s setup j hj hBj t w _ _ window
  have hBext' : Bext ≤ B j :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hBj)
  obtain ⟨J, hJ⟩ := window.2.2.2.2.2
  obtain ⟨J', hJ', hlag, hlong⟩ := ext β setup.beta_ge B b
    (fun i hi => (setup.strength i hi).2) j J _ _ window.2.1 window.2.2.1 hBext' hJ
  have hjJ' : j ≤ J' := by have := hlag j le_rfl; omega
  have had := rect_prefix_of_long setup.grid hj (le_max_right 3 A)
    (t := t) (w := w) (fun i hi => ⟨(hlong i (hi.trans hjJ')).2.2.2.1,
      (hlong i (hi.trans hjJ')).2.2.2.2⟩)
  have hB₀' : B₀ ≤ B j := (le_max_left _ _).trans ((le_max_left _ _).trans hBj)
  have hs := SpinMeanSetup.ofRegular setup
  have haxes := (hm s.N β b B Y κ Cfree hs 0 j (by simpa using hj)
    (by simpa using hB₀') t w (by simpa using had) (by simpa using window.2.2.2.2.2)).1
  have hBpos : 0 < B j := by linarith
  have hBzero : 0 < B 0 := (by positivity : 0 < (2 * Real.pi)⁻¹).trans_le
    (setup.strength 0 (Nat.zero_le _)).2.1.2.2.1
  let estimate (J : ℕ) := SpinMeanAxes (n := n) K L 1 0 j β b B p' C
    (rectChain (towerSide L t J) (towerSide L w J))
  have he : estimate (0 + j) := haxes
  have he' : estimate j := (congrArg estimate (Nat.zero_add j)).mp he
  have ht : L ^ j ≤ towerSide L t j 0 := by
    have := window.2.2.2.1
    omega
  have hdir := observed_moment K β b B p' C hBzero hBpos ht window.2.2.2.2.1 he'
  intro X a corner μ
  have h := hdir a
  rw [← ENNReal.ofReal_coe_nnreal, hpval] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlarge : 2 * M₀ + 2 ≤ B j := (le_max_right _ _).trans hBj
  have hdiff := abs_le.mp (setup.strength j hj).2.2
  have hb : B j / 2 ≤ b j := by linarith
  have hroot : Real.sqrt (B j) ≤ 2 * Real.sqrt (b j) := by
    have hbpos : 0 ≤ b j := by linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (b j))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt hbpos]
    linarith
  unfold spinNoise
  have hbroot : 0 < Real.sqrt (b j) := Real.sqrt_pos.2 (by linarith)
  have hBroot : 0 < Real.sqrt (B j) := Real.sqrt_pos.2 hBpos
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ hbroot hBroot]
  nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * C by positivity)]

end SigmaModel
