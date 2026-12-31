module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Exp.Failure.Covariance
import SigmaModel.Proofs.Exp.Failure.Integral
import SigmaModel.Proofs.Exp.Precision.Precision
import SigmaModel.Proofs.Obs.Window.Bounds
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment

/-!
# FailureBound (L1583–L1590, L1670–L1675)

Apply the margin estimate to the noise restricted to the sites read by each label.
The sixfold incidence bound and the window covariance estimate give the exponential
tail. A polynomial Gaussian moment supplies the factor depending on the tested sites.
-/

public section

open MeasureTheory Matrix
open scoped Matrix ENNReal

namespace SigmaModel

namespace ExpFailure

private theorem range_large {M : ℕ} {r : ℝ} (hM : 200000 * (1 + max 0 r) ≤ (M : ℝ)) :
    r ≤ (M / 100000 : ℕ) := by
  have hM' : 200000 ≤ M := by
    exact_mod_cast (show (200000 : ℝ) ≤ M by
      linarith [le_max_left (0 : ℝ) r])
  have hdiv : M ≤ 200000 * (M / 100000) := by
    have := Nat.mod_add_div M 100000
    have := Nat.mod_lt M (by decide : 0 < 100000)
    omega
  have hdiv' : (M : ℝ) ≤ 200000 * (M / 100000 : ℕ) := by exact_mod_cast hdiv
  linarith [le_max_right (0 : ℝ) r]

private theorem block_card_uniform {g : StepGrid} {L : ℕ} (hg : g.IsLawful)
    (hside : g.side = L ∨ g.side = 5 * L) :
    max 2 g.block.card ≤ max 2 (max (ObsEnergy.blockBox L).card
      (ObsEnergy.blockBox (5 * L)).card) := by
  have hb := ObsEnergy.block_card_le hg
  rw [Fintype.card_coe] at hb
  rcases hside with hs | hs <;> rw [hs] at hb
  · exact max_le_max le_rfl (hb.trans (le_max_left _ _))
  · exact max_le_max le_rfl (hb.trans (le_max_right _ _))

private theorem large_threshold (D n : ℕ) (a K p : ℝ) (ha : 0 < a) (hK : 0 < K)
    (hp : 1 ≤ p) (h : 12 * (D : ℝ) * n / (a * K⁻¹ ^ 2) ≤ p) :
    (D : ℝ) * n ≤ a * (K⁻¹ * p) ^ 2 / 12 := by
  have hb := (div_le_iff₀ (show 0 < a * K⁻¹ ^ 2 by positivity)).mp h
  have hc : p ≤ p ^ 2 := le_self_pow₀ hp (by decide : 2 ≠ 0)
  have hd := mul_le_mul_of_nonneg_right hc (show 0 ≤ a * K⁻¹ ^ 2 by positivity)
  rw [mul_pow]
  nlinarith only [hb, hd]

private theorem decay_le (a K p C : ℝ) (j : ℕ) (h : C⁻¹ ≤ a * K⁻¹ ^ 2 / 24) :
    Real.exp (-(a * (K⁻¹ * p) ^ 2 / 24) * j) ≤ Real.exp (-p ^ 2 / C * j) := by
  rw [Real.exp_le_exp]
  calc
    _ = -(a * K⁻¹ ^ 2 / 24 * p ^ 2 * (j : ℝ)) := by ring
    _ ≤ -(C⁻¹ * p ^ 2 * (j : ℝ)) := by
      exact neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (sq_nonneg p)) (Nat.cast_nonneg j))
    _ = _ := by ring

end ExpFailure

open ExpFailure in
theorem FailureBound.proof_of (hMargins : Margins.Stmt) (hLarge : LargeStep.Stmt) :
    FailureBound.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨Ddist, hDdist, hdist⟩ := TorusSiteDist.proof
  obtain ⟨_, Lp, Pp, hprec⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨_, Lm, Pm, hmarg⟩ := hMargins n Cl hn hCl
  obtain ⟨Pl, hlarge⟩ := hLarge n 0 Cl hn
  refine ⟨max 2 (max Lp Lm), fun e => ?_⟩
  obtain ⟨F, hF, hpoly⟩ := Bg.GaussianPolynomialMoment.proof (4 * e)
  refine ⟨2 * e, max Pl (max Pp Pm), fun L hL σ a => ?_⟩
  have hLp : Lp ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLm : Lm ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  obtain ⟨Wp, hWp, hprec⟩ := hprec L hLp σ a
  obtain ⟨Wm, hWm, hmarg⟩ := hmarg L hLm σ a
  refine ⟨max Wp Wm, le_max_of_le_left hWp, fun W hW => ?_⟩
  obtain ⟨Kp₀, hKp₀, hprec⟩ := hprec W ((le_max_left _ _).trans hW)
  obtain ⟨Km₀, hKm₀, hmarg⟩ := hmarg W ((le_max_right _ _).trans hW)
  refine ⟨max Kp₀ Km₀, le_max_of_le_left hKp₀, fun Kc hKc => ?_⟩
  obtain ⟨Kp, hKp, hprec⟩ := hprec Kc ((le_max_left _ _).trans hKc)
  obtain ⟨Km, hKm, hmarg⟩ := hmarg Kc ((le_max_right _ _).trans hKc)
  have hKp' : 0 < Kp := zero_lt_one.trans_le hKp
  have hKm' : 0 < Km := zero_lt_one.trans_le hKm
  obtain ⟨_, cw, C, r₀, _, hcw, hC, hwindow⟩ :=
    WindowBounds.proof Kp⁻¹ Kp Kp⁻¹ Ddist (inv_pos.mpr hKp') hKp'
      (inv_pos.mpr hKp') hDdist
  let D := max 2 (max (ObsEnergy.blockBox L).card (ObsEnergy.blockBox (5 * L)).card)
  let α := (4 * (1 + C))⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hαC : 4 * α * C ≤ 1 := by dsimp [α]; field_simp; linarith
  let A := α * Km⁻¹ ^ 2 / 24
  have hA : 0 < A := by dsimp [A]; positivity
  let pref := Real.sqrt (F * (1 + (n : ℝ)) ^ (4 * e) * (1 + Real.sqrt C) ^ (4 * e))
  let K := max 1 (max Km (max pref A⁻¹))
  have hK : 1 ≤ K := le_max_left _ _
  have hKmK : Km ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hpreK : pref ≤ K := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hAK : A⁻¹ ≤ K := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let Q := max 1 (max (5 * (L : ℝ) + 1)
    (max (200000 * (1 + max 0 r₀)) (12 * (D : ℝ) * n / (α * Km⁻¹ ^ 2))))
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨Hp, hprec⟩ := hprec P ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨Hm, hmarg⟩ := hmarg P ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨Hl, hlarge⟩ := hlarge P ((le_max_left _ _).trans hP) L hL2 Q (le_max_left _ _)
  refine ⟨max Hl (max Hp Hm), fun H hH k hk X₀ hX₀ => ?_⟩
  have hp := hprec H ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) k hk X₀ hX₀
  have hm := hmarg H ((le_max_right _ _).trans ((le_max_right _ _).trans hH)) k hk X₀ hX₀
  have hl := hlarge H ((le_max_left _ _).trans hH) σ a W Kc k hk X₀ hX₀
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg B μ V η I J hgood
  subst X₀
  obtain ⟨_, _, _, _, hgrid, _⟩ := hX₀.kernels
  have hg := hgrid.grid.lawful
  have hRegm : X.IsRegular r Km δ κ true :=
    ⟨hReg.coarse, fun z hz hpz => (mul_le_mul_of_nonneg_right hKmK (Nat.cast_nonneg _)).trans
      (hReg.long z hz hpz), hReg.order, hReg.smooth, hReg.cover, hReg.small, hReg.small'⟩
  have hM : (X.g.side : ℝ) + 1 ≤ X.M := by
    have hh : 5 * (L : ℝ) + 1 ≤ X.M :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hl.range.1
    rcases hX₀.side with hs | hs <;> rw [hs] <;> push_cast <;> linarith
  have hrange := range_large
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hl.range.1 :
      200000 * (1 + max 0 r₀) ≤ (X.M : ℝ))
  have hAprec : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range :=
    hp G G' X.T X.T' hReg.coarse
  obtain ⟨_, hquad⟩ := hwindow G X.prec X.T.dist X.range (hdist G X.T) hrange
    hAprec (X.free B μ)
  let S := Matrix.kronecker (X.matC B μ) (1 : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hS, hupper, hdiag⟩ := tensor_window X.prec X.T.dist (X.free B μ) X.range cw C n
    hcw.le hquad
  let E := {Z | ∀ l ∈ J, X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l}
  have hE : MeasurableSet E := measurable_failure_event X B μ V η J
  refine ⟨hE, ?_⟩
  have hW' : 1 ≤ X.W := by rw [hX₀.scaleW]; exact hWp.trans ((le_max_left _ _).trans hW)
  have hKc' : 1 ≤ X.Kc := by rw [hX₀.scaleK]; exact hKp₀.trans ((le_max_left _ _).trans hKc)
  have hw (Z : X.free B μ × Fin n → ℝ) (hZ : Z ∈ E) (l : StepLabel G G') (hl' : l ∈ J) :
      ∃ x ∈ witnessSites X B μ l, Km⁻¹ * X.p < ‖fluctuation X B μ V Z x‖ := by
    apply exists_witness X B μ V η Z Km hg hReg.coarse hM hl.ratioU.1 hW' hKc'
      (mul_nonneg (inv_nonneg.mpr hKm'.le) (zero_le_one.trans hl.one_le_p)) _ l
      (hgood l hl').1 (hgood l hl').2 (hZ l hl')
    intro Z' o ho hg' hn' hZ'
    have hmargin := hm 𝕜 G G' X r δ κ rfl hRegm B μ V η Z' o 1 ho hg' hn' zero_le_one
      le_rfl (fun x _ => hZ' x)
    simpa only [one_smul, fluctuation, MarginConclusion] using hmargin
  have hD : (witnessUnion X B μ J).card ≤ D * J.card :=
    (witnessUnion_card X B μ hg hReg.coarse J).trans
      (Nat.mul_le_mul_right _ (block_card_uniform hg hX₀.side))
  have hq : Q ≤ X.p := by simpa using hl.cost
  have hscale := large_threshold D n α Km X.p hα hKm' hl.one_le_p
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hq)
  have hb := integral_bound X B μ V S hS C α (Km⁻¹ * X.p) hC.le hα hαC
    hupper hdiag D J I e hD (mul_nonneg (inv_nonneg.mpr hKm'.le)
      (zero_le_one.trans hl.one_le_p)) hscale E hE hw F hF
    (fun M hM hd => hpoly M C hM hC.le hd)
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrate : K⁻¹ ≤ A := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hA) hAK
  have hexp := decay_le α Km X.p K J.card hrate
  exact mul_le_mul (mul_le_mul_of_nonneg_right hpreK (by positivity)) hexp
    (Real.exp_pos _).le (by positivity : 0 ≤ K * (1 + (I.card : ℝ)) ^ (2 * e))

end SigmaModel

