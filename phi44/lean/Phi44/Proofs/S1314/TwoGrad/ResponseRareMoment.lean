module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.CorrectorColumns
import Phi44.Proofs.S1314.TwoGrad.RareMoment
import Phi44.Proofs.S1314.TwoGrad.RareEventColumns
import Phi44.Proofs.S1314.TwoGrad.RareEventShift
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Rare-event moment of the response increment

Equation (e.Ncolumn) writes the spin gradient increment as
a combination of two correctors. Applying the same localized
moment bound to both columns proves the estimate in line 5266.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem scale_lintegral_field {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] (ν : Measure Y) (μ : Measure X) (K : Y → Measure X) (hm : Measurable K)
    (hb : ν.bind K = μ) (E : Set Y)
    (U : X → I → ℂ) (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ)
    (w : I → ℝ≥0∞) (a : ℂ) :
    (∫⁻ ψ in E, ∫⁻ φ, ∑ x, w x * ‖a * U φ x‖ₑ ^ 2 ∂K ψ ∂ν) =
      ‖a‖ₑ ^ 2 * ∫⁻ ψ in E, ∫⁻ φ, ∑ x, w x * ‖U φ x‖ₑ ^ 2 ∂K ψ ∂ν := by
  let V (φ : X) := ∑ x, w x * ‖U φ x‖ₑ ^ 2
  have hS (i : I) : AEMeasurable (fun φ => w i * ‖U φ i‖ₑ ^ 2) μ :=
    (((hU i).aestronglyMeasurable.aemeasurable.enorm).pow_const _).const_mul _
  have hV : AEMeasurable V (ν.bind K) := by
    rw [hb]
    dsimp only [V]
    fun_prop
  have hP : ∀ᵐ ψ ∂ν, (∫⁻ φ, ∑ x, w x * ‖a * U φ x‖ₑ ^ 2 ∂K ψ) =
      ‖a‖ₑ ^ 2 * ∫⁻ φ, V φ ∂K ψ := by
    filter_upwards [hm.aemeasurable.ae_of_bind hV] with ψ hψ
    have hh (φ : X) : (∑ x, w x * ‖a * U φ x‖ₑ ^ 2) = ‖a‖ₑ ^ 2 * V φ := by
      simp only [enorm_mul, mul_pow, V, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
    simp_rw [hh]
    exact lintegral_const_mul'' _ hψ
  rw [lintegral_congr_ae (ae_restrict_of_ae hP)]
  exact lintegral_const_mul'' _ ((Measure.aemeasurable_lintegral hV).comp_aemeasurable hm.aemeasurable).restrict

/-- On a translated rare event, the two-scale response gradient
has the uniform weighted moment needed in (5186). -/
public theorem response_increment_rare_moment (hRare : CorrectorRandomField.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hResp : ResponseFamily.ExistsUnique.Stmt) (hBridge : CorrectorResponseBridge.Stmt)
    (hIdent : ResponseIdentities.Stmt) :
    TunedSetup.Eventually fun D => ∀ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ (R r : ℝ), 1 ≤ r → r ≤ R →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      let μ := T.gibbs M
      let α := fun s => responseCoeff μ (wave 0) (Z s)
      1 ≤ α R → 1 ≤ α r → R ^ 2 * (sqNorm μ (wave 0)).toReal⁻¹ ≤ 1 →
      ∀ (NR Nr : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (UR Ur : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector μ (T.lam M) g R NR UR → IsCorrector μ (T.lam M) g r Nr Ur →
      ∀ gm : ℝ, 0 < gm →
      ∀ (j : ℕ) (hj : j ≤ M) (E : Set (TorusField (D.levSide M j))), MeasurableSet E →
      ∀ γ ∈ Set.Ioc (0 : ℝ) 1, T.law M j E ≤ ENNReal.ofReal γ →
      C * (1 + |Real.log γ|) * max (D.ell j) R ≤ D.ell M →
      ∀ ρ : ℝ, 0 ≤ ρ → D.ell j / R + R / D.ell j ≤ ρ → D.ell j / r + r / D.ell j ≤ ρ →
      ∀ y : TorusSite (D.levSide M j),
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let p := levelEmbed (N := D.side M) (D.b ^ j) y
      let GF (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) :=
        (gm⁻¹ : ℂ) * (G R φ x / (α R : ℂ) - G r φ x / (α r : ℂ))
      (∫⁻ ψ in E, ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x p / D.ell j))) * ‖GF φ x‖ₑ ^ 2
          ∂Ch.spinsLawGiven j hj ψ ∂T.law M j) ≤
        ENNReal.ofReal (16 * C * gm⁻¹ ^ 2 * ρ ^ 6 * γ ^ (1 / 5 : ℝ) *
          ((D.ell j / (D.side M : ℝ)) ^ 4)) := by
  refine MobilityAux.tunedEventually_mono ?_ (corrector_rare_moment hRare hD hCons hResp hBridge)
  intro D h c hc
  obtain ⟨C,hC,h⟩ := h c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with g h
  intro hg T M hM R r hr hR A Z G hF μ α hAR hAr hn NR Nr UR Ur hNR hNr gm hgm j hj E hE γ hγ hProb
    hDep ρ hρ hρR hρr y Ch p GF
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hR₀ : 0 < R := hr₀.trans_le hR
  let J := (sqNorm μ (wave 0)).toReal⁻¹
  have hJ : 0 ≤ J := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hid (s : ℝ) (hs : 0 < s) : s ^ 2 * A s = α s + s ^ 2 * J := by
    have h := (hIdent (D.side M) (T.lam M) g hg 0 A Z G hF s hs).2.2.2.1
    change A s = J + (s ^ 2)⁻¹ * α s at h
    rw [h, mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul, add_comm]
  have hRr : r ^ 2 * J ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le hR 2) hJ).trans hn
  let q := gm⁻¹
  let a := (q : ℂ) * (((R ^ 2 * A R : ℝ) : ℂ) / (α R : ℂ))
  let a' := (q : ℂ) * (((r ^ 2 * A r : ℝ) : ℂ) / (α r : ℂ))
  have hCoef (s : ℝ) (hs : 0 < s) (hα : 1 ≤ α s) (hN : s ^ 2 * J ≤ 1) :
      ‖(q : ℂ) * (((s ^ 2 * A s : ℝ) : ℂ) / (α s : ℂ))‖ ≤ 2 * q := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hgm.le), hid s hs, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (column_coefficient_le hα hJ hN) (inv_nonneg.mpr hgm.le)
  let L := D.side M
  let B (φ : TorusField L) (x : TorusSite L) := ((L : ℂ) ^ 2) * GF φ x
  have hCol (x : TorusSite L) : ∀ᵐ φ ∂μ, B φ x = a * NR φ x - a' * Nr φ x := by
    filter_upwards [gradient_increment_columns hBridge (T.lam M) g hg A Z G hF R r q hR₀ hr₀ NR Nr UR Ur hNR hNr x]
      with φ hφ
    change ((D.side M : ℂ) ^ 2) * ((q : ℂ) * (G R φ x / (α R : ℂ) - G r φ x / (α r : ℂ))) =
      (q : ℂ) * ((((R ^ 2 * A R : ℝ) : ℂ) / (α R : ℂ)) * NR φ x -
        (((r ^ 2 * A r : ℝ) : ℂ) / (α r : ℂ)) * Nr φ x) at hφ
    unfold B GF
    rw [← Complex.ofReal_inv]
    change ((D.side M : ℂ) ^ 2) * ((q : ℂ) * (G R φ x / (α R : ℂ) - G r φ x / (α r : ℂ))) = _
    rw [hφ]
    dsimp only [a, a']
    ring
  let w (x : TorusSite L) := ENNReal.ofReal (Real.exp (-(2 * c * torusDist x p / D.ell j)))
  let I (U : TorusField L → TorusSite L → ℂ) :=
    ∫⁻ ψ in E, ∫⁻ φ, ∑ x, w x * ‖U φ x‖ₑ ^ 2 ∂Ch.spinsLawGiven j hj ψ ∂T.law M j
  have hI := rare_column_combination_le hD hCons D.b D.Q M (T.lam M) g hg j hj E w B NR Nr
    (fun x => (hNR.2.2.1 x).1.1) (fun x => (hNr.2.2.1 x).1.1)
    a a' (2*q) (hCoef R hR₀ hAR hn) (hCoef r hr₀ hAr hRr) hCol
  let s := D.ell j
  have hs : 0 < s := pow_pos (by exact_mod_cast D.b_pos) _
  let target := C * ρ ^ 6 * γ ^ (1 / 5 : ℝ)
  have hγpow := Real.rpow_nonneg hγ.1.le (1 / 5 : ℝ)
  have ht₀ : 0 ≤ target := by dsimp only [target]; positivity
  have hRI (s' : ℝ) (hR' : 1 ≤ s') (hR'' : s' ≤ R) (hρ' : s / s' + s' / s ≤ ρ)
      (N : TorusField L → TorusSite L → ℂ)
      (U : TorusSite L → TorusField L → TorusSite L → ℂ)
      (hN : IsCorrector μ (T.lam M) g s' N U) :
      I N ≤ ENNReal.ofReal (s ^ 4 * target) := by
    have hDep' := (mul_le_mul_of_nonneg_left (max_le_max le_rfl hR'') (by positivity)).trans hDep
    have hf := h hg T M hM s' hR' j hj E hE γ hγ hProb hDep' N U hN y
    have h' : ENNReal.ofReal ((s ^ 4)⁻¹) * I N ≤ ENNReal.ofReal target :=
      hf.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [target]
        gcongr))
    have hh := mul_le_mul' (le_rfl (a := ENNReal.ofReal (s ^ 4))) h'
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le _),
      mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (pow_nonneg hs.le _)] at hh
    exact hh
  have hBI : I B ≤ ENNReal.ofReal (16 * q ^ 2 * (s ^ 4 * target)) := by
    refine hI.trans ?_
    have h' := add_le_add (hRI R (hr.trans hR) le_rfl hρR NR UR hNR) (hRI r hr hR hρr Nr Ur hNr)
    refine (mul_le_mul' le_rfl h').trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  obtain ⟨hm,hbind⟩ := spinsLawGiven_marginal hD hCons D.b D.Q M (T.lam M) g hg j hj
  have hGF (x) : MemLp (fun φ => GF φ x) 2 μ := by
    simp only [GF, div_eq_mul_inv]
    exact (((hF R hR₀).2.1.2.1 x).mul_const _ |>.sub
      (((hF r hr₀).2.1.2.1 x).mul_const _)).const_mul _
  have hh : I B = ‖((L : ℂ)^2)‖ₑ ^ 2 * I GF :=
    scale_lintegral_field (T.law M j) μ (Ch.spinsLawGiven j hj) hm hbind E GF hGF w ((L : ℂ)^2)
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hL₀ : ‖((L : ℂ)^2)‖ₑ ^ 2 = ENNReal.ofReal ((L : ℝ)^4) := by
    rw [← ofReal_norm, norm_pow, RCLike.norm_natCast, ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  rw [hh,hL₀] at hBI
  have hLI := mul_le_mul' (le_rfl (a := ENNReal.ofReal (((L : ℝ)^4)⁻¹))) hBI
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_ne_zero _ hL.ne'),
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hLI
  refine hLI.trans_eq ?_
  congr 1
  dsimp only [q, target, s]
  ring

end Phi44.Proofs.TwoGrad
