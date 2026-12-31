module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.FourthMoment.Curvature
import Phi44Eps.Proofs.S16.FourthMoment.Semigroup
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Size.Linear

/-!
# Fourth moment of the gradient of the slow part

Paper `paper/phi44eps.tex`, lines 6588–6605, in the proof of Lemma 16.10. The target is `slowGradientFourthMoment`. With `B = θΣ_R^{1/2}` the number `⟨∇U_b, Σ_R∇U_b⟩` is `|B ∂U_b|²`. By e.obs.mass and
`ḡ ≤ ḡ₀` we have `θχ_{s₀} ≤ 2`, so `resolvent_fourth` applies to `f = X_b - E[X_b]`, whose norm in `L⁴` is at most `C R^{α/2}|b|` by Lemma 16.2(ii).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace SlowFourth

open ObsForm

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `X_b - E[X_b]` is an affine function of `η`. -/
private theorem isPolyC1_centred (R : ℝ≥0∞) (h b : M.Fld) : IsPolyC1 (M.centred R h b) := by
  let L : M.Fld →L[ℝ] ℝ := M.θ⁻¹ • ∑ x, b x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite M.N => ℝ) x
  let c : ℝ := ∫ η', M.obs b η' ∂M.etaLaw R h
  have e : M.centred R h b = fun η => L η - c := by
    funext η
    simp [ObsModel.centred, ObsModel.obs, L, c, dotProduct]
  have hd (η : M.Fld) : fderiv ℝ (fun η => L η - c) η = L := (L.hasFDerivAt.sub_const c).fderiv
  rw [e]
  refine DiffusionGradient.isPolyC1_of_fderiv (L.contDiff.sub contDiff_const) ⟨‖L‖ + |c|, 1, fun η => ?_⟩ ?_
  · have h1 := L.le_opNorm η
    have h2 : ‖L η - c‖ ≤ ‖L η‖ + |c| := norm_sub_le _ _
    nlinarith only [h1, h2, mul_nonneg (abs_nonneg c) (norm_nonneg η), norm_nonneg L]
  · simp only [funext hd]
    exact HasPolyGrowth.const _

/-- The bound for one base, from the norm of `X_b - E[X_b]` in `L⁴`. -/
private theorem slowGrad_fourth (hM : M.IsAdmissible) (hb : M.IsBase R h) (hχ : M.θ * M.chi (.ofReal M.s₀) ≤ 2) {κ : ℝ} (hκ : 0 < κ) (hκθ : κ ≤ M.θ) (b : M.Fld) {A : ℝ} (hA : 0 ≤ A)
    (hX : eLpNorm (M.centred R h b) 4 (M.etaLaw R h) ≤ .ofReal A) :
    eLpNorm (fun η => √(M.slowGrad R h κ b η ⬝ᵥ (M.mobility R *ᵥ M.slowGrad R h κ b η))) 4 (M.etaLaw R h) ≤ .ofReal (3 * √M.θ * A) := by
  obtain ⟨U, hU, hlaw, hK⟩ := exists_energy hM hb hχ
  have hθ := θ_pos hM
  have hc : MemLp (M.centred R h b) 2 (M.etaLaw R h) := memLp_centred hM (memLp_obs hM hb) b
  have e : obsClass M R h b = hc.toLp _ := by rw [obsClass, toL2, dite_eq_left hc]
  have hV := slow_inFormDomain hM hb hκ b
  rw [e, Semigroup.resolventCLM_apply] at hV
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (resolvent_fourth (isUnit_det_energyRoot hM hb) hU hθ hK hκ hκθ hlaw (isPolyC1_centred R h b) hc hA hX hV)
  have hg := slowGrad_coe hM hb κ b
  rw [e] at hg
  filter_upwards [hg] with η hη
  have h1 : normSq (M.energyRoot R *ᵥ (M.θ⁻¹ • M.slowGrad R h κ b η)) = (M.energyRoot R *ᵥ (M.θ⁻¹ • M.slowGrad R h κ b η)) ⬝ᵥ (M.energyRoot R *ᵥ (M.θ⁻¹ • M.slowGrad R h κ b η)) :=
    Finset.sum_congr rfl fun x _ => sq _
  rw [hη, h1, energyRoot_dotProduct hM hb, smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]

end SlowFourth

open SlowFourth in
/-- **Fourth moment of the gradient of the slow part** (`Phi44Eps.SlowGradientFourthMoment.Stmt`, line 6605). -/
theorem slowGradientFourthMoment : Phi44Eps.SlowGradientFourthMoment.Stmt := fun K => by
  filter_upwards [obsMass K, obsNaturalSizeLinearBounds K] with c₁ ⟨C, hC, g₀, hg₀, H⟩ ⟨C', hC', g₀', hg₀', H'⟩
  refine ⟨3 * C' 4, by linarith only [hC' 4], min (min g₀ g₀') C⁻¹, lt_min (lt_min hg₀ hg₀') (inv_pos.2 hC), ?_⟩
  filter_upwards [H, H', eventually_gt_atTop 0] with Rstar ⟨ε₀, hε₀, H⟩ ⟨ε₀', hε₀', H'⟩ hR0
  refine ⟨min (min ε₀ ε₀') (1 / 5), lt_min (lt_min hε₀ hε₀') (by norm_num), fun M gbar Rmax hg hM R h h4 hR κ hκ hκθ b => ?_⟩
  have hs {e : ℝ} (he : min (min ε₀ ε₀') (1 / 5) ≤ e) : ObsSetting K Rstar e gbar Rmax M :=
    ⟨hM.ε_pos, hM.ε_le.trans he, hM.good, hM.Rstar_le, hM.gbar_pos, hM.coupling_le, hM.lt_Rmax⟩
  have hA := hM.isAdmissible (min_le_right _ _) hR0
  have h0 := hA.s₀_pos
  have hRp : 0 < R := by linarith only [h0, h4]
  have hb : M.IsBase (.ofReal R) h := ⟨⟨ENNReal.ofReal_pos.2 hRp, fun h => absurd h ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hRp).2 (by linarith only [h0, h4])⟩
  have hχ : M.θ * M.chi (.ofReal M.s₀) ≤ 2 := by
    have h1 := (H M gbar Rmax (hg.trans ((min_le_left _ _).trans (min_le_left _ _))) (hs ((min_le_left _ _).trans (min_le_left _ _))) M.s₀ le_rfl (by linarith only [h0, hM.lt_Rmax])).1
    have h2 : C * gbar ≤ 1 := (mul_le_mul_of_nonneg_left (hg.trans (min_le_right _ _)) hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
    have h3 : M.θ * M.chi (.ofReal M.s₀) - 1 ≤ C * gbar := (le_abs_self _).trans h1
    linarith only [h2, h3]
  have hX := ((H' M gbar Rmax (hg.trans ((min_le_left _ _).trans (min_le_right _ _))) (hs ((min_le_left _ _).trans (min_le_right _ _))) R h h4 hR 4 (by norm_num)).1 b).2
  rw [ENNReal.ofReal_ofNat] at hX
  refine (slowGrad_fourth hA hb hχ hκ hκθ b (mul_nonneg (mul_nonneg (hC' 4).le (Real.rpow_nonneg hRp.le _)) (Real.sqrt_nonneg _)) hX).trans_eq (congrArg _ ?_)
  ring

end Phi44Eps.Proofs
