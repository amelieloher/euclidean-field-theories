module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Foundations.Products
public import KPZ.Statements.SHF.Fluctuations
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Sets
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Ball
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Lower
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Compose
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Upper
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Lp
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Growth
import KPZ.Proofs.SHF.Fluctuations.Removal
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartC
import KPZ.Proofs.SHF.LimitProps.MeanKernel
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Strong.Velocity

/-!
# Step 4 of the proof of Lemma 6.2 of the SHF paper: the lower bound in `L^p`

Source: `paper-shf/sections/06-fluctuations.tex:132-137`.

`lower_lp`: `‖(γT - D_T(1))_+‖_p ≤ C(p) A(T)` for `T ≥ 3`, from
`D_T(1) = G^{[0,T]}_{0,T+1}[𝒰_1 p_{T+1}]` (`diskLog_one_eq_gain`), the two removals of
Lemma 6.1 (`removalBound`), the lower bound `mass_remSet2_ge` with `pi_lower` and the supremum of
paper 2, Corollary 7.3 (`supStart` at the start `1/2`), `E[ζ(B_1)^{-p}] ≤ C(p)`
(`ballMass_negMoment`) and the growth comparisons (`growth_bounds`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

section Basic

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- `D_T(1) = G^{[0,T]}_{0,T+1}[𝒰_1 p_{T+1}]`. -/
theorem diskLog_eq_gain (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ}
    (hT : 0 < T) (q : ℝ) (ω : Ω) :
    diskLog (kernelFlow η d v ξ) T q ω = gainOf η d v ξ (Icc 0 T) 0 (T + 1) (diskLaw q (T + 1)) ω := by
  rw [diskLog, disk_eq_mass η hξ hd hv hT q ω, mass_extend η hξ hd hv hT q ω, gainOf]

/-- Gains of deterministic laws are measurable. -/
theorem measurable_gainOf (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) (μ : Measure (Plane × Plane))
    [IsProbabilityMeasure μ] : Measurable (gainOf η d v ξ I s t μ) := by
  have h := (((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 I hI).2.2 μ
    inferInstance).1
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp h)

/-- Masses of deterministic laws are finite almost surely. -/
theorem ae_mass_lt_top (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) (μ : Measure (Plane × Plane))
    [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂P, mass η d v ξ I s t (ProbabilityTheory.Kernel.const Ω μ) ω < ⊤ := by
  refine ae_lt_top (((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 I
    hI).2.2 μ inferInstance).1 ?_
  rw [(Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ I hI s t hst μ inferInstance).2]
  exact ENNReal.one_ne_top

/-- `ζ(B_1)` is positive, and finite almost surely. -/
theorem ae_ballMass (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) :
    ∀ᵐ ω ∂P, 0 < ballMass η d v ξ ω ∧ ballMass η d v ξ ω < ⊤ := by
  have hμ : IsProbabilityMeasure ballLaw := ballLaw_isProb
  filter_upwards [ae_mass_lt_top η hξ hd hv (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ)
    (1 / 2))) (by norm_num : (0 : ℝ) < 1 / 2) ballLaw] with ω hω
  rw [ballMass_eq η hξ hd hv ω]
  refine ⟨ENNReal.mul_pos ballConst_ne_zero ?_, ENNReal.mul_lt_top
    (lt_top_iff_ne_top.2 ballConst_ne_top) hω⟩
  exact ((Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ _ measurableSet_Icc 0 (1 / 2)
    (by norm_num) ballLaw hμ).1 ω).ne'

end Basic

/-- `‖Y‖_p ≤ K^{1/p}` if `‖Y‖ₑ ≤ Z` almost surely and `E[Z^p] ≤ K`. -/
theorem eLpNorm_le_of_rpow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {Z : Ω → ℝ≥0∞} (hY : AEStronglyMeasurable Y P) {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    (h : ∀ᵐ ω ∂P, ‖Y ω‖ₑ ≤ Z ω) (hZ : ∫⁻ ω, Z ω ^ p ∂P ≤ ENNReal.ofReal K) :
    eLpNorm Y (ENNReal.ofReal p) P ≤ ENNReal.ofReal (K ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hY,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.ofReal_rpow_of_nonneg hK (by positivity)]
  refine ENNReal.rpow_le_rpow ((lintegral_mono_ae ?_).trans hZ) (by positivity)
  filter_upwards [h] with ω hω
  exact ENNReal.rpow_le_rpow hω hp.le

/-- `(-log x)_+ ≤ x⁻¹` for `x > 0`. -/
theorem max_neg_log_le {x : ℝ} (hx : 0 < x) : max (-Real.log x) 0 ≤ x⁻¹ := by
  refine max_le ?_ (inv_nonneg.2 hx.le)
  rw [← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.2 hx)).trans (by linarith)

/-- **Step 4 of the proof of Lemma 6.2, in `L^p`**: `‖(γT - D_T(1))_+‖_p ≤ C(p) A(T)`. -/
theorem lower_lp (η : Mollifier) (p : ℝ) : ∃ C : ℝ, 0 < C ∧ (1 ≤ p →
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P → ∀ T : ℝ, 3 ≤ T →
      eLpNorm (fun ω => max (velocity η (refCutoff v) v P ξ * T -
          diskLog (kernelFlow η (refCutoff v) v ξ) T 1 ω) 0) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * twoEndedGrowthSize η (refCutoff v) v P ξ T)) := by
  by_cases hp : 1 ≤ p
  swap
  · exact ⟨1, one_pos, fun h => absurd h hp⟩
  obtain ⟨CR, hCR, hrem⟩ := removalBound η 1 le_rfl
  obtain ⟨CB, hCB, hball⟩ := ballMass_negMoment η p (by linarith)
  obtain ⟨CS, hCS, hsup⟩ := exists_supStart η p
  obtain ⟨CG, hCG, hgrowth⟩ := growth_bounds η
  set C := 2 * CR p + CB ^ (1 / p) + Real.log 2 + 1 + CG + 3 * CS * CG with hCdef
  have hCB' : 0 < CB ^ (1 / p) := Real.rpow_pos_of_pos hCB _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by have := hCR p; positivity, fun _ v hv hv1 Ω _ P _ ξ hξ T hT => ?_⟩
  have hwn := hξ.toIsWhiteNoise
  set ε := refCutoff v with hεdef
  have hε : 0 < ε := Real.exp_pos _
  have hW : Window 1 ε v := TheoremCProof.window_one hv hv1
  set γ := velocity η ε v P ξ with hγdef
  set A := twoEndedGrowthSize η ε v P ξ with hAdef
  have hA1 : ∀ t, 1 ≤ A t := fun t => Transfer.one_le_twoEndedGrowthSize η ε v P ξ t
  obtain ⟨Cn, cn, _, _, hneg⟩ := Strong.NegativeVelocity.proof η 1 one_pos
  have hγ : γ ≤ 0 := ((hneg Ω P ξ hwn v hv hv1).2.2).trans (by linarith)
  obtain ⟨hgA, hgB, hgC⟩ := hgrowth Ω P ξ hwn v hv hv1
  -- the gains
  set μ := diskLaw 1 (T + 1) with hμdef
  have hμ : IsProbabilityMeasure μ := diskLaw_isProb one_pos (by linarith)
  set G0 := gainOf η ε v ξ (Icc 0 T) 0 (T + 1) μ with hG0
  set G1 := gainOf η ε v ξ (remSet1 T) 0 (T + 1) μ with hG1
  set G2 := gainOf η ε v ξ (remSet2 T) 0 (T + 1) μ with hG2
  have hTp : (0 : ℝ) < T + 1 := by linarith
  have hG0m := measurable_gainOf η hwn hε hv.le (measurableSet_Icc : MeasurableSet (Icc 0 T))
    hTp μ
  have hG1m := measurable_gainOf η hwn hε hv.le (measurableSet_remSet1 T) hTp μ
  have hG2m := measurable_gainOf η hwn hε hv.le (measurableSet_remSet2 T) hTp μ
  obtain ⟨hmid0, -, -⟩ := hrem ε v hW Ω P ξ hξ μ hμ (Icc 0 T) 0 (T + 1) (isActiveSet_Icc 0 T)
    hTp p hp
  obtain ⟨hmid1, -, -⟩ := hrem ε v hW Ω P ξ hξ μ hμ (remSet1 T) 0 (T + 1)
    (isActiveSet_remSet1 (by linarith)) hTp p hp
  have hR0 : eLpNorm (fun ω => G0 ω - G1 ω) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (CR p) :=
    (hmid0 0 2 le_rfl (by norm_num) (by linarith) (by norm_num)).1
  have hR1 : eLpNorm (fun ω => G1 ω - G2 ω) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (CR p) :=
    (hmid1 (T - 3 / 2) (T + 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)).1
  -- the supremum at the start `1/2`
  obtain ⟨hSm, hSp⟩ := hsup hp v hv hv1 Ω P ξ hwn (1 / 2) (T - 1 / 2) (by linarith)
  set X := supStart η v P ξ (1 / 2) (T - 1 / 2) with hXdef
  have hXae : ∀ᵐ ω ∂P, X ω < ⊤ :=
    ae_lt_top_of_eLpNorm hSm.aestronglyMeasurable.aemeasurable (by linarith)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSp)
  set S : Ω → ℝ := fun ω => (X ω).toReal with hSdef
  have hSsm : AEStronglyMeasurable S P :=
    (ENNReal.measurable_toReal.comp_aemeasurable hSm.aestronglyMeasurable.aemeasurable)
      |>.aestronglyMeasurable
  have hSn : eLpNorm S (ENNReal.ofReal p) P ≤ ENNReal.ofReal (CS * A (T - 1 / 2)) :=
    (eLpNorm_toReal_le hSm.aestronglyMeasurable.aemeasurable _).trans hSp
  set r := growthRadius η ε v P ξ (T - 1 / 2) with hrdef
  have hr1 : 1 ≤ r := by
    rw [hrdef, growthRadius, Real.one_le_sqrt]
    nlinarith [hA1 (T - 1 / 2)]
  have hr : 0 < r := by linarith
  -- the ball mass
  set b : Ω → ℝ := fun ω => (ballMass η ε v ξ ω).toReal with hbdef
  set Y : Ω → ℝ := fun ω => max (-Real.log (b ω)) 0 with hYdef
  have hbm : Measurable fun ω => ballMass η ε v ξ ω :=
    LimitProps.measurable_lintegral_kernelFlow' η hwn hε hv.le (by norm_num)
      ((measurable_unitDisk.comp measurable_fst).mul (measurable_ballInd.comp measurable_snd))
  have hYm : AEStronglyMeasurable Y P :=
    ((Real.measurable_log.comp (ENNReal.measurable_toReal.comp hbm)).neg.max
      measurable_const).aestronglyMeasurable
  have hYn : eLpNorm Y (ENNReal.ofReal p) P ≤ ENNReal.ofReal (CB ^ (1 / p)) := by
    refine eLpNorm_le_of_rpow (Z := fun ω => (ballMass η ε v ξ ω)⁻¹) hYm (by linarith) hCB.le ?_
      ((lintegral_mono fun ω => ?_).trans (hball v hv hv1 Ω P ξ hξ))
    · filter_upwards [ae_ballMass η hwn hε hv.le] with ω ⟨h0, htop⟩
      have hb0 : 0 < b ω := ENNReal.toReal_pos h0.ne' htop.ne
      rw [Real.enorm_eq_ofReal (le_max_right _ _)]
      refine (ENNReal.ofReal_le_ofReal (max_neg_log_le hb0)).trans ?_
      rw [ENNReal.ofReal_inv_of_pos hb0, hbdef, ENNReal.ofReal_toReal htop.ne]
    · rw [ENNReal.inv_rpow, ENNReal.rpow_neg]
  -- the pointwise bound
  have hconv := Foundations.twoEndedConvex η ε v ⊤ hε hv.le le_top Ω P ξ hwn (1 / 2) T
    (by linarith)
  have hpt : ∀ᵐ ω ∂P, ‖max (γ * T - diskLog (kernelFlow η ε v ξ) T 1 ω) 0‖ ≤
      |G0 ω - G1 ω| + |G1 ω - G2 ω| + (Real.log (2 * Real.exp 1 * T) + 3 * |S ω|) + Y ω := by
    filter_upwards [hXae, hconv.1, mass_remSet2_ge η hwn hε hv.le hT,
      ae_mass_lt_top η hwn hε hv.le (measurableSet_remSet2 T) hTp μ,
      ae_ballMass η hwn hε hv.le] with ω hXω hMω hrem2 hfin ⟨hb0, hbtop⟩
    have hS0 : 0 ≤ S ω := ENNReal.toReal_nonneg
    -- the lower bound of the two-ended height on `B_1 × B_1`
    have hGlow : ∀ x y : Plane, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        γ * (T - 1 / 2) - 3 * S ω ≤ twoEndedHeight η ε v ξ (1 / 2) T x y ω := by
      intro x y hx hy
      have h := abs_le_of_iSup (g := fun x y => twoEndedHeight η ε v ξ (1 / 2) T x y ω)
        (c := γ * (T - 1 / 2)) hr hXω.ne (by
          refine le_of_eq ?_
          simp only [X, supStart]
          rw [show (1 / 2 : ℝ) + (T - 1 / 2) = T by ring]) x y
      have hxr : ‖x‖ / r ≤ 1 := (div_le_one hr).2 (hx.trans hr1)
      have hyr : ‖y‖ / r ≤ 1 := (div_le_one hr).2 (hy.trans hr1)
      have : S ω * (1 + ‖x‖ / r + ‖y‖ / r) ≤ 3 * S ω := by nlinarith
      linarith [(abs_le.1 h).1]
    set c := γ * (T - 1 / 2) - 3 * S ω with hc
    set L := (2 * Real.exp 1 * T)⁻¹ * Real.exp c with hL
    have hLpos : 0 < L := by positivity
    have hmass := hrem2 (ENNReal.ofReal L) fun z hz => pi_lower η hT hMω hGlow hz
    -- `G₂ ≥ log L + log ζ(B_1)`
    have hb : 0 < b ω := ENNReal.toReal_pos hb0.ne' hbtop.ne
    have hG2low : Real.log L + Real.log (b ω) ≤ G2 ω := by
      rw [← Real.log_mul hLpos.ne' hb.ne', hG2, gainOf]
      refine Real.log_le_log (by positivity) ?_
      have := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbtop.ne)
        hfin.ne).2 hmass
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLpos.le] at this
    have hlogL : Real.log L = -Real.log (2 * Real.exp 1 * T) + c := by
      rw [hL, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    have hD : diskLog (kernelFlow η ε v ξ) T 1 ω = G0 ω :=
      diskLog_eq_gain η hwn hε hv.le (by linarith) 1 ω
    have hY : -Real.log (b ω) ≤ Y ω := le_max_left _ _
    have hY0 : 0 ≤ Y ω := le_max_right _ _
    have hlog2eT : 0 ≤ Real.log (2 * Real.exp 1 * T) :=
      Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hS0]
    refine max_le ?_ (by positivity)
    rw [hD]
    have e1 := neg_abs_le (G0 ω - G1 ω)
    have e2 := neg_abs_le (G1 ω - G2 ω)
    have e3 : γ * T ≤ γ * (T - 1 / 2) := by nlinarith
    show γ * T - G0 ω ≤ |G0 ω - G1 ω| + |G1 ω - G2 ω| + (Real.log (2 * Real.exp 1 * T) + 3 * S ω) +
      Y ω
    have k1 : -Real.log (2 * Real.exp 1 * T) + (γ * (T - 1 / 2) - 3 * S ω) + Real.log (b ω) ≤
        G2 ω := by rw [← hc, ← hlogL]; exact hG2low
    linarith
  -- the bound in `L^p`
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hfm : AEStronglyMeasurable (fun ω => max (γ * T -
      diskLog (kernelFlow η ε v ξ) T 1 ω) 0) P :=
    (((measurable_disk η hwn hε hv.le (by linarith : (0 : ℝ) < T) 1).ennreal_toReal.log.const_sub
      _).max measurable_const).aestronglyMeasurable
  have habs : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f P →
      eLpNorm (fun ω => |f ω|) (ENNReal.ofReal p) P = eLpNorm f (ENNReal.ofReal p) P :=
    fun {f} hf => by simpa only [Real.norm_eq_abs] using eLpNorm_norm (p := ENNReal.ofReal p) f hf
  have hconst : eLpNorm (fun _ : Ω => Real.log (2 * Real.exp 1 * T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Real.log (2 * Real.exp 1 * T)) := by
    rw [eLpNorm_const _ (by simpa using (by linarith : (0 : ℝ) < p))
      (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one]
    exact le_of_eq (Real.enorm_eq_ofReal
      (Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])))
  have h3S : eLpNorm (fun ω => 3 * |S ω|) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (3 * (CS * A (T - 1 / 2))) := by
    have : (fun ω => 3 * |S ω|) = (3 : ℝ) • fun ω => |S ω| := rfl
    rw [this, eLpNorm_const_smul, habs hSsm, Real.enorm_eq_ofReal (by norm_num),
      ENNReal.ofReal_mul (by norm_num)]
    gcongr
  have hsum : eLpNorm (fun ω => |G0 ω - G1 ω| + |G1 ω - G2 ω| +
      (Real.log (2 * Real.exp 1 * T) + 3 * |S ω|) + Y ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (CR p) + ENNReal.ofReal (CR p) +
        (ENNReal.ofReal (Real.log (2 * Real.exp 1 * T)) +
          ENNReal.ofReal (3 * (CS * A (T - 1 / 2)))) + ENNReal.ofReal (CB ^ (1 / p)) := by
    have hfun : (fun ω => |G0 ω - G1 ω| + |G1 ω - G2 ω| +
        (Real.log (2 * Real.exp 1 * T) + 3 * |S ω|) + Y ω) =
        (((fun ω => |G0 ω - G1 ω|) + fun ω => |G1 ω - G2 ω|) +
          ((fun _ => Real.log (2 * Real.exp 1 * T)) + fun ω => 3 * |S ω|)) + Y := rfl
    rw [hfun]
    refine (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans (add_le_add
      ((eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)) ((eLpNorm_add_le hp1).trans
        (add_le_add hconst h3S)))) hYn)
    · exact (habs (f := fun ω => G0 ω - G1 ω) (hG0m.sub hG1m).aestronglyMeasurable).trans_le hR0
    · exact (habs (f := fun ω => G1 ω - G2 ω) (hG1m.sub hG2m).aestronglyMeasurable).trans_le hR1
  refine (eLpNorm_mono_ae_real hfm hpt).trans (hsum.trans ?_)
  -- the constants
  have hlogT : Real.log (2 * Real.exp 1 * T) = Real.log 2 + 1 + Real.log T := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num)
      (Real.exp_pos _).ne', Real.log_exp]
  have hlT := hgC T (by linarith)
  have hAT := hgB T hT
  have hA := hA1 T
  have hCRp := hCR p
  have n1 : 0 ≤ CR p := hCRp.le
  have n2 : 0 ≤ Real.log (2 * Real.exp 1 * T) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have n3 : 0 ≤ 3 * (CS * A (T - 1 / 2)) :=
    mul_nonneg (by norm_num) (mul_nonneg hCS.le (by linarith [hA1 (T - 1 / 2)]))
  rw [← ENNReal.ofReal_add n1 n1, ← ENNReal.ofReal_add n2 n3,
    ← ENNReal.ofReal_add (add_nonneg n1 n1) (add_nonneg n2 n3),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n1) (add_nonneg n2 n3)) hCB'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hlogT, hCdef]
  have h1 : 2 * CR p ≤ 2 * CR p * A T := le_mul_of_one_le_right (by positivity) hA
  have h2 : CB ^ (1 / p) ≤ CB ^ (1 / p) * A T := le_mul_of_one_le_right hCB'.le hA
  have h3 : Real.log 2 + 1 ≤ (Real.log 2 + 1) * A T := le_mul_of_one_le_right (by positivity) hA
  have h4 : 3 * (CS * A (T - 1 / 2)) ≤ 3 * CS * CG * A T := by
    have := mul_le_mul_of_nonneg_left hAT (by positivity : (0 : ℝ) ≤ 3 * CS)
    linarith
  nlinarith

end KPZ.SHF.DiskMassProof
