module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S12.ConditionalLinkBounds
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.RevDom.Induction
import Phi44.Proofs.S12.RevDom.Levels
import Phi44.Proofs.S12.RevDom.Spin
import Phi44.Proofs.S12.OneLink.Level
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S8b.Exports.PredictionKernels
import Phi44.Proofs.S8b.Exports.PredictionDuality
import Phi44.Proofs.S8b.Exports.PredictionStepPairing

/-!
# Domain of the reverse link transfers

The bounds at paper lines 3861 and 3895 and the backward marginal
identity justify the integrals in the iteration at line 3864 and
in (T2) at line 4043.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Phi44.Proofs

private theorem tuned_mass_pos {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (M : ℕ) (hM : 1 ≤ M) (hb : 3 ≤ D.b) (hθ : D.θ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hg : D.Cbar * g < 1) : 0 < 64 + T.lam M := by
  let t := schedAt D.b M D.θ 0
  have ht : |T.lam M - bandCentre t| ≤ D.Cbar * g := (T.isTunedMass M hM).1.1
  obtain ⟨ht0, ht1⟩ := oneLink_sched_bounds hb hθ.1 (show 0 < M by omega)
  have ht2 : t ≤ D.θ := ht1.trans (div_le_self hθ.1.le
    (one_le_pow₀ (by exact_mod_cast D.b_pos : (1 : ℝ) ≤ D.b)))
  have ht3 : 0 ≤ bandCentre t := by
    unfold bandCentre
    exact div_nonneg ht0.le (by linarith only [ht2, hθ.2])
  linarith only [(abs_le.mp ht).1, ht3, hg]

private theorem backward_marginal (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let Ch := depthChain b Q M mass g
    Measurable (Ch.stepLaw e he) ∧ (Ch.extLaw (e + 1)).bind (Ch.stepLaw e he) = Ch.extLaw e := by
  let Ch := depthChain b Q M mass g
  obtain ⟨hmF, hmB⟩ := exports_measurable_step_joint_kernels b Q M mass g e he
  have hm : Measurable (Ch.stepLaw e he) := by
    convert (Measure.measurable_map _ measurable_fst).comp hmB using 1
    funext y
    simp only [Function.comp_apply]
    rw [Measure.map_map measurable_fst measurable_prodMk_right]
    exact (Measure.map_id).symm
  refine ⟨hm, ?_⟩
  have hμ := (congrArg (fun μ => μ.map Prod.fst) (hCons b Q M mass g hg e he).symm).trans
    (exports_forward_graph_fst _ _ hmF (exports_stepForward_probability Ch e he))
  change (Ch.extLaw (e + 1)).bind (Ch.stepLaw e he) = _
  rw [← hμ]
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply measurable_fst hs,
    Measure.bind_apply (measurable_fst hs) hmB.aemeasurable]
  apply lintegral_congr
  intro y
  exact (Measure.map_apply measurable_prodMk_right (measurable_fst hs)).symm

private theorem castField_cancel {n m : ℕ} (a : n = m) (x : TorusField n) :
    castField a.symm (castField a x) = x := by
  subst m; rfl

private theorem castSite_cancel {n m : ℕ} (a : n = m) (x : TorusSite n) :
    castSite a.symm (castSite a x) = x := by
  subst m; rfl

/-- The product in the last link transfer is integrable in the posterior at every field. -/
public theorem reverseLinkDomain_of (h1 : Phi44.ConditionalLinkBounds.Stmt) (h2 : Phi44.ChainDomination.Stmt)
    (h3 : Phi44.ChainConsistency.Stmt) (h4 : Phi44.TransferMatrix.OneSitePotential.Stmt)
    (h5 : Phi44.SpinPotential.Regular.Stmt) (h6 : Phi44.TunedMass.Stmt) (h7 : Phi44.FlowDomain.Stmt) :
    Phi44.ReverseLinkDomain.Stmt := by
  obtain ⟨c, hc, h1⟩ := h1
  have hgPos : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := eventually_mem_nhdsWithin
  have hm := RevDom.setup_mono (RevDom.measurable_levels h6 h7) fun _ hh => hh.and hgPos
  filter_upwards [h1, hm] with kap h1 hm
  filter_upwards [h1, hm, eventually_ge_atTop 3] with b h1 hm hb3
  intro hb hodd
  let : NeZero b := ⟨hb.ne'⟩
  filter_upwards [h1 hb hodd, hm hb hodd, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ h1 hm hθ
  intro Q hQ hratio
  let : NeZero Q := ⟨hQ.ne'⟩
  filter_upwards [h1 Q hQ hratio, hm Q hQ hratio] with Cbar h1 hm
  filter_upwards [h1, hm] with K' h1 hm
  obtain ⟨C, hC, h1⟩ := h1
  have hgLow : ∀ᶠ g : ℝ in 𝓝[>] 0, Cbar * g < 1 := by
    have hcont : Continuous (fun g : ℝ => Cbar * g) := continuous_const.mul continuous_id
    have ht := hcont.tendsto 0
    change Tendsto (fun g : ℝ => Cbar * g) (𝓝 0) (𝓝 (Cbar * 0)) at ht
    rw [mul_zero] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [h1, hm, hgLow] with g h1 hm hgLow
  obtain ⟨hm, hg⟩ := hm
  intro T M hM Ch J hJ e d h F hF z v
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', hb, hQ⟩
  have hmass : 0 < 64 + Ch.mass := tuned_mass_pos (D := D) T M hM hb3 hθ hgLow
  have hspin := RevDom.spin_link_data h4 h5 (show 0 < Ch.g from hg) hmass (J 0) hJ.1
  have hMeas (i : ℕ) (hi : i ≤ Ch.M) (u : TorusSite (Ch.extSide i))
      (v : TorusSite (Ch.extSide (i + 1))) :
      Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) => J i p.1 p.2 u v) := by
    cases i with
    | zero => exact hspin.2 u v
    | succ j => exact hm T M hM J hJ j (Nat.lt_of_succ_le hi) u v
  have hBound (i : ℕ) (hi : i ≤ Ch.M) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z x u v, |J i z x u v| ≤ B := by
    cases i with
    | zero => exact ⟨64 / (64 + Ch.mass), div_nonneg (by norm_num) hmass.le, hspin.1⟩
    | succ j =>
      have hj : j < M := Nat.lt_of_succ_le hi
      let p := Ch.side_step j hj
      let Jl := fun z x => Matrix.of fun u v => J (j + 1) z (castField p.symm x) (castSite p.symm u) v
      refine ⟨C, hC.le, fun z x u v => ?_⟩
      have hbnd := (h1 T M hM j hj Jl (hJ.2 j hj) z (castSite p u) (castSite p u) v v).1 (castField p x)
      have he : Jl z (castField p x) (castSite p u) v = J (j + 1) z x u v :=
        congrArg₂ (fun x u => J (j + 1) z x u v) (castField_cancel p x) (castSite_cancel p u)
      exact ((congrArg abs he).symm.le.trans hbnd).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          (coercive_dist_nonneg _ _)) (by positivity))))
  have hDom (i : ℕ) (hi : i ≤ Ch.M) (z : TorusField (Ch.extSide (i + 1))) :
      IsProbabilityMeasure (Ch.stepLaw i hi z) ∧
        ∃ k : ℝ≥0∞, k < ∞ ∧ Ch.stepLaw i hi z ≤ k • Ch.extLaw i := by
    have hd := h2 b Q M (T.lam M) g hg i 0 (Nat.succ_le_succ hi) z
    have he : Ch.stepLawUp i 1 (Nat.succ_le_succ hi) z = Ch.stepLaw i hi z := by
      simp only [ObservationChain.stepLawUp, Measure.bind_dirac]
      rfl
    exact he ▸ hd
  exact RevDom.integrable_linkUp Ch J
    (fun i hi => (backward_marginal h3 b Q M (T.lam M) g hg i hi).1)
    (fun i hi => (backward_marginal h3 b Q M (T.lam M) g hg i hi).2)
    hDom hMeas hBound e d h F hF z v

end Phi44.Proofs
