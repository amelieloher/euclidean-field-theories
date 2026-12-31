module

public import Phi44.Statements.P1b.GaussianIBP
public import Phi44.Statements.P1b.MobilityLimit
public import Phi44.Statements.Foundations.P1b.Dynamics
public import Phi44.Statements.Foundations.P1b.Gradient
public import Phi44.Statements.S1314.Generator
public import Phi44.Statements.S1314.Kernel
public import Phi44.Proofs.P1.MobLim.Dynamic
public import Phi44.Proofs.P1.DynExist.Data
import Phi44.Proofs.P1.BL.ResponseNorm
import Phi44.Proofs.P1.BL.Scale
import Phi44.Proofs.P1.BL.Static
import Phi44.Proofs.P1.MobLim.Multiplier
import Phi44.Proofs.P1.MobLim.Spin
import Phi44.Proofs.Closed.ProofsCriticalLangevinStationaryReversible
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Approximate Gaussian integration by parts

Theorem E (paper lines 253–268, proof lines 5014–5060).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

private theorem inverse_mobility_eq {g : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {φ : ℝ → Ω → Field} {P : Measure Ω}
    (hreal : ∀ R > 0, (dynSymbol φ P R 0).im = 0)
    (hinf : symbolAtInfinity φ P 0 = 0)
    (hdyn : Tendsto (fun R : ℝ => alphaSymbol φ P R 0) atTop (𝓝 (dynInverseMobility φ P)))
    (hstatic : Tendsto (fun R : ℝ => (R : ℂ) ^ 2 * dynSymbol φ P R 0)
      atTop (𝓝 ((criticalMobility g)⁻¹ : ℂ))) :
    (criticalMobility g)⁻¹ = dynInverseMobility φ P := by
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hdyn
  have hh' : Tendsto (fun R : ℝ => (R : ℂ) ^ 2 * dynSymbol φ P R 0)
      atTop (𝓝 (dynInverseMobility φ P : ℂ)) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (MobLim.scaled_symbol_zero_eq_alpha (hreal R hR) hinf).symm
  have he := tendsto_nhds_unique hstatic hh'
  rw [← Complex.ofReal_inv] at he
  exact Complex.ofReal_injective he

private theorem expansion_gap {A a G : ℝ} (hG : 0 < G) (ha : 1 ≤ a)
    (he : |A - a - Real.log (4 / 3) / (8 * Real.pi ^ 2) * G| ≤
      Real.log (4 / 3) / (16 * Real.pi ^ 2) * G) : 1 < A := by
  let d := Real.log (4 / 3) / (16 * Real.pi ^ 2)
  have hd : 0 < d := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have he' := (abs_le.mp he).1
  have hcoef : Real.log (4 / 3) / (8 * Real.pi ^ 2) = 2 * d := by
    dsimp only [d]
    ring
  rw [hcoef] at he'
  have hp := mul_pos hd hG
  linarith only [he', hp, ha]

/-- The slow spectral estimate and both sharp static inequalities of Theorem E. -/
public theorem approxGaussianIBP_of
    (h1 : Phi44.MobilityEqLimit.Stmt) (h2 : Phi44.FreeStateLaw.Stmt)
    (h3 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt) (h4 : Phi44.CriticalPoint.Stmt)
    (h5 : Phi44.CriticalFlow.Stmt) (h6 : Phi44.TunedFlowExists.Stmt)
    (h7 : Phi44.CriticalGradientClosable.Stmt) (h8 : Phi44.CriticalSlowForm.Stmt)
    (h9 : Phi44.CriticalGenerator.Stmt) (h10 : Phi44.KernelZ4.Stmt)
    (h11 : Phi44.InfiniteVolume.Stmt) (_h12 : Phi44.Analyticity.Stmt)
    (_h13 : Phi44.SmallMomenta.Stmt) (h14 : Phi44.Mobility.Stmt)
    (h15 : Phi44.CriticalLangevinExists.Stmt) (h16 : Phi44.LatticeNoiseWithInitialField.Stmt) :
    Phi44.ApproxGaussianIBP.Stmt := by
  obtain ⟨D, hb, ⟨c, hc, Cg, hCg, hflow⟩, hex, hlim, ⟨Cw, hCw, hbounds⟩,
      ⟨_, _, hmob⟩, hexp⟩ :=
    DynExist.exists_setup (DynExist.setup_eventually_and h5
      (DynExist.setup_eventually_and h6 (DynExist.setup_eventually_and h11.1
        (DynExist.setup_eventually_and h11.2 (DynExist.setup_eventually_and h14.1 h14.2)))))
  have hb' : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  let d := Real.log (4 / 3) / (16 * Real.pi ^ 2)
  have hd : 0 < d := div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨δmob, hδmob, hstatMob⟩ := h1
  obtain ⟨δlaw, hδlaw, hlaw⟩ := DynExist.criticalLawWellDefined_of h4 h2 h3
  obtain ⟨δcrit, hδcrit, _, _, cIR, hcIR, hcrit⟩ := h4
  obtain ⟨δcl, hδcl, hclose⟩ := h7
  obtain ⟨δform, hδform, hform⟩ := h8
  obtain ⟨δgen, hδgen, hgen⟩ := h9
  obtain ⟨δker, hδker, hker⟩ := h10
  obtain ⟨δex, hδex, hexφ⟩ := h15
  obtain ⟨δstat, hδstat, hstat⟩ := criticalLangevinStationaryReversible
  have hi {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  have hw := (hi hδmob).and ((hi hδlaw).and ((hi hδcrit).and ((hi hδcl).and
    ((hi hδform).and ((hi hδgen).and ((hi hδker).and ((hi hδex).and ((hi hδstat).and
    ((hi zero_lt_one).and (hflow.and (hex.and (hlim.and (hbounds.and (hmob.and (hexp d hd)))))))))))))))
  obtain ⟨δ, hδ, hwin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hw
  refine ⟨2 * Cw * Cg * (1 + Real.log D.b), δ, hδ, fun g hg => ?_⟩
  obtain ⟨hgmob, hqlaw, hgcrit, hgcl, hgform, hggen, hgker, hgex, hgstat, hg₁,
    hflow, ⟨T⟩, hlim, hbounds, hmob, hexp⟩ := hwin hg
  obtain ⟨_, hfree, _, _, _, _, _, _, htrans, _, Ghat, hGhat, hIR⟩ :=
    hcrit g hgcrit.1 hgcrit.2.le
  obtain ⟨hμ, _, ⟨C, hC⟩, _, _⟩ := hform g hgform
  let instBLProbability : IsProbabilityMeasure (criticalLaw g) := hμ
  have hcl := hclose g hgcl
  have hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 (criticalLaw g) :=
    MobLim.spin_memLp_of_freeState (hfree (criticalMass g))
  obtain ⟨_, hη, hηlim⟩ := hstatMob g hgmob
  obtain ⟨Ω, mΩ, P, ξ, φ₀, hP, hξ, hφ₀, hind⟩ := h16 (criticalLaw g) hμ
  let instBLMeasurable : MeasurableSpace Ω := mΩ
  let instBLNoiseProbability : IsProbabilityMeasure P := hP
  obtain ⟨φ, _, hφ⟩ := (hexφ g hgex).2 Ω P ξ φ₀ hξ hφ₀ hind
  obtain ⟨_, hre, _, hcont, _, hInf, hzero⟩ := hlim T Ω P ξ φ hφ
  obtain ⟨_, hlimzero, _⟩ := hmob T Ω P ξ φ hφ
  have hband0 : (1 : ℝ) ∈ Icc (D.ell 0) (D.ell (0 + 1)) := by
    change (D.b : ℝ) ^ 0 ≤ 1 ∧ 1 ≤ (D.b : ℝ) ^ 1
    rw [pow_zero, pow_one]
    exact ⟨le_rfl, hb'.le⟩
  have hz : (0 : Fin 4 → ℝ) ∈ brillouinZone :=
    ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩
  have hgflow := (hflow.2 T).2.2.1
  have hgpos (m : ℕ) : 0 < T.critG m :=
    (div_pos hc (add_pos_of_pos_of_nonneg (inv_pos.mpr hg.1) (Nat.cast_nonneg m))).trans_le ((hgflow m).1)
  have hηgt : 1 < (criticalMobility g)⁻¹ := by
    rw [inverse_mobility_eq (fun R hr => (hre 0 R hr).2.2.2.1) hzero hlimzero (hηlim Ω P ξ φ hφ).2]
    exact expansion_gap (hgpos 0) ((hbounds T Ω P ξ φ hφ 0 hz).1 1 1 zero_lt_one le_rfl).2.2.2.2.1
      (hexp T Ω P ξ φ hφ 0 1 hband0)
  obtain ⟨_, hGenEx, _, hGen, _⟩ := hgen g hggen
  obtain ⟨_, hkDeriv, _, hKernel, _⟩ := hker g hgker Ω P ξ φ hφ
  have hStationary := ((hstat g hgstat).2 Ω P ξ φ hφ).1
  have hmult (R : ℝ) (hR : 0 < R) :=
    MobLim.slowCompression_critical_multiplier hR hφ hStationary htrans hcl hC hspin
      (fun t ht x => (hkDeriv t ht x).2)
      (fun t ht => ⟨fun x => ⟨((hKernel t ht).1 x).1, ((hKernel t ht).1 x).2.1⟩, (hKernel t ht).2⟩)
      hGenEx
      (fun F G U hU => (hGen Ω P ξ φ hφ F G (R ^ 2)⁻¹ (BL.invSquare_pos hR) U hU).2)
      hGhat hcIR hIR (hInf Ghat hGhat) (fun p => (hre p R hR).2.2.2.1)
      (fun p hn => ((hre p R hR).2.2.1).ne' (by rw [hn, Complex.zero_re]))
  refine ⟨hlaw g hqlaw.1 hqlaw.2.le, hη, hμ, hcl, fun F _ _ => BL.projection_domain hcl hC hspin F, ?_,
    fun _ _ _ hV hW => ⟨BL.centred_gradient_le hcl hC hspin hη hηgt hV hW,
      BL.gradient_project_le hη hV hW⟩, fun _ hc' => BL.centred_gradient_optimal hcl hC hspin hηgt hc',
    fun _ hc' => BL.gradient_project_optimal hspin hc'⟩
  intro R hR F hF V hV
  obtain ⟨m, hm⟩ := BL.mem_band D hb' hR
  have hRp := zero_lt_one.trans_le hR
  have hwall (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :
      responseSqNormZ4 φ P R p ≤ (Cw * T.critG m * R) ^ 2 :=
    ((hbounds T Ω P ξ φ hφ p hp).2.1 m R hm).1
  have hres : ‖BL.response hC (BL.invSquare_pos hRp)‖ ^ 2 ≤ (Cw * T.critG m * R) ^ 2 := by
    rw [BL.response_norm_eq_sup hC hmult hRp (fun r hr => (hcont r hr).2.1)
      (fun p _ => (hre p R hRp).2.2.2.2.2.2) (responseSqNormZ4 φ P R) (fun _ _ => rfl)
      (fun r hr p hp => by
        have h := (hbounds T Ω P ξ φ hφ p hp).1 r R hRp hr.le
        exact ⟨sub_nonneg.mpr h.2.2.1, h.2.2.2.1⟩)
      ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hwall p hp⟩]
    exact csSup_le ⟨_, 0, hz, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hwall p hp)
  exact BL.slow_gradient_le hcl hC D hb' hg.1 hg₁.2.le hR hCw.le hCg.le (hgpos m).le
    hm (hgflow m).2.1 hres hF hV

end Phi44.Proofs
