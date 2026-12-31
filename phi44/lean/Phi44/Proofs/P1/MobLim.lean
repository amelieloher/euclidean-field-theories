module

public import Phi44.Statements.P1b.MobilityLimit
public import Phi44.Statements.Foundations.P1b.Dynamics
public import Phi44.Statements.Foundations.P1b.Gradient
public import Phi44.Statements.S1314.Generator
public import Phi44.Statements.S1314.Kernel
public import Phi44.Proofs.P1.MobLim.Dynamic
import Phi44.Proofs.P1.DynExist.Setup
import Phi44.Proofs.P1.MobLim.MobilityValue
import Phi44.Proofs.P1.MobLim.Multiplier
import Phi44.Proofs.P1.MobLim.Spin
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The critical mobility is the dynamical zero-mode limit

The intermediate statement at paper line 270 follows from Steps 1–2 of
Theorem E, paper lines 5014–5054.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

/-- The mobility defined by the static quotient agrees with the limit of
the finite-length mobilities. -/
public theorem mobilityEqLimit_of
    (h1 : Phi44.CriticalPoint.Stmt) (h2 : Phi44.FlowStiffnessEq.Stmt)
    (h3 : Phi44.CriticalFlow.Stmt) (h4 : Phi44.TunedFlowExists.Stmt)
    (h5 : Phi44.CriticalGradientClosable.Stmt) (h6 : Phi44.CriticalSlowForm.Stmt)
    (h7 : Phi44.CriticalGenerator.Stmt) (h8 : Phi44.KernelZ4.Stmt)
    (h9 : Phi44.InfiniteVolume.Stmt) (h10 : Phi44.Analyticity.Stmt)
    (h11 : Phi44.SmallMomenta.Stmt) (h12 : Phi44.Mobility.Stmt)
    (h13 : Phi44.CriticalLangevinExists.Stmt) (h14 : Phi44.LatticeNoiseWithInitialField.Stmt)
    (h15 : Phi44.CriticalLangevinStationaryReversible.Stmt) : Phi44.MobilityEqLimit.Stmt := by
  obtain ⟨gD, hgD, hD⟩ := MobLim.dynamic_mobility h1 h2 h3 h4 h9 h10 h11 h12
  obtain ⟨D, _, ht, hlim, hbounds, hmob⟩ := DynExist.exists_setup
    (DynExist.setup_eventually_and h4 (DynExist.setup_eventually_and h9.1
      (DynExist.setup_eventually_and h9.2 h12.1)))
  obtain ⟨_, _, hbounds⟩ := hbounds
  obtain ⟨_, _, hmob⟩ := hmob
  obtain ⟨g1, hg1, _, _, c, hc, hpoint⟩ := h1
  obtain ⟨g5, hg5, hclose⟩ := h5
  obtain ⟨g6, hg6, hslow⟩ := h6
  obtain ⟨g7, hg7, hgen⟩ := h7
  obtain ⟨g8, hg8, hker⟩ := h8
  obtain ⟨g13, hg13, hex⟩ := h13
  obtain ⟨g15, hg15, hstat⟩ := h15
  have hi {r : ℝ} (hr : 0 < r) : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Ioo 0 r :=
    Ioo_mem_nhdsGT hr
  have hw := (hi hgD).and ((hi hg1).and ((hi hg5).and ((hi hg6).and
    ((hi hg7).and ((hi hg8).and ((hi hg13).and ((hi hg15).and
    (ht.and (hlim.and (hbounds.and hmob))))))))))
  obtain ⟨δ, hδ, hwin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hw
  refine ⟨δ, hδ, fun g hg => ?_⟩
  obtain ⟨hgD, hg1, hg5, hg6, hg7, hg8, hg13, hg15, ⟨T⟩, hlim, hbounds, hmob⟩ := hwin hg
  obtain ⟨_, hfree, _, _, _, _, _, _, htrans, _, Ghat, hGhat, hIR⟩ := hpoint g hg1.1 hg1.2.le
  obtain ⟨hμ, _, ⟨C, hC⟩, _, _⟩ := hslow g hg6
  let : IsProbabilityMeasure (criticalLaw g) := hμ
  have hspin := MobLim.spin_memLp_of_freeState (hfree (criticalMass g))
  have hcl := hclose g hg5
  obtain ⟨hobjects, hDyn⟩ := hD g hgD
  obtain ⟨_, hGenEx, _, hGen, _⟩ := hgen g hg7
  have identify (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field) (hφ : IsCriticalLangevin g ξ φ P) :
      criticalMobility g = (dynInverseMobility φ P)⁻¹ := by
    obtain ⟨_, hreal, _, hcont, _, hInf, _⟩ := hlim T Ω P ξ φ hφ
    obtain ⟨_, hzero, _⟩ := hmob T Ω P ξ φ hφ
    obtain ⟨_, hpos, hup, _⟩ := hDyn Ω P ξ φ hφ
    obtain ⟨_, hd, _, hK, _⟩ := hker g hg8 Ω P ξ φ hφ
    have hStationary := ((hstat g hg15).2 Ω P ξ φ hφ).1
    change mobility (criticalLaw g) = _
    apply MobLim.mobility_of_critical_multipliers hcl hC hspin
      (zero_lt_one.trans_le hpos) hzero (fun R hR => (hcont R hR).2.1)
    · intro R hR p hp
      exact ⟨zero_le_one.trans ((hbounds T Ω P ξ φ hφ p hp).1 R R hR le_rfl).2.2.2.2.1,
        hup p hp R hR⟩
    · intro R hR
      exact MobLim.slowCompression_critical_multiplier hR hφ hStationary htrans hcl hC hspin
        (fun t ht x => (hd t ht x).2)
        (fun t ht => ⟨fun x => ⟨((hK t ht).1 x).1, ((hK t ht).1 x).2.1⟩, (hK t ht).2⟩)
        hGenEx
        (fun F G U hU => (hGen Ω P ξ φ hφ F G (R ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hR)) U hU).2)
        hGhat hc hIR (hInf Ghat hGhat) (fun p => (hreal p R hR).2.2.2.1)
        (fun p hn => ((hreal p R hR).2.2.1).ne' (by rw [hn, Complex.zero_re]))
  refine ⟨hobjects, ?_, fun Ω _ P _ ξ φ hφ => ?_⟩
  · obtain ⟨Ω, mΩ, P, ξ, φ₀, hP, hξ, hφ₀, hind⟩ := h14 (criticalLaw g) hμ
    let : MeasurableSpace Ω := mΩ
    let : IsProbabilityMeasure P := hP
    obtain ⟨φ, _, hφ⟩ := (hex g hg13).2 Ω P ξ φ₀ hξ hφ₀ hind
    rw [identify Ω P ξ φ hφ]
    exact inv_pos.mpr (zero_lt_one.trans_le (hDyn Ω P ξ φ hφ).2.1)
  · obtain ⟨hsym, _, _, htend⟩ := hDyn Ω P ξ φ hφ
    refine ⟨hsym, ?_⟩
    rwa [identify Ω P ξ φ hφ, ← Complex.ofReal_inv, inv_inv]

end Phi44.Proofs
