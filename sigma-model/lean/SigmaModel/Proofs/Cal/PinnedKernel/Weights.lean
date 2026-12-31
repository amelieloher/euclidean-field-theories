module

public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Truncation.Smoothness
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Compact.FactorGuards.MeasurableExtension
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools

/-!
# Fibre weights for CalPinnedKernel
P2:L4672,L4898–4902. The chart guard permits every fixed assignment in the
closed residual disks. The free weights retain positivity at the centres.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.CalPinnedKernel

open Compact Cal

noncomputable section

variable {g : Grid} {n : ℕ}

theorem pinnedFill_free (B : Finset g.Y) (a : Config (fixedSites g B) n)
    (u : Config (freeSites g B) n) (x : freeSites g B) :
    pinnedFill B u a x = u x := by
  simp [pinnedFill, x.property]

theorem pinnedFill_fixed (B : Finset g.Y) (a : Config (fixedSites g B) n)
    (u : Config (freeSites g B) n) (x : fixedSites g B) :
    pinnedFill B u a x = a x := by
  have hx : x.val ∉ freeSites g B := (Finset.mem_sdiff.mp x.property).2
  simp [pinnedFill, hx]

theorem continuous_pinnedFill (B : Finset g.Y) :
    Continuous (fun p : Config (fixedSites g B) n × Config (freeSites g B) n =>
      pinnedFill B p.2 p.1) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ freeSites g B
  · simp only [pinnedFill, dite_eq_left hx]
    exact (continuous_apply _).comp continuous_snd
  · simp only [pinnedFill, dite_eq_right hx]
    exact (continuous_apply _).comp continuous_fst

structure Input (g : Grid) (n : ℕ) where
  φ : ℝ → ℝ
  t : Tests
  b : ℝ
  U : Config g.X n → ℝ
  S : Config g.Y n → Config g.X n
  Z : Config g.X n × Config g.Y n → ℝ
  valid : t.Valid
  continuousU : ContinuousOn U (chart t.τ)
  continuousS : ContinuousOn S (chart t.τ)
  continuousZ : ContinuousOn Z (chart t.τ ×ˢ chart t.τ)
  positiveZ : ∀ q ∈ chart t.τ, ∀ V ∈ chart t.τ, 0 < Z (q,V)
  nonzeroMean : ∀ q : Config g.X n, q ∈ chart t.τ → ∀ y, g.mean φ q y ≠ 0
  chartGuard : ∀ V ∈ chart t.τ, ∀ q,
    (∀ x, residualChord q (S V) x ≤ 2 * t.σ) → q ∈ chart t.τ

namespace Input

variable (I : Input g n) (B : Finset g.Y)

abbrev Fixed := Config (fixedSites g B) n
abbrev Free := Config (freeSites g B) n
abbrev Params := Config g.Y n × Fixed (n := n) B

def good : Set (Params (n := n) B) :=
  {p | p.1 ∈ chart I.t.τ ∧ pinnedAdmissible B I.t I.S p.1 p.2}

abbrev weight (p : Params (n := n) B) (u : Free (n := n) B) : ℝ :=
  pinnedWeight B I.φ I.t I.b I.U I.S I.Z p.1 p.2 u

def freeFactor (F : Finset g.X) (z : Config g.X n × Config g.Y n) : ℝ :=
  Real.exp (-I.b * (I.U z.1 + g.Wzero I.φ z.1 z.2 + I.t.Dres z.1 (I.S z.2))) *
    I.Z z * ∏ x ∈ F, I.t.ξ (residualChord z.1 (I.S z.2) x)

private theorem continuousOn_freeFactor (F : Finset g.X) :
    ContinuousOn (I.freeFactor F) (chart I.t.τ ×ˢ chart I.t.τ) := by
  let D : Set (Config g.X n × Config g.Y n) := chart I.t.τ ×ˢ chart I.t.τ
  have hU : ContinuousOn (fun z => I.U z.1) D :=
    I.continuousU.comp continuous_fst.continuousOn fun _ hz => hz.1
  have hS : ContinuousOn (fun z => I.S z.2) D :=
    I.continuousS.comp continuous_snd.continuousOn fun _ hz => hz.2
  have hres (x : g.X) : ContinuousOn (fun z => residualChord z.1 (I.S z.2) x) D := by
    unfold residualChord
    have hq : Continuous (fun z : Config g.X n × Config g.Y n => (z.1 x : Amb n)) :=
      continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    have hread : Continuous (fun q : Config g.X n => (q x : Amb n)) :=
      continuous_subtype_val.comp (continuous_apply x)
    have hcentre : ContinuousOn (fun z : Config g.X n × Config g.Y n =>
        (I.S z.2 x : Amb n)) D := hread.comp_continuousOn hS
    exact (hq.continuousOn.sub hcentre).norm
  have hn (y : g.Y) : ContinuousOn (fun z => g.noiseChord I.φ z.1 z.2 y) D := by
    have hm : Continuous (fun z : Config g.X n × Config g.Y n => g.mean I.φ z.1 y) := by
      unfold Grid.mean
      refine continuous_finsetSum _ fun x _ => (continuous_const (y := g.Q I.φ y x)).smul ?_
      exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    have hv : Continuous (fun z : Config g.X n × Config g.Y n => (z.2 y : Amb n)) :=
      continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
    unfold Grid.noiseChord hat
    exact (hv.continuousOn.sub ((hm.norm.continuousOn.inv₀ fun z hz =>
      norm_ne_zero_iff.mpr (I.nonzeroMean z.1 hz.1 y)).smul hm.continuousOn)).norm
  have hW : ContinuousOn (fun z => g.Wzero I.φ z.1 z.2) D :=
    continuousOn_finsetSum _ fun y _ => ((hn y).pow 2).div_const 2
  have hD : ContinuousOn (fun z => I.t.Dres z.1 (I.S z.2)) D :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun x _ =>
      (CompactLaws.continuous_penalty _ _).comp_continuousOn (hres x))
  unfold freeFactor
  exact ((continuousOn_const.mul ((hU.add hW).add hD)).rexp.mul I.continuousZ).mul
    (continuousOn_finsetProd _ fun x _ =>
      (CompactTestSmoothness.proof I.t I.valid).1.continuous.comp_continuousOn (hres x))

theorem measurableSet_good : MeasurableSet (I.good B) := by
  have hC := (CompactLaws.isOpen_chart I.t.τ :
    IsOpen (chart I.t.τ : Set (Config g.Y n))).measurableSet
  have hS : Measurable (fun V : Config g.Y n =>
      (chart I.t.τ : Set (Config g.Y n)).indicator
        (fun V x => (I.S V x : Amb n)) V) := by
    apply FactorGuards.measurable_indicator_of_continuousOn hC
    exact (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x)).comp_continuousOn I.continuousS
  let T := (chart I.t.τ : Set (Config g.Y n)).indicator (fun V x => (I.S V x : Amb n))
  have he : I.good B = (Prod.fst ⁻¹' chart I.t.τ) ∩
      ⋂ x : fixedSites g B, {p : Params (n := n) B |
        ‖(p.2 x : Amb n) - T p.1 x.val‖ ≤ 2 * I.t.σ} := by
    ext p
    by_cases hp : p.1 ∈ chart I.t.τ <;> simp [good, pinnedAdmissible, T, hp]
  rw [he]
  exact (hC.preimage measurable_fst).inter (MeasurableSet.iInter fun x =>
    measurableSet_le
      (((measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_snd)).sub
        ((measurable_pi_apply x.val).comp (hS.comp measurable_fst))).norm) measurable_const)

def density (p : Params (n := n) B) (u : Free (n := n) B) : ℝ≥0∞ := by
  classical
  exact if p ∈ I.good B then ENNReal.ofReal (I.weight B p u) else 1

theorem measurable_density : Measurable (Function.uncurry (I.density B)) := by
  classical
  let D : Set (Config g.X n × Config g.Y n) := chart I.t.τ ×ˢ chart I.t.τ
  have hD : MeasurableSet D :=
    (CompactLaws.isOpen_chart _).measurableSet.prod (CompactLaws.isOpen_chart _).measurableSet
  let F (z : Params (n := n) B × Free (n := n) B) := (pinnedFill B z.2 z.1.2, z.1.1)
  have hF : Continuous F :=
    ((continuous_pinnedFill B).comp (continuous_fst.snd.prodMk continuous_snd)).prodMk
      continuous_fst.fst
  have hW := ((FactorGuards.measurable_indicator_of_continuousOn hD
    (I.continuousOn_freeFactor (freeSites g B))).comp hF.measurable).ennreal_ofReal
  have he : Function.uncurry (I.density B) = fun z =>
      if z.1 ∈ I.good B then ENNReal.ofReal (D.indicator (I.freeFactor (freeSites g B)) (F z))
        else 1 := by
    funext z
    simp only [Function.uncurry, density]
    split_ifs with hz
    · have hV := hz.1
      by_cases hq : pinnedFill B z.2 z.1.2 ∈ chart I.t.τ
      · rw [Set.indicator_of_mem (show F z ∈ D from ⟨hq,hV⟩)]
        simp only [pinnedWeight, hq, ite_true]
        rfl
      · rw [Set.indicator_of_notMem (show F z ∉ D from fun h => hq h.1)]
        simp only [pinnedWeight, hq, ite_false]
    · rfl
  rw [he]
  exact hW.ite ((I.measurableSet_good B).preimage measurable_fst) measurable_const

theorem sigma_pos : 0 < I.t.σ := I.valid.2.2.2.2.2.2.2.2.2.2.1

private theorem continuous_freeChord (p : Params (n := n) B) (x : freeSites g B) :
    Continuous (fun u : Free (n := n) B =>
      ‖(u x : Amb n) - (I.S p.1 x.val : Amb n)‖) := by
  exact ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm

private theorem weight_zero_of_freeChord (p : Params (n := n) B) (u : Free (n := n) B)
    (x : freeSites g B) (hx : 2 * I.t.σ < ‖(u x : Amb n) - (I.S p.1 x.val : Amb n)‖) :
    I.weight B p u = 0 := by
  have hz : I.t.ξ (residualChord (pinnedFill B u p.2) (I.S p.1) x.val) = 0 := by
    rw [residualChord, pinnedFill_free]
    by_contra hn
    exact hx.not_ge (HistoryObservationKernel.residual_le_of_xi_ne_zero I.t I.sigma_pos hn)
  unfold weight pinnedWeight
  dsimp only
  split_ifs
  · rw [Finset.prod_eq_zero x.property hz, mul_zero]
  · rfl

private theorem chart_pinnedFill (p : Params (n := n) B) (hp : p ∈ I.good B)
    (u : Free (n := n) B)
    (hu : ∀ x : freeSites g B, ‖(u x : Amb n) - (I.S p.1 x.val : Amb n)‖ ≤ 2 * I.t.σ) :
    pinnedFill B u p.2 ∈ chart I.t.τ := by
  apply I.chartGuard p.1 hp.1
  intro x
  by_cases hx : x ∈ freeSites g B
  · change residualChord (pinnedFill B u p.2) (I.S p.1) (⟨x,hx⟩ : freeSites g B).val ≤ _
    rw [residualChord, pinnedFill_free]
    exact hu ⟨x,hx⟩
  · have hx' : x ∈ fixedSites g B := by simp [fixedSites,hx]
    rw [residualChord, pinnedFill_fixed B p.2 u ⟨x,hx'⟩]
    exact hp.2 ⟨x,hx'⟩

private theorem continuous_weight (p : Params (n := n) B) (hp : p ∈ I.good B) :
    Continuous (I.weight B p) := by
  let F (u : Free (n := n) B) := (pinnedFill B u p.2, p.1)
  let D : Set (Config g.X n × Config g.Y n) := chart I.t.τ ×ˢ chart I.t.τ
  have hF : Continuous F :=
    ((continuous_pinnedFill B).comp (continuous_const.prodMk continuous_id)).prodMk
      continuous_const
  have hD : IsOpen (F ⁻¹' D) :=
    ((CompactLaws.isOpen_chart _).prod (CompactLaws.isOpen_chart _)).preimage hF
  have hc : ContinuousOn (I.weight B p) (F ⁻¹' D) :=
    ((I.continuousOn_freeFactor (freeSites g B)).comp hF.continuousOn (fun _ h => h)).congr
      (fun u hu => by
        have hq : pinnedFill B u p.2 ∈ chart I.t.τ := (show F u ∈ D from hu).1
        simp only [pinnedWeight, hq, ite_true]
        rfl)
  refine continuous_iff_continuousAt.mpr fun u => ?_
  by_cases hu : ∀ x : freeSites g B, ‖(u x : Amb n) - (I.S p.1 x.val : Amb n)‖ ≤ 2 * I.t.σ
  · have hq := I.chart_pinnedFill B p hp u hu
    exact hc.continuousAt (hD.mem_nhds (show F u ∈ D from ⟨hq,hp.1⟩))
  · push Not at hu
    obtain ⟨x,hx⟩ := hu
    apply continuousAt_const (y := (0 : ℝ)) |>.congr_of_eventuallyEq
    have ho := isOpen_lt (continuous_const (y := 2 * I.t.σ)) (I.continuous_freeChord B p x)
    filter_upwards [ho.mem_nhds hx] with v hv
    exact I.weight_zero_of_freeChord B p v x hv

theorem weight_nonneg (p : Params (n := n) B) (hp : p ∈ I.good B)
    (u : Free (n := n) B) : 0 ≤ I.weight B p u := by
  unfold weight pinnedWeight
  dsimp only
  split_ifs with hq
  · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) (I.positiveZ _ hq _ hp.1).le)
      (Finset.prod_nonneg fun x _ => ?_)
    unfold Tests.ξ
    split_ifs <;> positivity
  · exact le_rfl

theorem fibre_integral (hn : 0 < n) (p : Params (n := n) B) (hp : p ∈ I.good B) :
    let ν := productUnif (freeSites g B) n
    Integrable (I.weight B p) ν ∧ 0 < ∫ u, I.weight B p u ∂ν := by
  let ν := productUnif (freeSites g B) n
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  have hc := I.continuous_weight B p hp
  have hi : Integrable (I.weight B p) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (I.weight_nonneg B p hp) hi).mpr ?_⟩
  let u₀ : Free (n := n) B := fun x => I.S p.1 x.val
  have hq := I.chart_pinnedFill B p hp u₀ (fun x => by simp [u₀, I.sigma_pos.le])
  have hpos : 0 < I.weight B p u₀ := by
    simp only [pinnedWeight, hq, ite_true]
    refine mul_pos (mul_pos (Real.exp_pos _) (I.positiveZ _ hq _ hp.1))
      (Finset.prod_pos fun x hx => ?_)
    rw [residualChord, pinnedFill_free B p.2 u₀ ⟨x,hx⟩]
    have hs : (0 : ℝ) < 2 * I.t.σ ^ 2 := by have := I.sigma_pos; positivity
    simp [u₀, Tests.ξ, hs, Real.exp_pos]
  have hsupp : u₀ ∈ ν.support := by
    rw [(Bg.SphereUniformSupport.proof n hn).2 (ι := freeSites g B)]
    trivial
  have hset : IsOpen {u | 0 < I.weight B p u} := isOpen_lt continuous_const hc
  exact ((Measure.mem_support_iff_forall u₀).mp hsupp _ (hset.mem_nhds hpos)).trans_le
    (measure_mono fun u hu => (show 0 < I.weight B p u from hu).ne')

theorem density_mass (hn : 0 < n) (p : Params (n := n) B) :
    let m := ((productUnif (freeSites g B) n).withDensity (I.density B p)) Set.univ
    m ≠ 0 ∧ m ≠ ∞ := by
  classical
  let ν := productUnif (freeSites g B) n
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  change (ν.withDensity (I.density B p)) univ ≠ 0 ∧
    (ν.withDensity (I.density B p)) univ ≠ ∞
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  by_cases hp : p ∈ I.good B
  · simp only [density, hp, ite_true]
    obtain ⟨hi,hp'⟩ := I.fibre_integral B hn p hp
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (I.weight_nonneg B p hp))]
    exact ⟨(ENNReal.ofReal_pos.mpr hp').ne', ENNReal.ofReal_ne_top⟩
  · simp [density, hp]

end Input
end
end SigmaModel.CalPinnedKernel
