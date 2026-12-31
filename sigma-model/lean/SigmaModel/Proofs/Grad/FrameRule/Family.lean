module

public import SigmaModel.Proofs.Grad.FrameRule.BlockMean
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# GradNormalizedWallLimit: smoothness of the weight near the field (P2:L3079, P2:L3188)

The objects at the given coarse field, the openness of the region where the weight is smooth and
the smoothness in the ambient coarse field and the cut coordinates jointly.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}

/-- What is used of the input, apart from the field. -/
structure Facts (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) : Prop where
  frame : ∀ x, ‖D.pred V x‖ = 1
  tangent : ∀ x a, inner ℝ (D.pred V x) (e x a) = 0
  valid : D.tests.Valid
  b_pos : 0 < D.b
  smoothU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  smoothZ : Hist.SmoothOn D.Z D.HistoryDomain
  posZ : ∀ r ∈ D.HistoryDomain, 0 < D.Z r
  measZ : Measurable D.Z
  centres : ∃ s, g.LocalCentres D.tests.τ s D.centres

namespace Facts

variable (F : Facts D V e)
include F

theorem tau_pos : 0 < D.tests.τ := F.valid.2.2.2.2.1

theorem tau_lt : D.tests.τ < 1 := F.valid.2.2.2.2.2.1

theorem sigma_pos : 0 < D.tests.σ := F.valid.2.2.2.2.2.2.2.2.2.2.1

end Facts

/-! ## The given field -/

@[expose] def coarseA (V : Config g.Y (d+1)) : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1))

theorem hat_coarseA (Y : g.Y) : hat (coarseA V Y) = (V Y : Amb (d+1)) := by
  rw [coarseA, hat, norm_eq_of_mem_sphere, inv_one, one_smul]

theorem predA_coarseA (x : g.X) : predA D (coarseA V) x = g.predict D.φ D.incoming.K V x := by
  simp only [predA, Grid.predict, hat_coarseA]

theorem baseA_coarseA (x : g.X) : baseA D (coarseA V) x = D.pred V x := by
  rw [baseA, predA_coarseA]
  rfl

theorem frameA_coarseA (F : Facts D V e) (x : g.X) :
    frameA D V e (coarseA V) x = (e x).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun a => ?_
  rw [transport_frameA, baseA_coarseA]
  exact ConditionalFrameTransport.transport_self (F.tangent x a)

theorem centA_coarseA (x : g.X) :
    centA D (coarseA V) x = (D.centres V x : Amb (d+1)) :=
  CompactLocalCentres.normalizedExtension_coe
    (fun V' => (D.centres V' x : Amb (d+1))) V

theorem qA_coarseA (F : Facts D V e) (E : Frame d g.X) (hE : ∀ x, E x = e x)
    (z : EuclidCoords g.X d) : qA D V e (coarseA V) (cutA D z) = D.q V E z := by
  funext x
  simp only [qA, ConditionalData.q, baseA_coarseA, frameA_coarseA F, spinAt, hE, cutA,
    LinearIsometry.coe_toContinuousLinearMap]

theorem good_coarseA (F : Facts D V e) (hV : V ∈ chart D.tests.τ)
    (hclose : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ
      < D.tests.τ/32) : Good D V (coarseA V) where
  chart := by
    have h : ∀ Y, coarseA V Y ≠ 0 := fun Y => ne_zero_of_mem_unit_sphere (V Y)
    refine ⟨h, ?_⟩
    have : (fun Y => unitSpin (coarseA V Y) (h Y)) = V := by
      funext Y
      exact Subtype.ext (hat_coarseA Y)
    rwa [this]
  pred x h := by
    have h1 : D.pred V x = 0 := by
      rw [← baseA_coarseA, baseA, h, hat, smul_zero]
    have h2 := F.frame x
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  antipode x := by
    rw [baseA_coarseA, real_inner_self_eq_norm_sq, F.frame]
    norm_num
  close x := by
    rw [centA_coarseA, baseA_coarseA]
    exact hclose x

theorem exists_cutA {ζ : g.X → Amb d} (hζ : ζ ∈ cutRange D) :
    ∃ z : EuclidCoords g.X d, cutA D z = ζ := by
  have h : ∀ x, ∃ w : Amb d, cutCoord D.trunc D.tests.τ w = ζ x := by
    intro x
    obtain ⟨w, _, hw⟩ := hζ x (mem_univ _)
    exact ⟨w, hw⟩
  choose w hw using h
  refine ⟨fun p => w p.1 p.2, funext fun x => ?_⟩
  have : euclidSite (fun p : g.X × Fin d => w p.1 p.2) x = w x := by
    ext i
    simp [euclidSite]
  rw [cutA, this, hw]

/-! ## Openness -/

theorem contDiffAt_qA {u : g.Y → Amb (d+1)} (h : Good D V u) (x : g.X)
    {ζ : g.X → Amb d} (hz : ‖ζ x‖ < 1) :
    ContDiffAt ℝ 1 (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => qA D V e p.1 p.2 x)
      (u, ζ) := by
  have hne : ∀ Y, u Y ≠ 0 := fun Y => h.chart.1 Y
  have hb : ContDiffAt ℝ 1 (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => baseA D p.1 x)
      (u, ζ) :=
    ContDiffAt.comp (g := fun v => baseA D v x) (f := Prod.fst) (u, ζ)
      (contDiffAt_baseA hne (h.pred x)) contDiffAt_fst
  have hF : ContDiffAt ℝ 1 (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => frameA D V e p.1 x)
      (u, ζ) :=
    ContDiffAt.comp (g := fun v => frameA D V e v x) (f := Prod.fst) (u, ζ)
      (contDiffAt_frameA h x) contDiffAt_fst
  have hζ : ContDiffAt ℝ 1 (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => p.2 x) (u, ζ) :=
    contDiffAt_pi.1 contDiffAt_snd x
  have h1 : 1 - ‖ζ x‖^2 ≠ 0 := by
    have := pow_lt_one₀ (norm_nonneg (ζ x)) hz two_ne_zero
    linarith
  exact (((contDiffAt_const.sub (hζ.norm_sq ℝ)).sqrt h1).smul hb).add (hF.clm_apply hζ)

theorem contDiffAt_meanA {u : g.Y → Amb (d+1)} (h : Good D V u) {ζ : g.X → Amb d}
    (hz : ∀ x, ‖ζ x‖ < 1) (Y : g.Y) :
    ContDiffAt ℝ 1 (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) =>
      meanA D (qA D V e p.1 p.2) Y) (u, ζ) :=
  ContDiffAt.sum fun x _ => (contDiffAt_qA h x (hz x)).const_smul _

theorem eventually_goodPair (F : Facts D V e) {u : g.Y → Amb (d+1)} {ζ : g.X → Amb d}
    (h : GoodPair D V e u ζ) :
    ∀ᶠ p : (g.Y → Amb (d+1)) × (g.X → Amb d) in 𝓝 (u, ζ), GoodPair D V e p.1 p.2 := by
  obtain ⟨s, hS⟩ := F.centres
  have hne : ∀ Y, u Y ≠ 0 := fun Y => h.good.chart.1 Y
  have hfst : Tendsto Prod.fst (𝓝 (u, ζ)) (𝓝 u) := continuous_fst.tendsto _
  have h1 : ∀ᶠ v in 𝓝 u, v ∈ ambientChart (chart D.tests.τ) :=
    (CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart _)).mem_nhds h.good.chart
  have h2 : ∀ᶠ v in 𝓝 u, ∀ x, predA D v x ≠ 0 := eventually_all.2 fun x =>
    (contDiffAt_predA hne x).continuousAt.eventually_ne (h.good.pred x)
  have h3 : ∀ᶠ v in 𝓝 u, ∀ x, 1 + inner ℝ (D.pred V x) (baseA D v x) ≠ 0 :=
    eventually_all.2 fun x =>
      (continuousAt_const.add (continuousAt_const.inner
        (contDiffAt_baseA hne (h.good.pred x)).continuousAt)).eventually_ne (h.good.antipode x)
  have h4 : ∀ᶠ v in 𝓝 u, ∀ x,
      ‖centA D v x - baseA D v x‖ + 2*D.tests.σ < D.tests.τ/32 := eventually_all.2 fun x =>
    (((contDiffAt_centA hS F.tau_pos h.good.chart x).continuousAt.sub
      (contDiffAt_baseA hne (h.good.pred x)).continuousAt).norm.add
        continuousAt_const).eventually_lt_const (h.good.close x)
  have h5 : ∀ᶠ p : (g.Y → Amb (d+1)) × (g.X → Amb d) in 𝓝 (u, ζ), ∀ x, ‖p.2 x‖ < 1 :=
    eventually_all.2 fun x =>
      (((continuous_apply x).comp continuous_snd).norm.tendsto (u, ζ)).eventually_lt_const
        (h.small x)
  have h6 : ∀ᶠ p : (g.Y → Amb (d+1)) × (g.X → Amb d) in 𝓝 (u, ζ),
      qA D V e p.1 p.2 ∈ ambientChart (chart D.tests.τ) := by
    have hc : ContinuousAt (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => qA D V e p.1 p.2)
        (u, ζ) :=
      continuousAt_pi.2 fun x => (contDiffAt_qA h.good x (h.small x)).continuousAt
    exact hc.preimage_mem_nhds ((CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart _)).mem_nhds h.chart)
  have h7 : ∀ᶠ p : (g.Y → Amb (d+1)) × (g.X → Amb d) in 𝓝 (u, ζ),
      ∀ Y, (∃ x, g.Q D.φ Y x ≠ 0) → meanA D (qA D V e p.1 p.2) Y ≠ 0 := by
    refine eventually_all.2 fun Y => ?_
    by_cases hY : ∃ x, g.Q D.φ Y x ≠ 0
    · filter_upwards [(contDiffAt_meanA h.good h.small Y).continuousAt.eventually_ne
        (h.mean Y hY)] with p hp _
      exact hp
    · exact Eventually.of_forall fun _ h => (hY h).elim
  filter_upwards [hfst.eventually h1, hfst.eventually h2, hfst.eventually h3,
    hfst.eventually h4, h5, h6, h7] with p p1 p2 p3 p4 p5 p6 p7
  exact ⟨⟨p1, p2, p3, p4⟩, p5, p6, p7⟩

/-! ## The weight: each factor, over an arbitrary parameter space -/

section Factors

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

private theorem contDiffAt_comp_chart {X : Type*} [Fintype X] {n : ℕ} {s : Set (Config X n)}
    (hs : IsOpen s) {f : Config X n → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart s))
    {q : P → X → Amb n} (hq : ContDiffAt ℝ 1 q p) (hmem : q p ∈ ambientChart s) :
    ContDiffAt ℝ 1 (fun a => normalizedExtension f (q a)) p := by
  have h1le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  exact ContDiffAt.comp (g := normalizedExtension f) (f := q) p
    ((hf.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ hs).mem_nhds hmem)).of_le
      h1le) hq

private theorem contDiffAt_hat_comp {n : ℕ} {f : P → Amb n} (hf : ContDiffAt ℝ 1 f p)
    (h : f p ≠ 0) : ContDiffAt ℝ 1 (fun a => hat (f a)) p :=
  ContDiffAt.comp (g := hat) (f := f) p (contDiffAt_hat_ne h) hf

private theorem contDiffAt_wzA {w : P → g.Y → Amb (d+1)} {q : P → g.X → Amb (d+1)}
    (hw : ContDiffAt ℝ 1 w p) (hq : ContDiffAt ℝ 1 q p) (hw0 : ∀ Y, w p Y ≠ 0)
    (hm : ∀ Y, (∃ x, g.Q D.φ Y x ≠ 0) → meanA D (q p) Y ≠ 0) :
    ContDiffAt ℝ 1 (fun a => wzA D (w a) (q a)) p := by
  refine ContDiffAt.sum fun Y _ => ?_
  have hu := contDiffAt_hat_comp (contDiffAt_pi.1 hw Y) (hw0 Y)
  have hm' : ContDiffAt ℝ 1 (fun a => hat (meanA D (q a) Y)) p := by
    by_cases hY : ∃ x, g.Q D.φ Y x ≠ 0
    · have h1 : ContDiffAt ℝ 1 (fun a => meanA D (q a) Y) p :=
        ContDiffAt.sum fun x _ => (contDiffAt_pi.1 hq x).const_smul _
      exact contDiffAt_hat_comp h1 (hm Y hY)
    · have h0 : ∀ a, meanA D (q a) Y = 0 := by
        intro a
        refine Finset.sum_eq_zero fun x _ => ?_
        have hQx : g.Q D.φ Y x = 0 := not_not.1 fun h => hY ⟨x, h⟩
        rw [hQx, zero_smul]
      simp only [h0]
      exact contDiffAt_const
  exact ((hu.sub hm').norm_sq ℝ).div_const 2

private theorem contDiffAt_quad {H : P → g.X → Amb d →L[ℝ] Amb (d+1)} {ζ : P → g.X → Amb d}
    (hH : ∀ x, ContDiffAt ℝ 1 (fun a => H a x) p) (hζ : ContDiffAt ℝ 1 ζ p) :
    ContDiffAt ℝ 1 (fun a => D.quad (fun x => H a x) (ζ a)) p := by
  have h : ∀ x, ContDiffAt ℝ 1 (fun a => H a x (ζ a x)) p :=
    fun x => (hH x).clm_apply (contDiffAt_pi.1 hζ x)
  refine ContDiffAt.div_const (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_) 2
  exact contDiffAt_const.mul ((h x).inner ℝ (h y))

private theorem contDiffAt_logs {ζ : P → g.X → Amb d} (hζ : ContDiffAt ℝ 1 ζ p)
    (h : ∀ x, ‖ζ p x‖ < 1) :
    ContDiffAt ℝ 1 (fun a => ∑ x, Real.log (1 - ‖ζ a x‖^2)) p := by
  refine ContDiffAt.sum fun x _ => ?_
  have h1 : 1 - ‖ζ p x‖^2 ≠ 0 := by
    have := pow_lt_one₀ (norm_nonneg (ζ p x)) (h x) two_ne_zero
    linarith
  exact (contDiffAt_const.sub ((contDiffAt_pi.1 hζ x).norm_sq ℝ)).log h1

private theorem contDiffAt_nZ (F : Facts D V e) {w : P → g.Y → Amb (d+1)}
    {q : P → g.X → Amb (d+1)} (hw : ContDiffAt ℝ 1 w p) (hq : ContDiffAt ℝ 1 q p)
    (hwm : w p ∈ ambientChart (chart D.tests.τ))
    (hqm : q p ∈ ambientChart (chart D.tests.τ)) :
    ContDiffAt ℝ 1 (fun a => nZ D (w a) (q a)) p := by
  have hjoin : ContDiffAt ℝ 1 (fun a => Sum.elim (q a) (w a)) p := by
    refine contDiffAt_pi.2 fun i => ?_
    cases i with
    | inl x => exact contDiffAt_pi.1 hq x
    | inr Y => exact contDiffAt_pi.1 hw Y
  have hall : ∀ i, Sum.elim (q p) (w p) i ≠ 0 := by
    rintro (x | Y)
    · exact hqm.1 x
    · exact hwm.1 Y
  have hmem : Sum.elim (q p) (w p) ∈ ambientChart (splitState ⁻¹' D.HistoryDomain) := by
    refine ⟨hall, hqm.2, ?_⟩
    have h4 : (fun Y => unitSpin (w p Y) (hwm.1 Y)) ∈ chart (4 * D.tests.τ) := fun b =>
      (hwm.2 b).trans_le (by linarith [F.tau_pos])
    exact h4
  have hopen : IsOpen (splitState ⁻¹' D.HistoryDomain :
      Set (Config (g.X ⊕ g.Y) (d+1))) := by
    refine IsOpen.preimage ?_ ((CompactLocalCentres.isOpen_chart _).prod
      (CompactLocalCentres.isOpen_chart _))
    exact (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
      (continuous_pi fun Y => continuous_apply (Sum.inr Y))
  exact contDiffAt_comp_chart hopen F.smoothZ hjoin hmem

private theorem contDiffAt_weight (F : Facts D V e) {Ft : Config g.X (d+1) → ℝ}
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    {w : P → g.Y → Amb (d+1)} {q : P → g.X → Amb (d+1)} {ζ : P → g.X → Amb d}
    {H : P → g.X → Amb d →L[ℝ] Amb (d+1)}
    (hw : ContDiffAt ℝ 1 w p) (hq : ContDiffAt ℝ 1 q p) (hζ : ContDiffAt ℝ 1 ζ p)
    (hH : ∀ x, ContDiffAt ℝ 1 (fun a => H a x) p)
    (hwm : w p ∈ ambientChart (chart D.tests.τ))
    (hqm : q p ∈ ambientChart (chart D.tests.τ)) (hsmall : ∀ x, ‖ζ p x‖ < 1)
    (hm : ∀ Y, (∃ x, g.Q D.φ Y x ≠ 0) → meanA D (q p) Y ≠ 0) :
    ContDiffAt ℝ 1 (fun a => normalizedExtension Ft (q a) *
      Real.exp (-D.b * (normalizedExtension D.incoming.U (q a) + wzA D (w a) (q a)) +
        D.b * D.quad (fun x => H a x) (ζ a) - (∑ x, Real.log (1 - ‖ζ a x‖^2)) / 2) *
      nZ D (w a) (q a)) p := by
  have hFq := contDiffAt_comp_chart isOpen_univ hFt hq ⟨hqm.1, mem_univ _⟩
  have hUq := contDiffAt_comp_chart (CompactLocalCentres.isOpen_chart _) F.smoothU hq hqm
  have hwz := contDiffAt_wzA (D := D) hw hq hwm.1 hm
  have hquad := contDiffAt_quad (D := D) hH hζ
  have hlog := contDiffAt_logs hζ hsmall
  have hZ := contDiffAt_nZ F hw hq hwm hqm
  exact (hFq.mul (((contDiffAt_const.mul (hUq.add hwz)).add
    (contDiffAt_const.mul hquad)).sub (hlog.div_const 2)).exp).mul hZ

end Factors

theorem contDiffAt_baseB (F : Facts D V e) {Ft : Config g.X (d+1) → ℝ}
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    {u : g.Y → Amb (d+1)} {ζ : g.X → Amb d} (h : GoodPair D V e u ζ) :
    ContDiffAt ℝ 1 (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => baseB D V e Ft p.1 p.2)
      (u, ζ) := by
  have hq : ContDiffAt ℝ 1 (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => qA D V e p.1 p.2)
      (u, ζ) := contDiffAt_pi.2 fun x => contDiffAt_qA h.good x (h.small x)
  have hH : ∀ x, ContDiffAt ℝ 1
      (fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) => frameA D V e p.1 x) (u, ζ) :=
    fun x => ContDiffAt.comp (g := fun v => frameA D V e v x) (f := Prod.fst) (u, ζ)
      (contDiffAt_frameA h.good x) contDiffAt_fst
  exact contDiffAt_weight F hFt (w := Prod.fst) (ζ := Prod.snd)
    (q := fun p => qA D V e p.1 p.2) (H := fun p => frameA D V e p.1)
    contDiffAt_fst hq contDiffAt_snd hH h.good.chart h.chart h.small h.mean

end

end SigmaModel.GradNormalizedWallLimit
