module

public import SigmaModel.Statements.Stiff.RegularParts
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Stiff.FrameTransport.Transport
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.LogJets

/-!
# RegularFreeEnergy: the limit of the wall index (P2:L2602–2604, L2697)

The unnormalised integrals of `ConditionalWallLimit` with constant test are the partition
functions of the modified potentials near the base field. Their limit is the regular factor
times the area constant. Hence the derivatives of positive order of the modified free energies
converge to those of the output of the step.
-/

public section

open MeasureTheory Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology

namespace SigmaModel.RegularFreeEnergy

variable {g : Grid} {d : ℕ}

/-- The truncated coordinate has norm below one. -/
theorem norm_cutCoord_lt_one (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ < 1) (z : Amb d) : ‖cutCoord χ τ z‖ < 1 := by
  rw [cutCoord, norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
  rcases le_or_gt (1/16) (‖z‖ / τ) with h | h
  · rw [χ.zero _ h]
    simp
  · rw [div_lt_iff₀ hτ] at h
    calc χ.f (‖z‖ / τ) * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (χ.bounds _).2 (norm_nonneg _)
      _ < 1 := by linarith

/-- A spin whose tangent part is orthogonal to its unit base point does not vanish. -/
private theorem spinAt_ne_zero {T : Amb (d+1)} (hT : ‖T‖ = 1) {e : Amb d → Amb (d+1)}
    {u : Amb d} (hu : ‖u‖ < 1) (h : inner ℝ T (e u) = 0) : spinAt T e u ≠ 0 := by
  intro h0
  have h1 := congrArg (inner ℝ T) h0
  rw [spinAt, inner_add_right, real_inner_smul_right, h, inner_zero_right, add_zero,
    real_inner_self_eq_norm_sq, hT] at h1
  have h2 : 0 < Real.sqrt (1 - ‖u‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])
  linarith

/-- In a frame at the base field the spins have unit length. -/
theorem norm_q (D : ConditionalData g d) {V : Config g.Y (d+1)} {E : Frame d g.X}
    (hE : Stiff.IsFrame (D.pred V) E) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (z : EuclidCoords g.X d) (x : g.X) : ‖D.q V E z x‖ = 1 := by
  obtain ⟨hT, ⟨e, he⟩, horth⟩ := hE x
  have hu := norm_cutCoord_lt_one D.trunc hτ hτ1 (euclidSite z x)
  set u := cutCoord D.trunc D.tests.τ (euclidSite z x) with hudef
  have h1 : ‖D.q V E z x‖ ^ 2 = 1 := by
    have h2 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have h3 : inner ℝ (D.pred V x) (e u) = 0 := by
      rw [← show E x u = e u from congrFun he u]
      exact horth u
    rw [ConditionalData.q, spinAt, ← hudef, he, norm_add_sq_real, real_inner_smul_left, h3,
      norm_smul, hT, e.norm_map, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h2]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The local frame at the base field is the given frame. -/
private theorem localFrame_self (D : ConditionalData g d) {V : Config g.Y (d+1)}
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) : D.localFrame V E V = E := by
  funext x u
  exact ConditionalFrameTransport.transport_self ((hE x).2.2 u)

/-- At the base field the family of potentials is the potential in the given frame. -/
theorem family_some_self (D : ConditionalData g d) {V : Config g.Y (d+1)} {E : Frame d g.X}
    (hE : Stiff.IsFrame (D.pred V) E) (n : ℕ) : D.family V E (some n) V = D.WM V E n := by
  change D.WM V (D.localFrame V E V) n = _
  rw [localFrame_self D hE]

/-- The ambient coordinates of the coarse field, as a linear map. -/
private noncomputable def coordCLM (Y : Type) (n : ℕ) : (Y → Amb n) →L[ℝ] (Y × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun c =>
    (EuclideanSpace.proj c.2).comp (ContinuousLinearMap.proj c.1)

private theorem coordField_coordCLM {Y : Type} {n : ℕ} (w : Y → Amb n) :
    coordField (coordCLM Y n w) = w := by
  funext y
  ext k
  rfl

/-- At the coordinates of a field the ambient family is the family at that field. -/
theorem ambientFamily_fieldCoord (D : ConditionalData g d) (V V' : Config g.Y (d+1))
    (E : Frame d g.X) (N : Option ℕ) :
    D.ambientFamily V E N (fieldCoord V') = D.family V E N V' := by
  funext z
  have h : coordField (fieldCoord V') = fun y => (V' y : Amb (d+1)) :=
    coordField_coordCLM fun y => (V' y : Amb (d+1))
  rw [ConditionalData.ambientFamily, h]
  exact CompactLocalCentres.normalizedExtension_coe (fun W => D.family V E N W z) V'

/-- Near a field in an open set of configurations, the normalised field stays in the set. -/
private theorem eventually_normalized {S : Set (Config g.Y (d+1))} (hS : IsOpen S)
    {V : Config g.Y (d+1)} (hV : V ∈ S) :
    ∀ᶠ w in 𝓝 (fun y => (V y : Amb (d+1))),
      ∃ h : ∀ y, w y ≠ 0, (fun y => unitSpin (w y) (h y)) ∈ S :=
  (CompactLocalCentres.isOpen_ambientChart S hS).mem_nhds
    (CompactLocalCentres.ambientChart_coe S V hV)

/-- The free energies of a family of potentials are smooth in the coarse field. -/
theorem contDiffAt_logIntegral (D : ConditionalData g d) {V : Config g.Y (d+1)}
    {E : Frame d g.X} {N : Option ℕ} {U : Set (g.Y × Fin (d+1) → ℝ)} {γ : ℝ}
    (hb : 0 < D.b) (hV : fieldCoord V ∈ U) (hU : EuclidFamily U (D.ambientFamily V E N) γ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (D.logIntegral V E N))
      (fun y => (V y : Amb (d+1))) := by
  have hs := (EuclidLogDerivative.proof d γ D.b U _ hb hU).1
  have h1 := (hs.contDiffAt (hU.1.1.mem_nhds hV)).comp (fun y => (V y : Amb (d+1)))
    (coordCLM g.Y (d+1)).contDiff.contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_normalized isOpen_univ (Set.mem_univ V)] with w hw
  obtain ⟨h0, -⟩ := hw
  rw [Function.comp_apply, normalizedExtension, dite_eq_left h0, ConditionalData.logIntegral]
  congr 1
  funext z
  rw [ConditionalData.ambientFamily, coordField_coordCLM, normalizedExtension, dite_eq_left h0]

/-- Near the base field the predictions are unit vectors, not antipodal to those at the base
field. -/
private theorem exists_open_pred (D : ConditionalData g d) {V : Config g.Y (d+1)}
    (hV : ∀ x, ‖D.pred V x‖ = 1) :
    ∃ S : Set (Config g.Y (d+1)), IsOpen S ∧ V ∈ S ∧ ∀ V' ∈ S, ∀ x,
      ‖D.pred V' x‖ = 1 ∧ 1 + inner ℝ (D.pred V x) (D.pred V' x) ≠ 0 := by
  have h : ∀ᶠ V' in 𝓝 V, ∀ x,
      ‖D.pred V' x‖ = 1 ∧ 1 + inner ℝ (D.pred V x) (D.pred V' x) ≠ 0 := by
    rw [eventually_all]
    intro x
    let p := fun V' : Config g.Y (d+1) => g.predict D.φ D.incoming.K V' x
    have hp : Continuous p := by
      unfold p Grid.predict
      fun_prop
    have hdef : ∀ V', D.pred V' x = ‖p V'‖⁻¹ • p V' := fun _ => rfl
    have h0 : p V ≠ 0 := by
      intro h0
      have h1 := hV x
      rw [hdef, h0] at h1
      simp at h1
    have hc : ContinuousAt (fun V' => D.pred V' x) V :=
      (hp.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul hp.continuousAt
    have h2 : ContinuousAt (fun V' => 1 + inner ℝ (D.pred V x) (D.pred V' x)) V :=
      continuousAt_const.add (continuousAt_const.inner hc)
    have h3 : 1 + inner ℝ (D.pred V x) (D.pred V x) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, hV x]
      norm_num
    filter_upwards [hp.continuousAt.eventually_ne h0, h2.eventually_ne h3] with V' e1 e2
    refine ⟨?_, e2⟩
    rw [hdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 e1)]
  obtain ⟨S, hS, hSo, hVS⟩ := eventually_nhds_iff.1 h
  exact ⟨S, hSo, hVS, hS⟩

/-- The integral with constant test which `ConditionalWallLimit` differentiates. -/
@[expose] noncomputable def wallIntegral (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (n : ℕ) (V' : Config g.Y (d+1)) : ℝ :=
  ∫ z, normalizedExtension (fun _ : Config g.X (d+1) => (1 : ℝ))
    (D.q V' (D.localFrame V E V') z) * Real.exp (-D.b * D.family V E (some n) V' z)

/-- The derivatives of positive order of the modified free energies converge to those of the
output, once the unnormalised integrals converge to a constant times the regular factor. -/
theorem tendsto_jet_logIntegral (D : ConditionalData g d) {V : Config g.Y (d+1)}
    {E : Frame d g.X} {θ A γ : ℝ} {N₀ m : ℕ} (hE : Stiff.IsFrame (D.pred V) E)
    (hb : 0 < D.b) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1) (hθ : 0 < θ) (hA : 0 < A)
    (hV : V ∈ chart (2*D.tests.τ)) (hreg : D.outputRegular θ)
    (hfam : ∀ n ≥ N₀, ∃ U : Set (g.Y × Fin (d+1) → ℝ),
      fieldCoord V ∈ U ∧ EuclidFamily U (D.ambientFamily V E (some n)) γ)
    (hm : m ≠ 0) (I : Fin m → g.Y) (v : Fin m → Amb (d+1))
    (hlim : ∀ k ≤ m, ∀ σ : Fin k → Fin m,
      Tendsto (fun n => jet (wallIntegral D V E n) V (I ∘ σ) (v ∘ σ)) atTop
        (𝓝 (A * jet (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z)
          V (I ∘ σ) (v ∘ σ)))) :
    Tendsto (fun n => jet (D.logIntegral V E (some n)) V I v) atTop
      (𝓝 (jet (fun V' => θ * D.output θ V') V I v)) := by
  set v₀ : g.Y → Amb (d+1) := fun y => (V y : Amb (d+1)) with hv₀
  set H := fun n => normalizedExtension (D.logIntegral V E (some n)) with hHdef
  set F := normalizedExtension (fun V' => θ * D.output θ V') with hFdef
  have hchart : IsOpen (chart (2*D.tests.τ) : Set (Config g.Y (d+1))) :=
    CompactLocalCentres.isOpen_chart _
  have hH : ∀ᶠ n in atTop, ContDiffAt ℝ m (H n) v₀ := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨U, hU, hf⟩ := hfam n hn
    exact (contDiffAt_logIntegral D hb hU hf).of_le (by exact_mod_cast le_top)
  have hF : ContDiffAt ℝ m F v₀ := by
    have e : F = fun w => θ * normalizedExtension (D.output θ) w := by
      funext w
      simp only [hFdef, normalizedExtension]
      split_ifs <;> simp
    rw [e]
    have h1 := hreg.2.contDiffAt
      ((CompactLocalCentres.isOpen_ambientChart _ hchart).mem_nhds
        (CompactLocalCentres.ambientChart_coe _ V hV))
    exact contDiffAt_const.mul (h1.of_le (by exact_mod_cast le_top))
  obtain ⟨S, hSo, hVS, hS⟩ := exists_open_pred D fun x => (hE x).1
  -- the regular factor is the exponential of the output
  have hR : normalizedExtension
      (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z)
      =ᶠ[𝓝 v₀] fun w => Real.exp (-D.b * F w) := by
    filter_upwards [eventually_normalized hchart hV] with w hw
    obtain ⟨h0, hw⟩ := hw
    have hpos := (hreg.1 _ hw).2
    rw [hFdef, normalizedExtension, normalizedExtension, dite_eq_left h0, dite_eq_left h0]
    have e : -D.b * (θ * D.output θ (fun y => unitSpin (w y) (h0 y))) =
        Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z
          (fun y => unitSpin (w y) (h0 y))) := by
      rw [ConditionalData.output, Grid.nextEnergy]
      field_simp
    rw [e, Real.exp_log hpos]
  -- the wall integrals are the exponentials of the modified free energies
  have hG : ∀ n ≥ N₀, normalizedExtension (wallIntegral D V E n)
      =ᶠ[𝓝 v₀] fun w => Real.exp (-D.b * H n w) := by
    intro n hn
    obtain ⟨U, hU, hf⟩ := hfam n hn
    have hTo : IsOpen (S ∩ {V' : Config g.Y (d+1) | fieldCoord V' ∈ U}) := by
      refine hSo.inter (hf.1.1.preimage ?_)
      exact (coordCLM g.Y (d+1)).continuous.comp
        (continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y))
    filter_upwards [eventually_normalized hTo (V := V) ⟨hVS, hU⟩] with w hw
    obtain ⟨h0, hwS, hwU⟩ := hw
    simp only [hHdef, normalizedExtension, dite_eq_left h0]
    set V' : Config g.Y (d+1) := fun y => unitSpin (w y) (h0 y)
    have hpot := hf.2.1 _ hwU
    rw [ambientFamily_fieldCoord] at hpot
    have hZ := (EuclidNormalize.proof d γ D.b _ hb hpot).2.1
    have hone : ∀ z x, D.q V' (D.localFrame V E V') z x ≠ 0 := fun z x =>
      spinAt_ne_zero (hS V' hwS x).1 (norm_cutCoord_lt_one D.trunc hτ hτ1 _)
        (ConditionalFrameTransport.inner_transport_base (hS V' hwS x).1 (hS V' hwS x).2 _)
    have e1 : wallIntegral D V E n V' = euclidPartition D.b (D.family V E (some n) V') := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [normalizedExtension, dite_eq_left (hone z), one_mul]
    have e2 : -D.b * D.logIntegral V E (some n) V' =
        Real.log (euclidPartition D.b (D.family V E (some n) V')) := by
      rw [ConditionalData.logIntegral, euclidFreeEnergy]
      field_simp
    change wallIntegral D V E n V' = Real.exp (-D.b * D.logIntegral V E (some n) V')
    rw [e1, e2, Real.exp_log hZ]
  refine tendsto_iteratedFDeriv_of_exp (H := H) (F := F) (x := v₀) (b := D.b) (A := A)
    hb.ne' hA hm hH hF (fun j => Pi.single (I j) (v j)) fun k hk σ => ?_
  have h1 := hlim k hk σ
  have eR : jet (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z) V (I ∘ σ) (v ∘ σ) =
      iteratedFDeriv ℝ k (fun w => Real.exp (-D.b * F w)) v₀
        ((fun j => Pi.single (I j) (v j)) ∘ σ) := by
    rw [jet, ← (hR.iteratedFDeriv ℝ k).eq_of_nhds]
    rfl
  rw [eR] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  rw [jet, ← ((hG n hn).iteratedFDeriv ℝ k).eq_of_nhds]
  rfl

end SigmaModel.RegularFreeEnergy
