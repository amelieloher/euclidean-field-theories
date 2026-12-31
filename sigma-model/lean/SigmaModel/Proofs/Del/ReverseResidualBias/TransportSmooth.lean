module

public import SigmaModel.Proofs.Del.ReverseResidualBias.EmptyAtom
public import SigmaModel.Proofs.Grad.HistoryBlock.Extension
public import SigmaModel.Proofs.Compact.PassExtension.Ambient

/-!
# Smooth continuation of the transported residual density

P2:L3825–3835. Lift the inverse sitewise rotation to the ambient space.
A smooth continuation near the compact residual support retains the formula
given by the empty-atom identity where the cutoff is positive.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

private theorem sitewise_inverse {X : Type*} {n : ℕ}
    (T : Config X n ≃ Config X n) (O : X → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hT : ∀ q x, T q x = rotSpin (O x) (q x)) (q : Config X n) (x : X) :
    T.symm q x = rotSpin (O x).symm (q x) := by
  apply Subtype.ext
  have h := hT (T.symm q) x
  rw [Equiv.apply_symm_apply] at h
  change (T.symm q x : Amb n) = (O x).symm (q x)
  rw [h]
  exact ((O x).symm_apply_apply _).symm

/-- A sitewise rotation has an ambient linear lift preserving coordinate norms;
it commutes with the normalization of each spin. -/
theorem sitewise_linear_lift {X : Type*} [Fintype X] {n : ℕ}
    (T : Config X n → Config X n) (O : X → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hT : ∀ q x, T q x = rotSpin (O x) (q x)) :
    ∃ A : (X → Amb n) →L[ℝ] (X → Amb n),
      (∀ w x, ‖A w x‖ = ‖w x‖) ∧
      (∀ q, A (Bg.ambientConfig q) = Bg.ambientConfig (T q)) ∧
      (∀ w x, A w x = O x (w x)) ∧
      ∀ (w : X → Amb n) (hw : ∀ x, w x ≠ 0)
        (ha : ∀ x, A w x ≠ 0),
        (fun x => unitSpin (A w x) (ha x)) = T (fun x => unitSpin (w x) (hw x)) := by
  let A : (X → Amb n) →L[ℝ] (X → Amb n) :=
    ContinuousLinearMap.pi fun x => (O x).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj x)
  have hA (w : X → Amb n) (x : X) : A w x = O x (w x) := rfl
  refine ⟨A, fun w x => by rw [hA, LinearIsometryEquiv.norm_map], ?_, hA, ?_⟩
  · intro q
    funext x
    change A (Bg.ambientConfig q) x = ((T q x : Sph n) : Amb n)
    rw [hA, hT]
    rfl
  · intro w hw ha
    funext x
    rw [hT]
    apply Subtype.ext
    change ‖A w x‖⁻¹ • A w x = O x (‖w x‖⁻¹ • w x)
    rw [hA, LinearIsometryEquiv.norm_map, map_smul]

variable {g : Grid} [LinearOrder g.TestLabel]

/-- The inverse transport is a sitewise rotation with identity outside its change set. -/
theorem inverse_is_sitewise (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) {V V' : Config g.Y 3}
    {F P₀ : Finset g.Y} {Sstar : Config g.Y 3 → Config g.X 3}
    {χ : PassProfile (1/2) 1} {v eps a₀ : ℝ} {T : Config g.X 3 ≃ Config g.X 3}
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀) :
    ∃ O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3, (∀ q x, T.symm q x = rotSpin (O x) (q x)) ∧
      ∀ x, g.index x ∉ P₀ → O x = LinearIsometryEquiv.refl ℝ _ := by
  have h := htr.2.2.2.2.1
  have hO (x : g.X) : ∃ O : Amb 3 ≃ₗᵢ[ℝ] Amb 3, (∀ q, T q x = rotSpin O (q x)) ∧
      (g.index x ∉ P₀ → O = LinearIsometryEquiv.refl ℝ _) := by
    by_cases hx : g.index x ∈ P₀
    · obtain ⟨O, -, -, he⟩ := ite_eq_left hx ▸ h x
      exact ⟨O, he, fun hn => (hn hx).elim⟩
    · refine ⟨LinearIsometryEquiv.refl ℝ (Amb 3), fun q => ?_, fun _ => rfl⟩
      exact (ite_eq_right hx ▸ h x) q
  choose O hO hId using hO
  refine ⟨fun x => (O x).symm, fun q x => sitewise_inverse T O (fun q x => hO x q) q x, ?_⟩
  intro x hx
  change (O x).symm = LinearIsometryEquiv.refl ℝ _
  rw [hId x hx]
  rfl

/-- Continue a weighted test smoothly from the part of its support where its second
factor is defined. The zero set of the first factor also keeps its zero derivative. -/
theorem smooth_weighted_representative {X : Type*} [Fintype X] {n : ℕ}
    (μ : Measure (Config X n)) {W K : Set (Config X n)} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) {a f : Config X n → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension a) (ambientChart Set.univ))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart W))
    (hμ : ∀ᵐ q ∂μ, a q ≠ 0 → q ∈ K) :
    ∃ J : Config X n → ℝ, Measurable J ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension J) (ambientChart Set.univ) ∧
      (∀ᵐ q ∂μ, J q = a q * f q) ∧
      (∀ q ∈ K, normalizedExtension J =ᶠ[𝓝 (Bg.ambientConfig q)]
        normalizedExtension (fun q => a q * f q)) ∧
      ∃ G : (X → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
        ∀ q, J q = a q * G (Bg.ambientConfig q) := by
  have hcont : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hmem (q : Config X n) (hq : q ∈ K) :
      Bg.ambientConfig q ∈ ambientChart W := CompactLocalCentres.ambientChart_coe W q (hKW hq)
  obtain ⟨G, hG, hGf⟩ := GradHistoryBlock.exists_contDiff_eventuallyEq
    (CompactLocalCentres.isOpen_ambientChart W hW) hf (hK.image hcont)
    (by rintro _ ⟨q, hq, rfl⟩; exact hmem q hq)
  let J (q : Config X n) := a q * G (Bg.ambientConfig q)
  let rad (v : X → Amb n) (x : X) := hat (v x)
  have hrad {v : X → Amb n} (hv : ∀ x, v x ≠ 0) :
      ContDiffAt ℝ (⊤ : ℕ∞) rad v := by
    refine contDiffAt_pi.2 fun x => ?_
    have hhat : ContDiffAt ℝ (⊤ : ℕ∞) (hat (n := n)) (v x) := CompactPass.hat_at (hv x)
    have happ : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : X → Amb n => u x) v :=
      (contDiff_apply ℝ (Amb n) x).contDiffAt
    exact hhat.comp (f := fun u : X → Amb n => u x) v happ
  have hab : Measurable a := by
    have ha' : ContinuousOn (normalizedExtension a ∘ Bg.ambientConfig) Set.univ :=
      ha.continuousOn.comp hcont.continuousOn
        (fun q _ => CompactLocalCentres.ambientChart_coe Set.univ q trivial)
    have h' : ContinuousOn a Set.univ :=
      ha'.congr fun q _ => (CompactLocalCentres.normalizedExtension_coe a q).symm
    exact (continuousOn_univ.mp h').measurable
  refine ⟨J, hab.mul (hG.continuous.measurable.comp hcont.measurable),
    ?_, ?_, ?_, ⟨G, hG, fun _ => rfl⟩⟩
  · refine (ha.mul (fun v hv =>
      (hG.contDiffAt.comp v (hrad hv.1)).contDiffWithinAt)).congr ?_
    rintro v ⟨hv, -⟩
    unfold normalizedExtension
    rw [dite_eq_left hv, dite_eq_left hv]
    rfl
  · filter_upwards [hμ] with q hq
    by_cases hz : a q = 0
    · change a q * G (Bg.ambientConfig q) = a q * f q
      rw [hz, zero_mul, zero_mul]
    · have hh : G (Bg.ambientConfig q) = normalizedExtension f (Bg.ambientConfig q) :=
        (hGf _ ⟨q, hq hz, rfl⟩).self_of_nhds
      change a q * G (Bg.ambientConfig q) = a q * f q
      rw [hh]
      exact congrArg (fun t => a q * t) (CompactLocalCentres.normalizedExtension_coe f q)
  · intro q hq
    have hradq : rad (Bg.ambientConfig q) = Bg.ambientConfig q := by
      funext x
      exact congrArg Subtype.val
        (CompactLocalCentres.unitSpin_coe (q x) (CompactLocalCentres.spin_ne_zero (q x)))
    have hradc := (hrad (v := Bg.ambientConfig q) fun x =>
      CompactLocalCentres.spin_ne_zero (q x)).continuousAt
    have hrad' := hradc.tendsto
    rw [hradq] at hrad'
    have hg := (hGf _ ⟨q, hq, rfl⟩).comp_tendsto hrad'
    filter_upwards [hg, CompactPass.nonzero_nhds (w := Bg.ambientConfig q)
      (fun x => CompactLocalCentres.spin_ne_zero (q x))] with v hvg hv
    unfold normalizedExtension
    rw [dite_eq_left hv, dite_eq_left hv]
    have hh : normalizedExtension f (rad v) = f (fun x => unitSpin (v x) (hv x)) := by
      change normalizedExtension f (Bg.ambientConfig (fun x => unitSpin (v x) (hv x))) = _
      exact CompactLocalCentres.normalizedExtension_coe f _
    exact congrArg (fun t => a _ * t) (hvg.trans hh)

/-- Pullback of a smooth spin function along an ambient linear lift. -/
theorem smooth_pullback {X : Type*} [Fintype X] {n : ℕ}
    {D : Set (Config X n)} {f : Config X n → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart D))
    (T : Config X n → Config X n) (O : X → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hT : ∀ q x, T q x = rotSpin (O x) (q x)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (f ∘ T)) (ambientChart (T ⁻¹' D)) := by
  obtain ⟨A, hA, -, -, hnorm⟩ := sitewise_linear_lift T O hT
  have hne {w : X → Amb n} (hw : ∀ x, w x ≠ 0) (x : X) : A w x ≠ 0 := by
    rw [← norm_ne_zero_iff, hA]
    exact norm_ne_zero_iff.mpr (hw x)
  have hmaps : Set.MapsTo A (ambientChart (T ⁻¹' D)) (ambientChart D) := by
    rintro w ⟨hw, hwd⟩
    refine ⟨hne hw, ?_⟩
    rwa [hnorm w hw (hne hw)]
  refine (hf.comp A.contDiff.contDiffOn hmaps).congr ?_
  rintro w ⟨hw, hwD⟩
  unfold normalizedExtension
  simp only [Function.comp_apply, dite_eq_left hw]
  rw [dite_eq_left (hne hw), hnorm w hw (hne hw)]

/-- The history-averaged transported density has a smooth representative on
the residual support once the source and target fields stay in compact
subsets of the fine chart. -/
theorem smooth_target_mean (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V V' : Config g.Y 3)
    (F P₀ : Finset g.Y) (Sstar : Config g.Y 3 → Config g.X 3)
    (χ : PassProfile (1/2) 1) {v eps a₀ : ℝ} (hv : 0 < v) (T : Config g.X 3 ≃ Config g.X 3)
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsProbabilityMeasure (compactResidual D V)] [IsProbabilityMeasure (compactResidual D V')]
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ})
    {K K' : Set (Config g.X 3)} (hK : IsCompact K) (hK' : IsCompact K')
    (hKc : K ⊆ chart D.tests.τ) (hKc' : K' ⊆ chart D.tests.τ)
    (hS : ∀ᵐ q ∂compactResidual D V, q ∈ K) (hS' : ∀ᵐ q ∂compactResidual D V', q ∈ K')
    (hU : ∀ W ∈ ({V,V'} : Set (Config g.Y 3)),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q W))
        (ambientChart (chart D.tests.τ))) :
    ∃ J : Config g.X 3 → ℝ, Measurable J ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension J) (ambientChart Set.univ) ∧
      (∀ᵐ q ∂compactResidual D V', J q =
        ∫ γ, DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q,γ) ∂p.π ∅ (q,V')) ∧
      (∀ q ∈ K' ∩ T.symm ⁻¹' K, normalizedExtension J =ᶠ[𝓝 (Bg.ambientConfig q)]
        normalizedExtension (fun q' =>
          DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q',Hist.empty) *
            (p.Z {w | ¬ Disjoint w.sites F} (T.symm q',V) / p.Z ∅ (q',V')))) ∧
      ∃ G : (g.X → Amb 3) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
        ∀ q, J q = DelJointCut p F (Sstar V) χ v (T.symm q,Hist.empty) *
          G (Bg.ambientConfig q) := by
  let B : Set (Config g.X 3) := chart D.tests.τ
  let W := B ∩ T.symm ⁻¹' B
  let E : Set p.Word := {w | ¬ Disjoint w.sites F}
  let A (q : Config g.X 3) := DelJointCut p F (Sstar V) χ v (T.symm q,Hist.empty)
  let U (W : Config g.Y 3) (q : Config g.X 3) := D.incoming.U q + g.Wzero D.φ q W
  let Z₀ := ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V
  let H (q : Config g.X 3) := Real.exp (a₀ + D.b * (U V' q - U V (T.symm q))) / Z₀ *
    (p.Z E (T.symm q,V) / p.Z ∅ (q,V'))
  obtain ⟨O, hO, -⟩ := inverse_is_sitewise D p htr
  have hcontinuous : Continuous T.symm :=
    continuous_pi fun x => by
      have hq : Continuous (fun q : Config g.X 3 => (q x : Amb 3)) :=
        continuous_subtype_val.comp (continuous_apply x)
      have ht := ((O x).continuous.comp hq).subtype_mk
        (fun q => (rotSpin (O x) (q x)).property)
      exact ht.congr fun q => (hO q x).symm
  have hB : IsOpen B := CompactLocalCentres.isOpen_chart _
  have hW : IsOpen W := hB.inter (hB.preimage hcontinuous)
  have hcompact : IsCompact (K' ∩ T.symm ⁻¹' K) :=
    hK'.inter_right (hK.isClosed.preimage hcontinuous)
  have hsub : (K' ∩ T.symm ⁻¹' K) ⊆ W := fun q hq => ⟨hKc' hq.1, hKc hq.2⟩
  have hcut := smooth_empty_cut p F (Sstar V) χ hv
  have hcut' : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension A) (ambientChart Set.univ) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension ((fun q => DelJointCut p F (Sstar V) χ v (q,Hist.empty)) ∘ T.symm))
      (ambientChart Set.univ)
    simpa only [Set.preimage_univ] using smooth_pullback hcut T.symm O hO
  have htarget := target_cut_support D p V V' F P₀ Sstar χ v eps a₀ T htr hp hs hR
    hchart hK.isClosed.measurableSet hS
  have hsupport : ∀ᵐ q ∂compactResidual D V', A q ≠ 0 → q ∈ K' ∩ T.symm ⁻¹' K := by
    filter_upwards [hS', htarget] with q hq hq' hne
    have hnonneg : 0 ≤ A q := by
      unfold A DelJointCut
      split
      · exact Finset.prod_nonneg fun x _ => (χ.bounds _).1
      · exact le_rfl
    exact ⟨hq, hq' ((lt_iff_le_and_ne).mpr ⟨hnonneg, Ne.symm hne⟩)⟩
  obtain ⟨hC, -, hc, hcp⟩ := hp.positive
  have hNorm := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath hC hc hcp g.coarse hR
    g.X g.Y g.TestLabel p hp hs ∅ MeasurableSet.empty
  have hpart := (HistoryPartitionSmooth.proof 3 le_rfl C P c₀ cPath hC hc hcp g.coarse hR
    g.X g.Y g.TestLabel p hp hs).1
  have hE : MeasurableSet E := HistoryJetInsertion.measurableSet_word_shape (fun s =>
    ¬ Disjoint (s.1.biUnion fun j => (p.rules j).patch) F)
  have hZ (E₁ : Set p.Word) (hE₁ : MeasurableSet E₁) (Y : Config g.Y 3) :
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => p.Z E₁ (q,Y))) (ambientChart B) :=
    GradProjectionVariance.contDiffOn_restrict (H := p.Z E₁ ∘ splitState) Y (hpart E₁ hE₁).1
      (fun q hq => by rw [hchart]; exact hq)
  have hfrom : ambientChart W ⊆ ambientChart (T.symm ⁻¹' B) :=
    fun _ ⟨hw, hq⟩ => ⟨hw, hq.2⟩
  have hto : ambientChart W ⊆ ambientChart B := fun _ ⟨hw, hq⟩ => ⟨hw, hq.1⟩
  have hZden {w : g.X → Amb 3} (hw : w ∈ ambientChart W) :
      normalizedExtension (fun q => p.Z ∅ (q,V')) w ≠ 0 := by
    obtain ⟨hw, hqw⟩ := hto hw
    unfold normalizedExtension
    rw [dite_eq_left hw]
    have hr : ((fun x => unitSpin (w x) (hw x)),V') ∈ p.chart := hchart ▸ hqw
    exact (zero_lt_one.trans_le (hNorm.2.2.2.2.2 _ hr).2.1).ne'
  have hHs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart W) := by
    have hsU := (smooth_pullback (hU V (by simp)) T.symm O hO).mono hfrom
    have htU := (hU V' (by simp)).mono hto
    have hZnum := (smooth_pullback (hZ E hE V) T.symm O hO).mono hfrom
    have hExp := (contDiffOn_const (c := a₀)).add
      ((contDiffOn_const (c := D.b)).mul (htU.sub hsU))
    refine ((hExp.exp.div_const Z₀).mul
      (hZnum.div ((hZ ∅ MeasurableSet.empty V').mono hto) (fun _ hw => hZden hw))).congr ?_
    rintro w ⟨hw, hqw⟩
    simp only [normalizedExtension, dite_eq_left hw, Pi.div_apply, Function.comp_apply, H]
    rfl
  obtain ⟨J, hJm, hJs, hJeq, hJloc, hJG⟩ :=
    smooth_weighted_representative (compactResidual D V') hW hcompact hsub hcut' hHs hsupport
  let J₀ (q : Config g.X 3) :=
    DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q,Hist.empty) *
      (p.Z E (T.symm q,V) / p.Z ∅ (q,V'))
  have hlocal (q : Config g.X 3) (hqW : q ∈ W) : A q * H q = J₀ q := by
    have hq₁ : q ∈ chart D.tests.τ := hqW.1
    have hq₀ : T.symm q ∈ chart D.tests.τ := hqW.2
    have hi : DelTransportIncrement D p V V' T (T.symm q,Hist.empty) =
        D.incoming.U q - D.incoming.U (T.symm q) +
          g.Wzero D.φ q V' - g.Wzero D.φ (T.symm q) V := by
      unfold DelTransportIncrement
      dsimp only
      rw [empty_undo p, T.apply_symm_apply, ite_eq_left ⟨hq₀,hq₁⟩]
    change A q * H q = (A q * Real.exp (a₀ + D.b *
      DelTransportIncrement D p V V' T (T.symm q,Hist.empty)) / Z₀) *
      (p.Z E (T.symm q,V) / p.Z ∅ (q,V'))
    rw [hi]
    unfold H U
    ring_nf
  refine ⟨J, hJm, hJs, ?_, ?_, hJG⟩
  · have hEq := target_mean_eq_ae D p V V' F P₀ Sstar χ v eps a₀ T htr hp hs hR hchart
    filter_upwards [hEq, hJeq, hsupport] with q he hq hsq
    rw [hq]
    refine Eq.trans ?_ he.symm
    by_cases hz : A q = 0
    · simp only [hz, zero_mul]
      unfold DelTargetDensity
      change 0 = (A q * _ / Z₀) * _
      simp [hz]
    · exact hlocal q (hsub (hsq hz))
  · intro q hq
    refine (hJloc q hq).trans ?_
    filter_upwards [(CompactLocalCentres.isOpen_ambientChart _ hW).mem_nhds
      (CompactLocalCentres.ambientChart_coe W q (hsub hq))] with z hz
    obtain ⟨hn, hnq⟩ := hz
    change normalizedExtension (fun q => A q * H q) z = normalizedExtension J₀ z
    simp only [normalizedExtension, dite_eq_left hn]
    exact hlocal _ hnq

/-- For a sitewise rotation the pulled-back jet acts on the rotated velocity
at the same site. -/
theorem sitewise_first_jet {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {f : Config X n → ℝ} (T : Config X n → Config X n) (O : X → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hT : ∀ q x, T q x = rotSpin (O x) (q x))
    (q : Config X n) (hF : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig (T q)))
    (x : X) (v : Amb n) :
    jet (f ∘ T) q ![x] ![v] = jet f (T q) ![x] ![O x v] := by
  obtain ⟨A, hA, hread, hpoint, hnorm⟩ := sitewise_linear_lift T O hT
  have hne {w : X → Amb n} (hw : ∀ x, w x ≠ 0) (x : X) : A w x ≠ 0 := by
    rw [← norm_ne_zero_iff, hA]
    exact norm_ne_zero_iff.mpr (hw x)
  have he : normalizedExtension (f ∘ T) =ᶠ[𝓝 (Bg.ambientConfig q)]
      normalizedExtension f ∘ A := by
    filter_upwards [CompactPass.nonzero_nhds (w := Bg.ambientConfig q)
      (fun y => CompactLocalCentres.spin_ne_zero (q y))] with a ha
    simp only [normalizedExtension, Function.comp_apply, dite_eq_left ha, dite_eq_left (hne ha)]
    rw [hnorm a ha (hne ha)]
  have hf := (hread q).symm ▸ hF.hasFDerivAt
  have hcomp := hf.comp (Bg.ambientConfig q) A.hasFDerivAt
  have hsingle : A (Pi.single x v) = Pi.single x (O x v) := by
    funext y
    rw [hpoint]
    by_cases hxy : y = x
    · subst y
      simp
    · simp [hxy]
  unfold jet
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  change fderiv ℝ (normalizedExtension (f ∘ T)) (Bg.ambientConfig q) (Pi.single x v) = _
  rw [he.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hsingle, hread]
  rfl

end SigmaModel.DelReverseResidualBias
