module

public import KPZ.Proofs.SHF.Stationary.Proposition.Basic
public import KPZ.Proofs.SHF.Stationary.Proposition.Transfer
import KPZ.Proofs.SHF.Stationary.Proposition.Start
import KPZ.Proofs.SHF.Stationary.Proposition.Product
import KPZ.Proofs.SHF.Stationary.Proposition.FddTools
import KPZ.Proofs.SHF.Stationary.Proposition.StartLaw
import KPZ.Proofs.SHF.Stationary.Proposition.StartIndep
import KPZ.Proofs.SHF.Stationary.Proposition.Slab
import KPZ.Proofs.SHF.Stationary.Proposition.KernelFacts
import KPZ.Proofs.SHF.Stationary.Proposition.Past
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.SHF.Units.Law

/-!
# Corollary 4.2, Step 1 for two futures: the joint limit of `(ν_0, 𝒵¹, 𝒵²)`

`paper-shf/sections/04-stationary.tex:194`: "The triple `(ν^{(k)}_0, 𝒵^{pl,(k),1}, 𝒵^{pl,(k),2})` is
independent and converges in law to `(ν_0, Z¹, Z²)`."

`start_two`: from Step 1 of Proposition 4.1 (`StationaryProof.start`: on `(Ω₁, P₁)` the limit
`(ν_0, Z)` of `(ν^{(k)}_0, 𝒵^{(k)})`, independent), on `Ω₁ × Ω₁` with `P₁ ⊗ P₁` put
`ν_0 ∘ fst`, `Z¹ = Z ∘ fst`, `Z² = Z ∘ snd`. The kernels of the second noise `ξ'` have the law of
the kernels of `ξ` (`Units.sameFddLaw_kernelFlow`), so they converge to `Z`; for every `k` they are
functions of `ξ'`, while `ν^{(k)}_0` and the kernels of `ξ` are (almost surely) functions of `ξ`
(`ae_past`, `ae_second`), so the pair converges to the product law (`fddTendsto_sum_of_indepFun`).
The independence of `ν_0`, `Z¹`, `Z²` is that of the coordinates (`indep_three`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set KPZ.RandomMeasure
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.TwoFuturesProof

open StationaryProof

section General

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
/-- Finitely many coordinates of a family, each almost surely equal to an `m'`-measurable
variable, form a vector almost surely equal to an `m'`-measurable one. -/
public theorem exists_vector {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω}
    {J : Type*} {X : J → Ω → ℝ} (h : ∀ j, ∃ f : Ω → ℝ, Measurable[m'] f ∧ X j =ᵐ[P] f) (n : ℕ)
    (j : Fin n → J) :
    ∃ f : Ω → Fin n → ℝ, Measurable[m'] f ∧ (fun ω i => X (j i) ω) =ᵐ[P] f := by
  choose f hf he using h
  refine ⟨fun ω i => f (j i) ω, @Measurable.of_eval Ω (Fin n) (fun _ => ℝ) m' _ _
    fun i => hf (j i), ?_⟩
  filter_upwards [ae_all_iff.2 fun i => he (j i)] with ω hω
  funext i
  exact hω i

/-- Variables almost surely equal to variables measurable for independent σ-algebras are
independent. -/
public theorem indepFun_of_ae {m₁ m₂ : MeasurableSpace Ω} (hind : Indep m₁ m₂ P) {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] {X f : Ω → E} {Y g : Ω → F} (hf : Measurable[m₁] f)
    (hg : Measurable[m₂] g) (hX : X =ᵐ[P] f) (hY : Y =ᵐ[P] g) : IndepFun X Y P := by
  have h : IndepFun f g P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hg.comap_le) hf.comap_le
  exact h.congr hX.symm hY.symm

omit mΩ in
/-- The measure of a preimage under a measure-preserving map. -/
theorem preimage_of_mp {Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω' → Ω} (hf : MeasurePreserving f Q P) {s : Set Ω}
    (hs : MeasurableSet[mΩ] s) : Q (f ⁻¹' s) = P s :=
  hf.measure_preimage hs.nullMeasurableSet

/-- Independence is carried back along a measure-preserving map. -/
public theorem indep_comap {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {f : Ω' → Ω}
    (hf : MeasurePreserving f Q P) {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (h : Indep m₁ m₂ P) : Indep (m₁.comap f) (m₂.comap f) Q := by
  rw [Indep_iff] at h ⊢
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have ha' : MeasurableSet[mΩ] a := hm₁ _ ha
  have hb' : MeasurableSet[mΩ] b := hm₂ _ hb
  have e : ∀ s, MeasurableSet[mΩ] s → Q (f ⁻¹' s) = P s := fun s hs => preimage_of_mp hf hs
  rw [← Set.preimage_inter, e _ (@MeasurableSet.inter Ω mΩ a b ha' hb'), e _ ha', e _ hb']
  exact h a b ha hb

omit mΩ in
/-- The σ-algebra of a random measure read through a map. -/
public theorem measureSigma_comp_le {Ω' : Type*} (ν₀ : Ω → Measure Plane) (f : Ω' → Ω) :
    measureSigma (fun ω => ν₀ (f ω)) ≤ (measureSigma ν₀).comap f := by
  rw [measureSigma, measureSigma, MeasurableSpace.comap_comp]
  rfl

omit mΩ in
/-- The σ-algebra of a flow read through a map. -/
public theorem flowSigma_comp_le {Ω' : Type*} (Z : Flow Ω) (f : Ω' → Ω) (A : Set FlowTest) :
    flowSigma (flowComp Z f) A ≤ (flowSigma Z A).comap f := by
  refine iSup₂_le fun q hq => ?_
  have hm : Measurable[flowSigma Z A] (flowPairings Z q) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ A) =>
      MeasurableSpace.comap (flowPairings Z q) inferInstance) q hq)
  exact (hm.comp (comap_measurable f)).comap_le

end General

section Three

variable {Ω₁ : Type*} [mΩ₁ : MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]

/-- **The three limits are independent**: on `Ω₁ × Ω₁` with `P₁ ⊗ P₁`, if `ν_0 ⊥ Z` on `Ω₁`,
then `ν_0 ∘ fst ⊥ (Z ∘ fst, Z ∘ snd)` and `Z ∘ fst ⊥ Z ∘ snd`. -/
public theorem indep_three {ν₀ : Ω₁ → Measure Plane} {Z : Flow Ω₁} (hν₀ : Measurable ν₀)
    (hZ : IsRandomFlow Z) (hind : Indep (measureSigma ν₀) (flowSigma Z univ) P₁) :
    Indep (measureSigma fun ω : Ω₁ × Ω₁ => ν₀ ω.1)
        (flowSigma (flowComp Z Prod.fst) univ ⊔ flowSigma (flowComp Z Prod.snd) univ)
        (P₁.prod P₁) ∧
      Indep (flowSigma (flowComp Z Prod.fst) univ) (flowSigma (flowComp Z Prod.snd) univ)
        (P₁.prod P₁) := by
  have h₀ : Indep (MeasurableSpace.comap (Prod.fst : Ω₁ × Ω₁ → Ω₁) mΩ₁)
      (MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₁ → Ω₁) mΩ₁) (P₁.prod P₁) :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (μ := P₁) (ν := P₁) measurable_id measurable_id)
  have hfl : flowSigma Z univ ≤ mΩ₁ :=
    iSup₂_le fun q _ => (measurable_flowPairings hZ.measurable q).comap_le
  have hfst : ∀ m : MeasurableSpace Ω₁, m ≤ mΩ₁ →
      m.comap Prod.fst ≤ MeasurableSpace.comap (Prod.fst : Ω₁ × Ω₁ → Ω₁) mΩ₁ :=
    fun m hm => MeasurableSpace.comap_mono hm
  have hsnd : ∀ m : MeasurableSpace Ω₁, m ≤ mΩ₁ →
      m.comap Prod.snd ≤ MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₁ → Ω₁) mΩ₁ :=
    fun m hm => MeasurableSpace.comap_mono hm
  have hA := (flowSigma_comp_le Z Prod.fst univ).trans (hfst _ hfl)
  have hB := (measureSigma_comp_le ν₀ (Prod.fst : Ω₁ × Ω₁ → Ω₁)).trans (hfst _ hν₀.comap_le)
  have hM := (flowSigma_comp_le Z Prod.snd univ).trans (hsnd _ hfl)
  have hamb₁ : MeasurableSpace.comap (Prod.fst : Ω₁ × Ω₁ → Ω₁) mΩ₁ ≤
      (inferInstance : MeasurableSpace (Ω₁ × Ω₁)) := measurable_fst.comap_le
  have hamb₂ : MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₁ → Ω₁) mΩ₁ ≤
      (inferInstance : MeasurableSpace (Ω₁ × Ω₁)) := measurable_snd.comap_le
  -- `ν_0 ∘ fst ⊥ Z ∘ fst`
  have hAB : Indep (flowSigma (flowComp Z Prod.fst) univ) (measureSigma fun ω : Ω₁ × Ω₁ => ν₀ ω.1)
      (P₁.prod P₁) := by
    have := indep_comap (measurePreserving_fst (μ := P₁) (ν := P₁)) hν₀.comap_le hfl hind
    exact (indep_of_indep_of_le_right (indep_of_indep_of_le_left this
      (measureSigma_comp_le ν₀ Prod.fst)) (flowSigma_comp_le Z Prod.fst univ)).symm
  have hMC : Indep (flowSigma (flowComp Z Prod.snd) univ)
      (MeasurableSpace.comap (Prod.fst : Ω₁ × Ω₁ → Ω₁) mΩ₁) (P₁.prod P₁) :=
    indep_of_indep_of_le_left h₀.symm hM
  refine ⟨?_, indep_of_indep_of_le_right (indep_of_indep_of_le_left h₀ hA) hM⟩
  have h3 := indep_sup_of_indep (hM.trans hamb₂) (hA.trans hamb₁) (hB.trans hamb₁) hA hB hMC hAB
  rw [sup_comm] at h3
  exact h3.symm

end Three

variable {η : Mollifier}

/-- At fixed `k`, `ν^{(k)}_0` and the kernels of `ξ` at nonnegative times are almost surely
functions of the noise `ξ`. -/
theorem ae_past {S : TwoFutureSequence η (unitLength η (thetaStar η))}
    (hS : IsSeq S.toStationarySequence) (k : ℕ) (j : BasicObsOn {0}) :
    ∃ f : S.Ω k → ℝ, Measurable[noiseSigma (S.ξ k) univ] f ∧
      basicObsOn {0} (fun t => S.measure k t) (S.kernels k) j =ᵐ[S.P k] f := by
  obtain ⟨hl, -, hdl⟩ := side_facts hS k
  rcases j with q | q
  · obtain ⟨φ₀, hφ₀, he⟩ := (S.stationary k).past 0
    have hF : Measurable fun h : Height =>
        measurePairing (heightNu (unitLength η (thetaStar η)) h) q.1.2 :=
      (measurable_integral_measure (map_continuous q.1.2).measurable).comp (measurable_heightNu _)
    refine ⟨(fun h : Height => measurePairing (heightNu (unitLength η (thetaStar η)) h) q.1.2) ∘
      φ₀, hF.comp (hφ₀.mono (Foundations.Regional.noiseSigma_mono (subset_univ _)) le_rfl), ?_⟩
    filter_upwards [he, UniformBoundsProof.center_initial (S.stationary k)] with ω h1 h2
    have hq : (q.1.1 : ℝ) = 0 := by rw [mem_singleton_iff.1 q.2, NNReal.coe_zero]
    simp only [basicObsOn, Sum.elim_inl, Function.comp_apply, ← h1, h2]
    rw [hq]
    rfl
  · obtain ⟨G, hGm, hGe⟩ := ae_pairing_slab_side η (S.eps_pos k) (S.v_pos k).le hl hdl
      (S.white k) q.1
    exact ⟨G, hGm.mono (Foundations.Regional.noiseSigma_mono (subset_univ _)) le_rfl, hGe⟩

/-- At fixed `k`, the kernels of the second noise are almost surely functions of `ξ'`. -/
theorem ae_second {S : TwoFutureSequence η (unitLength η (thetaStar η))}
    (hS : IsSeq S.toStationarySequence) (k : ℕ) (q : FlowTestNonneg) :
    ∃ f : S.Ω k → ℝ, Measurable[noiseSigma (S.ξ' k) univ] f ∧
      flowPairings (kernelFlow η (S.eps k) (S.v k) (S.ξ' k)) q.1 =ᵐ[S.P k] f := by
  obtain ⟨hl, -, hdl⟩ := side_facts hS k
  obtain ⟨G, hGm, hGe⟩ := ae_pairing_slab_side η (S.eps_pos k) (S.v_pos k).le hl hdl
    (S.white' k) q.1
  exact ⟨G, hGm.mono (Foundations.Regional.noiseSigma_mono (subset_univ _)) le_rfl, hGe⟩

/-- **Step 1 for two futures** (`04-stationary.tex:194`). Along a further subsequence `ψ` of
every subsequence `φ` there are, on one probability space, a random locally finite measure `ν_0`
and two random flows `Z¹, Z²` with the same finite-dimensional laws, `ν_0, Z¹, Z²` independent,
`Z¹` a θ_*-limit point and the limit of the plane kernels along `φ ∘ ψ`, such that
`(ν^{(k)}_0, 𝒵^{(k)}, 𝒵^{(k),2})` converge jointly to `(ν_0, Z¹, Z²)`. -/
public theorem start_two {S : TwoFutureSequence η (unitLength η (thetaStar η))}
    (hS : IsSeq S.toStationarySequence) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ν₀ : Ω → Measure Plane) (Z1 Z2 : Flow Ω),
      Measurable ν₀ ∧ (∀ ω, IsLocallyFiniteMeasure (ν₀ ω)) ∧ IsRandomFlow Z1 ∧
      IsRandomFlow Z2 ∧ IsLimitPoint η (thetaStar η) P Z1 ∧
      IsLimitAlong η (S.eps ∘ (φ ∘ ψ)) (S.v ∘ (φ ∘ ψ)) P Z1 ∧
      Indep (measureSigma ν₀) (flowSigma Z1 univ ⊔ flowSigma Z2 univ) P ∧
      Indep (flowSigma Z1 univ) (flowSigma Z2 univ) P ∧
      SameFddLaw P (flowPairings Z2) P (flowPairings Z1) ∧
      FddTendsto (fun k => S.P (φ (ψ k)))
        (fun k => Sum.elim
          (basicObsOn {0} (fun t => S.measure (φ (ψ k)) t) (S.kernels (φ (ψ k))))
          (fun q : FlowTestNonneg => flowPairings
            (kernelFlow η (S.eps (φ (ψ k))) (S.v (φ (ψ k))) (S.ξ' (φ (ψ k)))) q.1))
        P (Sum.elim (basicObsOn {0} (fun _ => ν₀) Z1)
          (fun q : FlowTestNonneg => flowPairings Z2 q.1)) := by
  obtain ⟨ψ, hψ, Ω₁, m₁, P₁, hP₁, ν₀, Z, hν₀, hlf, hZ, hlp, hla, hind, hflow, hfdd⟩ :=
    start hS hφ
  let P : Measure (Ω₁ × Ω₁) := P₁.prod P₁
  have hmf : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hms : MeasurePreserving Prod.snd P P₁ := measurePreserving_snd
  -- the kernels of the second noise converge to `Z`
  have hflow' : FddTendsto (fun k => S.P (φ (ψ k)))
      (fun k q => flowPairings (kernelFlow η (S.eps (φ (ψ k))) (S.v (φ (ψ k)))
        (S.ξ' (φ (ψ k)))) q) P₁ (flowPairings Z) := by
    refine fddTendsto_congr_law hflow (fun k q => aemeasurable_pairing (S.eps_pos _)
      (S.v_pos _).le (side_facts hS _).2.2 (S.white' _).toIsWhiteNoise q.2 _) fun k => ?_
    exact Units.sameFddLaw_kernelFlow η (S.eps_pos _) (S.v_pos _).le
      (S.white' _).toIsWhiteNoise (S.white _).toIsWhiteNoise (fun q : FlowTest => q.1.1)
      (fun q => q.1.2.1) (fun q => q.1.2.2) (fun q => q.1.2.2.continuous.stronglyMeasurable)
  have hY := fddTendsto_comp_index hflow' (fun q : FlowTestNonneg => q.1)
  have : Nonempty (BasicObsOn {0}) := ⟨Sum.inr ⟨⟨(0, 1, 0), zero_lt_one⟩, le_rfl⟩⟩
  have : Nonempty FlowTestNonneg := ⟨⟨⟨(0, 1, 0), zero_lt_one⟩, le_rfl⟩⟩
  have hsum := fddTendsto_sum_of_indepFun (P₁ := P₁) (P₂ := P₁) (fun k n j₁ j₂ => by
    obtain ⟨f, hf, he⟩ := exists_vector (ae_past hS (φ (ψ k))) n j₁
    obtain ⟨g, hg, hge⟩ := exists_vector (ae_second hS (φ (ψ k))) n j₂
    exact indepFun_of_ae (S.indep' _).symm hf hg he hge) hfdd hY
  have hind3 := indep_three hν₀ hZ hind
  refine ⟨ψ, hψ, Ω₁ × Ω₁, inferInstance, P, inferInstance, fun ω => ν₀ ω.1,
    flowComp Z Prod.fst, flowComp Z Prod.snd, hν₀.comp measurable_fst, fun ω => hlf ω.1,
    isRandomFlow_comp hZ measurable_fst, isRandomFlow_comp hZ measurable_snd,
    isLimitPoint_comp hlp hmf, isLimitAlong_comp hla hmf, hind3.1, hind3.2, ?_, ?_⟩
  · intro n j
    have hv : Measurable fun ω (i : Fin n) => flowPairings Z (j i) ω :=
      Measurable.of_eval fun i => measurable_flowPairings hZ.measurable (j i)
    change P.map ((fun ω (i : Fin n) => flowPairings Z (j i) ω) ∘ Prod.snd) =
      P.map ((fun ω (i : Fin n) => flowPairings Z (j i) ω) ∘ Prod.fst)
    rw [← Measure.map_map hv measurable_snd, ← Measure.map_map hv measurable_fst, hms.map_eq,
      hmf.map_eq]
  · have e : Sum.elim (fun j (ω : Ω₁ × Ω₁) => basicObsOn {0} (fun _ => ν₀) Z j ω.1)
        (fun (q : FlowTestNonneg) (ω : Ω₁ × Ω₁) => flowPairings Z q.1 ω.2) =
        Sum.elim (basicObsOn {0} (fun _ (ω : Ω₁ × Ω₁) => ν₀ ω.1) (flowComp Z Prod.fst))
          (fun q : FlowTestNonneg => flowPairings (flowComp Z Prod.snd) q.1) := by
      funext j ω
      rcases j with (q | q) | q <;> rfl
    rw [← e]
    exact hsum

end KPZ.SHF.TwoFuturesProof
