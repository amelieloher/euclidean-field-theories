module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
public import KPZ.Proofs.SHF.KernelLimit.MomentsBound
public import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.SHF.KernelLimit.Tests
import KPZ.Proofs.SHF.KernelLimit.TestsApprox
import KPZ.Proofs.SHF.KernelLimit.TestsMean
import KPZ.Proofs.SHF.KernelLimit.FunctionsPositive
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# The gains converge jointly with the tests, in finite-dimensional law (SHF paper, Lemma 2.3)

Source: the proof of Lemma 2.3(c), (d), `paper-shf/sections/02-setting.tex:164-168`: "So by (b)
the kernels converge in law, jointly for finitely many arguments. The limit is finite ... and
it is positive ... Hence the gains converge in law at finitely many arguments."

The family `gainOrTest Z` is indexed by `(SmoothingTriple × Plane × Plane) ⊕ IntegrableTest`:
the gains `G^{Z,b}_{s,t}(x,y)` and the values `Z_{s,t}(f)` of Lemma 2.3(b). Along a sequence
`v_k → 0` with `𝒵^{(k)} → Z` (`FlowTendsto`), `fddTendsto_gainOrTest` gives their joint
convergence in finite-dimensional law, given the mean of limit points. The logarithm is
discontinuous at `0`; it is replaced by `u ↦ log max(u, λ)`, and `λ → 0` is Billingsley's
Theorem 3.2 (`fddTendsto_of_approx`), with the positivity of the limit
(`ae_flowKernel_toReal_pos`) and the Markov bound on the prelimit gains.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF

/-- The gains `G^{Z,b}_{s,t}(x,y)` and the values `Z_{s,t}(f)` of the integrable tests. -/
@[expose] public noncomputable def gainOrTest {Ω : Type*} (Z : Flow Ω) :
    (SmoothingTriple × Plane × Plane) ⊕ IntegrableTest → Ω → ℝ :=
  Sum.elim (fun g => flowGain Z g.1.1.1 g.1.1.2.1 g.1.1.2.2 g.2.1 g.2.2) (integrableTestValue Z)

/-- The integrable test behind each index: `p_b ⊗ p_b` for a gain. -/
@[expose] public noncomputable def gainIndexTest :
    (SmoothingTriple × Plane × Plane) ⊕ IntegrableTest → IntegrableTest :=
  Sum.elim (fun g => smoothingTest g.1 g.2.1 g.2.2) id

/-- The heat kernel `p_{t-s}(y-x)` of a gain index. -/
@[expose] public noncomputable def gainHeat (g : SmoothingTriple × Plane × Plane) : ℝ :=
  heatKernel (g.1.1.2.2 - g.1.1.2.1) (g.2.2 - g.2.1)

/-- The truncated logarithm `u ↦ log max(u/p, λ)` at the gain indices, the identity at the tests. -/
@[expose] public noncomputable def clipLog (lam : ℝ) :
    (SmoothingTriple × Plane × Plane) ⊕ IntegrableTest → ℝ → ℝ :=
  Sum.elim (fun g u => Real.log (max (u / gainHeat g) lam)) (fun _ u => u)

public theorem continuous_clipLog {lam : ℝ} (hlam : 0 < lam) (j) : Continuous (clipLog lam j) := by
  rcases j with g | t
  · exact ((continuous_id.div_const _).max continuous_const).log fun u =>
      (lt_of_lt_of_le hlam (le_max_right _ _)).ne'
  · exact continuous_id

/-- Finite-dimensional convergence is preserved by coordinatewise continuous maps. -/
public theorem FddTendsto.comp_continuous {J : Type*} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {X : ∀ k, J → Ω k → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : J → Ω' → ℝ} (h : FddTendsto P X P' Y) (φ : J → ℝ → ℝ)
    (hφ : ∀ j, Continuous (φ j)) :
    FddTendsto P (fun k j ω => φ j (X k j ω)) P' (fun j ω => φ j (Y j ω)) := by
  intro n j
  exact (h n j).continuous_comp (g := fun (u : Fin n → ℝ) i => φ (j i) (u i))
    (continuous_pi fun i => (hφ (j i)).comp (continuous_apply i))

public theorem gainHeat_pos (g : SmoothingTriple × Plane × Plane) : 0 < gainHeat g :=
  heatKernel_smoothingTriple_pos g.1 g.2.1 g.2.2

/-- Where `u/p ≥ λ`, the truncated logarithm is the logarithm. -/
private theorem clipLog_inl_eq {lam : ℝ} (g : SmoothingTriple × Plane × Plane) {u : ℝ}
    (hu : lam ≤ u / gainHeat g) : clipLog lam (Sum.inl g) u = Real.log (u / gainHeat g) := by
  simp only [clipLog, Sum.elim_inl, max_eq_left hu]

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- **Joint convergence of the gains and the tests in finite-dimensional law**, given the mean of
limit points (`02-setting.tex:164-168`). -/
public theorem fddTendsto_gainOrTest (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) :
    FddTendsto N.P (fun k => gainOrTest (seqFlow η v N k)) P (gainOrTest Z) := by
  have hb := kernelLimit_partTests_of hM η v hv hv0 N Ω P Z hZ hconv
  have hb' : FddTendsto N.P (fun k j ω => integrableTestValue (seqFlow η v N k) (gainIndexTest j) ω)
      P (fun j ω => integrableTestValue Z (gainIndexTest j) ω) := fun n j => hb n (gainIndexTest ∘ j)
  let lam : ℕ → ℝ := fun m => Real.exp (-((m : ℝ) + 1))
  have hlam : ∀ m, 0 < lam m := fun m => Real.exp_pos _
  have hX := fun m => FddTendsto.comp_continuous hb' (clipLog (lam m))
    (continuous_clipLog (hlam m))
  have hmeasZ : ∀ t : IntegrableTest, Measurable (integrableTestValue Z t) := fun t =>
    ((Measure.measurable_lintegral t.2.2.1).comp (hZ.measurable _ _)).ennreal_toReal
  have key := fddTendsto_of_approx (P := N.P) (P' := fun _ => P) (P'' := P)
    (fun m k j ω => clipLog (lam m) j (integrableTestValue (seqFlow η v N k) (gainIndexTest j) ω))
    (fun m j ω => clipLog (lam m) j (integrableTestValue Z (gainIndexTest j) ω))
    (fun k => gainOrTest (seqFlow η v N k)) (gainOrTest Z) hX
  refine key ?_ ?_ ?_
  · -- in the limit, `λ → 0` changes nothing almost surely
    refine fddTendsto_of_forall_measure_le _ _
      (fun m j => ((continuous_clipLog (hlam m) j).measurable.comp
        (hmeasZ _)).aemeasurable) (fun j => ?_) (fun j δ hδ ε hε => ?_)
    · rcases j with g | t
      · exact (measurable_flowGain_of (measurable_flowKernel_of_isRandomFlow hZ g.1 _ _)).aemeasurable
      · exact (hmeasZ t).aemeasurable
    have hae : ∀ᵐ ω ∂P, Tendsto
        (fun m => clipLog (lam m) j (integrableTestValue Z (gainIndexTest j) ω)) atTop
        (𝓝 (gainOrTest Z j ω)) := by
      rcases j with g | t
      · filter_upwards [ae_flowKernel_toReal_pos hM hv hv0 hZ hconv g.1 g.2.1 g.2.2] with ω hω
        have hpos : 0 < (flowKernel Z g.1.1.1 g.1.1.2.1 g.1.1.2.2 g.2.1 g.2.2 ω).toReal /
            gainHeat g := div_pos hω (gainHeat_pos g)
        have hlam0 : Tendsto lam atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          exact tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1
            tendsto_natCast_atTop_atTop)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlam0.eventually (ge_mem_nhds hpos)] with m hm
        simp only [gainIndexTest, Sum.elim_inl, integrableTestValue_smoothingTest]
        rw [clipLog_inl_eq g hm]
        rfl
      · exact ae_of_all _ fun ω => tendsto_const_nhds
    have hmeas : TendstoInMeasure P
        (fun m ω => clipLog (lam m) j (integrableTestValue Z (gainIndexTest j) ω)) atTop
        (gainOrTest Z j) :=
      tendstoInMeasure_of_tendsto_ae (fun m => ((continuous_clipLog (hlam m) j).measurable.comp
        (hmeasZ _)).aestronglyMeasurable) hae
    filter_upwards [(hmeas (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)).eventually
      (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε))] with m hm
    refine le_trans (measure_mono fun ω hω => ?_) hm
    simp only [mem_ofPred_eq, edist_dist, Real.dist_eq] at hω ⊢
    exact ENNReal.ofReal_le_ofReal hω
  · -- along the sequence, uniformly: the Markov bound
    intro j δ hδ ε hε
    rcases j with g | t
    · obtain ⟨M, hM0, hev⟩ := eventually_measure_abs_flowGain_ge_le η v hv hv0 N g.1 g.2.1 g.2.2
      have hsmall : ∀ᶠ m : ℕ in atTop, M / ((m : ℝ) + 1) ≤ ε := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually
          (ge_mem_nhds (show M * 0 < ε by rw [mul_zero]; exact hε))
        filter_upwards [h] with m hm
        rwa [mul_one_div] at hm
      filter_upwards [hsmall] with m hm
      filter_upwards [hev] with k hk
      have hsub : {ω | δ ≤ |clipLog (lam m) (Sum.inl g)
          (integrableTestValue (seqFlow η v N k) (gainIndexTest (Sum.inl g)) ω) -
            gainOrTest (seqFlow η v N k) (Sum.inl g) ω|} ⊆
          (fun ω => (flowKernel (seqFlow η v N k) g.1.1.1 g.1.1.2.1 g.1.1.2.2 g.2.1 g.2.2
            ω).toReal) ⁻¹' Iio (lam m * gainHeat g) := by
        intro ω hω
        simp only [mem_ofPred_eq, gainIndexTest, Sum.elim_inl,
          integrableTestValue_smoothingTest] at hω
        simp only [mem_preimage, mem_Iio]
        by_contra hge
        rw [not_lt, ← le_div_iff₀ (gainHeat_pos g)] at hge
        rw [clipLog_inl_eq g hge] at hω
        simp only [gainOrTest, Sum.elim_inl, flowGain, gainHeat, sub_self, abs_zero] at hω
        exact absurd hω (not_le.2 hδ)
      refine (measure_mono (hsub.trans (prelimit_subset hv k g.1 g.2.1 g.2.2 m))).trans ?_
      refine (measure_union_le _ _).trans ?_
      have hnull : N.P k {ω | ¬ flowKernel (seqFlow η v N k) g.1.1.1 g.1.1.2.1 g.1.1.2.2 g.2.1
          g.2.2 ω < ⊤} = 0 := by
        have h := ae_flowKernel_seqFlow_lt_top η v hv N k g.1 g.2.1 g.2.2
        rwa [ae_iff] at h
      rw [hnull, add_zero]
      exact (hk _ (by positivity)).trans (ENNReal.ofReal_le_ofReal hm)
    · refine Eventually.of_forall fun m => Eventually.of_forall fun k => ?_
      have he : {ω | δ ≤ |clipLog (lam m) (Sum.inr t)
          (integrableTestValue (seqFlow η v N k) (gainIndexTest (Sum.inr t)) ω) -
            gainOrTest (seqFlow η v N k) (Sum.inr t) ω|} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, clipLog, gainIndexTest, gainOrTest, Sum.elim_inr, id, sub_self,
          abs_zero, mem_empty_iff_false, iff_false, not_le]
        exact hδ
      rw [he, measure_empty]
      exact zero_le
  · intro k j
    rcases j with g | t
    · exact (measurable_flowGain_of (measurable_flowKernel_seqFlow η v hv N k g.1 _ _)).aemeasurable
    · exact (measurable_lintegral_kernelFlow η (N.white k).toIsWhiteNoise (Real.exp_pos _)
        (hv k).le t.2.1 t.2.2.1).ennreal_toReal.aemeasurable

end KPZ.SHF
