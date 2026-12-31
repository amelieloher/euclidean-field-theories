module

public import KPZ.Statements.Sec09a.Signal
public import Mathlib.Probability.Moments.Variance
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec09a.ForecastOne.Entropy
import KPZ.Proofs.Sec09a.ForecastOne.Lattice
import KPZ.Proofs.Sec09a.ForecastOne.Lists
public import KPZ.Proofs.Sec09a.ForecastOne.RunEnergy
import Mathlib.MeasureTheory.Function.Floor

/-!
# Tests at the cuts

The test list in Step 1 of the proof of Lemma 9.11 and the
conditional moments of the local test with deterministic zero endpoints.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.ForecastOne

@[expose] public def listedEvent {Ω : Type*} (k : ℝ) (K : Ω → Finset (Fin 2 → ℤ)) : Set (Ω × Path) :=
  {p | squareIndex 0 (p.2 k) ∈ K p.1}

public theorem measurable_listedEvent {Ω : Type*} [MeasurableSpace Ω] {k : ℝ}
    {K : Ω → Finset (Fin 2 → ℤ)} (hK : ∀ F, MeasurableSet {ω | K ω = F}) :
    MeasurableSet (listedEvent k K) := by
  classical
  have hidx : Measurable (fun x : Path => squareIndex 0 (x k)) := by
    refine measurable_pi_iff.2 fun i => ?_
    have h : Measurable (fun x : Path => x k i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (ContinuousMap.measurable_eval k)
    simpa only [squareIndex, neg_zero, zpow_zero, one_mul] using h.floor
  have he : listedEvent k K = ⋃ F : Finset (Fin 2 → ℤ),
      {ω | K ω = F} ×ˢ ((fun x : Path => squareIndex 0 (x k)) ⁻¹' (F : Set (Fin 2 → ℤ))) := by
    ext p
    simp only [listedEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
      Finset.mem_coe]
    exact ⟨fun h => ⟨K p.1, rfl, h⟩, fun ⟨F, hF, h⟩ => hF ▸ h⟩
  rw [he]
  exact .iUnion fun F => (hK F).prod (hidx (F.finite_toSet.measurableSet))

public noncomputable def matchEvent {Ω : Type*} (k : ℕ) (D : ℕ)
    (K : Ω → Finset (Fin 2 → ℤ)) : Set (Ω × Path) :=
  {p | ∃ i ∈ testList D (K p.1),
    ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • p.2 ((k : ℝ) + 1 / 4) + p.2 ((k : ℝ) + 3 / 4)) -
      latticePoint i.1‖ ≤ 1 ∧
    ‖(2 : ℝ) • (p.2 ((k : ℝ) + 3 / 4) - p.2 ((k : ℝ) + 1 / 4)) - latticePoint i.2‖ ≤ 1}

public theorem listed_subset_match_union {Ω : Type*} (k D : ℕ)
    (K : Ω → Finset (Fin 2 → ℤ)) :
    listedEvent k K ⊆ matchEvent k D K ∪ {p | (D : ℝ) < increments k p.2} := by
  intro p hp
  by_cases h : (D : ℝ) < increments k p.2
  · exact Or.inr h
  · have hh : ‖p.2 ((k : ℝ) + 1 / 4) - p.2 k‖ +
        ‖p.2 ((k : ℝ) + 3 / 4) - p.2 ((k : ℝ) + 1 / 4)‖ ≤ (D : ℝ) := by
      simpa only [increments] using le_of_not_gt h
    exact Or.inl (match_of_listed hp hh)

@[expose, instance_reducible] public def conditioning {Ω : Type*} (ξ : NoiseSpace ⊤ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  noiseSigma ξ (timeSlab ((k : ℝ) + 1 / 4) ((k : ℝ) + 3 / 4))ᶜ

@[expose, instance_reducible] public def reading {Ω : Type*} (ξ : NoiseSpace ⊤ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  noiseSigma ξ (timeSlab 0 k) ⊔ noiseSigma ξ (timeSlab ((k : ℝ) + 1 / 4) ((k : ℝ) + 3 / 4))

open Foundations.Regional in
public theorem reading_le_conditioning {Ω : Type*} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {i j : ℕ} (h : i < j) : reading ξ i ≤ conditioning ξ j := by
  have hr : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  apply sup_le <;> apply noiseSigma_mono
  · intro p hp hp'
    have hh : p.1 ≤ (i : ℝ) := hp.1.2
    have hu : (j : ℝ) + 1 / 4 ≤ p.1 := hp'.1.1
    linarith
  · intro p hp hp'
    have h₁ : p.1 ≤ (i : ℝ) + 3 / 4 := hp.1.2
    have h₂ : (j : ℝ) + 1 / 4 ≤ p.1 := hp'.1.1
    linarith

private theorem past_le_conditioning {Ω : Type*} {ξ : NoiseSpace ⊤ → Ω → ℝ} (k : ℕ) :
    noiseSigma ξ (timeSlab 0 k) ≤ conditioning ξ k := by
  apply Foundations.Regional.noiseSigma_mono
  intro p hp hp'
  have hu : p.1 ≤ (k : ℝ) := hp.1.2
  have hl : (k : ℝ) + 1 / 4 ≤ p.1 := hp'.1.1
  linarith

private theorem indep_compl {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (s : Set (ℝ × Plane)) : Indep (noiseSigma ξ sᶜ) (noiseSigma ξ s) P := by
  let S : Bool → Set (ℝ × Plane) := fun b => if b then s else sᶜ
  have hS : Pairwise (fun i j => spaceTimeMeasure ⊤ (S i ∩ S j) = 0) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [S]
  have hi := Foundations.noiseIndependence ⊤ Ω P ξ hξ S hS
  have hh : Indep (noiseSigma ξ (S false)) (noiseSigma ξ (S true)) P :=
    hi.indep (show false ≠ true by decide)
  simpa only [S, Bool.false_eq_true, ite_false, ite_true] using hh

private theorem active_Icc (x y : ℝ) : IsActiveSet (Set.Icc x y) := by
  classical
  refine ⟨{Set.Icc x y}, ?_, by simp⟩
  intro K hK
  obtain rfl : K = Set.Icc x y := Finset.mem_singleton.1 hK
  exact ⟨Set.ordConnected_Icc, isCompact_Icc.isBounded⟩

private theorem cards_mul (D : ℕ) (L : Finset (Fin 2 → ℤ)) {n' : ℝ}
    (hcard : (L.card : ℝ) ≤ n') :
    ((testList D L).image Prod.fst).card ≤ ⌊n'⌋₊ * (2 * (D + 2) + 1) ^ 2 :=
  (positionCount D L).trans (Nat.mul_le_mul_right _ (Nat.le_floor hcard))

public theorem cutTests_of (h1 : LocalTest.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v, TwoSidedWindow Cw d v → ∀ N a n k : ℕ, IsForecastRun N a n →
        k ∈ Finset.Ico a (a + n) →
      ∀ (D : ℕ) (n' : ℝ) (K : Ω → Finset (Fin 2 → ℤ)),
        (∀ ω, ((K ω).card : ℝ) ≤ n') →
        (∀ F, MeasurableSet[noiseSigma ξ (timeSlab 0 k)] {ω | K ω = F}) →
        ∃ V : Ω → ℝ, Measurable[reading ξ k] V ∧ MemLp V 2 P ∧
          condExp (conditioning ξ k) P V =ᵐ[P] 0 ∧
          (∫ ω, V ω ^ 2 ∂P) ≤
            B * ((2 * (D + 2) + 1 : ℝ) ^ 2 * ((2 * (2 * D + 1) + 1 : ℝ) ^ 2) ^ 2) * n' ∧
          c * ((heightSampledLaw η d v P ξ N).real (matchEvent k D K)) ^ 4 ≤
            ∫ ω, twoEndedHeight η d v ξ 0 N 0 0 ω * V ω ∂P := by
  classical
  obtain ⟨B, c, hB, hc, htest⟩ := h1 η Cw hCw
  refine ⟨B, c, hB, hc, ?_⟩
  intro Ω mΩ P _ ξ hξ d v hw N a n k hr hk D n' K hK hKm
  let I := Set.Icc (1 : ℝ) (N - 1)
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  let Z := mass η d v ξ I 0 N ν
  let F := twoEndedHeight η d v ξ 0 N 0 0
  let L : Ω → Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) := testList D ∘ K
  let η₁ := (2 * (D + 2) + 1 : ℕ) ^ 2
  let η₂ := (2 * (2 * D + 1) + 1 : ℕ) ^ 2
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from le_trans (by decide) hr.1)
  have hF : MemLp F 2 P := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le
    le_top Ω P ξ hξ.toIsWhiteNoise 0 N (by linarith) 0 0 2 (by simp)
  have hZM : Z = twoEndedMass η d v ξ 0 N 0 0 := by
    funext ω
    rw [twoEndedMass, zero_add]
  have hZ := height_mass_eq_exp (η := η) hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hN
  have hmass : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ⊤ := by
    rw [hZM]
    filter_upwards [hZ] with ω hω
    rw [hω]
    exact ⟨ENNReal.ofReal_pos.2 (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  have hlog : (fun ω => Real.log (Z ω).toReal) =ᵐ[P] F := by
    rw [hZM]
    filter_upwards [hZ] with ω hω
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hν : endpointSigma ν = ⊥ :=
    MeasurableSpace.comap_const (Measure.dirac ((0, 0) : Plane × Plane))
  obtain ⟨hstart, hend⟩ := run_bounds hr hk
  have hactive : Set.Icc (k : ℝ) (k + 1) ⊆ I :=
    Set.Icc_subset_Icc hstart hend
  have htime : Set.Icc (k : ℝ) (k + 1) ⊆ Set.Icc 0 (N : ℝ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hind : Indep (endpointSigma ν ⊔ noiseSigma ξ (timeSlab k (k + 1))ᶜ)
      (noiseSigma ξ (timeSlab k (k + 1))) P := by
    rw [hν, bot_sup_eq]
    exact indep_compl hξ.toIsWhiteNoise _
  have hLm (m : MeasurableSpace Ω) (hle : noiseSigma ξ (timeSlab 0 k) ≤ m)
      (A : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))) : MeasurableSet[m] {ω | L ω = A} := by
    have he : {ω | L ω = A} =
        ⋃ F₀ : Finset (Fin 2 → ℤ), ⋃ _ : testList D F₀ = A, {ω | K ω = F₀} := by
      ext ω
      simp only [L, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h => ⟨K ω, h, rfl⟩, fun ⟨_, h, h'⟩ => h' ▸ h⟩
    rw [he]
    exact .iUnion fun F₀ => .iUnion fun _ => hle _ (hKm F₀)
  have hL : IsRandomFinsetIn P
      (endpointSigma ν ⊔ noiseSigma ξ (timeSlab (k + 1 / 4) (k + 3 / 4))ᶜ) L := by
    rw [hν, bot_sup_eq]
    exact fun A => ⟨_, hLm (conditioning ξ k) (past_le_conditioning k) A, Filter.EventuallyEq.rfl⟩
  obtain ⟨f, hfm, _, hf⟩ := htest ⊤ le_top Ω P ξ hξ d v hw k
  have hlocal := hf I 0 N ν inferInstance (active_Icc _ _) (by linarith) hactive htime hind hmass
    (hF.ae_eq hlog.symm) (⌊n'⌋₊ * η₁) η₂ L hL (fun ω => cards_mul D (K ω) (hK ω))
    (fun ω => velocityCount D (K ω)) (fun _ _ _ _ _ h => separated h)
  let V : Ω → ℝ := fun ω => ∑ i ∈ L ω, (f i ω - ∫ ω', f i ω' ∂P)
  have hVL (A) : MeasurableSet[reading ξ k] {ω | L ω = A} := hLm _ le_sup_left A
  have hVf (i) : Measurable[reading ξ k] (fun ω => f i ω - ∫ ω', f i ω' ∂P) :=
    ((hfm i).mono (show _ ≤ reading ξ k from le_sup_right) le_rfl).sub_const _
  have hVm : Measurable[reading ξ k] V :=
    @measurable_list_sum Ω _ (reading ξ k) _ L hVL _ hVf
  have hVm₀ : Measurable V := hVm.mono
    (sup_le (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
      (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)) le_rfl
  have hV₂ : MemLp V 2 P := (memLp_two_iff_integrable_sq hVm₀.aestronglyMeasurable).2 hlocal.2.1
  have hH : conditioning ξ k ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hmean := hlocal.2.2.2.1
  have hsecond := hlocal.2.2.2.2.1
  rw [hν, bot_sup_eq] at hmean hsecond
  have hcov := hlocal.2.2.2.2.2
  refine ⟨V, hVm, hV₂, hmean, ?_, ?_⟩
  · rw [← integral_condExp (f := fun ω => V ω ^ 2) hH]
    have hbnd := integral_mono_ae integrable_condExp (integrable_const _) hsecond
    refine hbnd.trans ?_
    rw [integral_const]
    have hp : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [hp, one_smul]
    obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (show P Set.univ ≠ 0 by simp)
    have hn' : 0 ≤ n' := (Nat.cast_nonneg (K ω).card).trans (hK ω)
    have hfloor := Nat.floor_le hn'
    dsimp only [η₁, η₂]
    push_cast
    calc
      _ = B * ((2 * (D + 2) + 1 : ℝ) ^ 2 * ((2 * (2 * D + 1) + 1 : ℝ) ^ 2) ^ 2) * ⌊n'⌋₊ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)
  · change c * ((heightSampledLaw η d v P ξ N).real (matchEvent k D K)) ^ 4 ≤
      ∫ ω, V ω * Real.log (Z ω).toReal ∂P at hcov
    have he : (fun ω => V ω * Real.log (Z ω).toReal) =ᵐ[P] fun ω => V ω * F ω :=
      hlog.mono fun ω hω => congrArg (V ω * ·) hω
    rw [integral_congr_ae he] at hcov
    simpa only [mul_comm] using hcov

end KPZ.ForecastOne
