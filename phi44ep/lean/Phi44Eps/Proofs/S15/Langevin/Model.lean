module

public import Phi44Eps.Proofs.S15.Langevin.PathMap
public import Phi44Eps.Proofs.S15.Langevin.TorusLaw
public import Phi44Eps.Statements.S15.DynamicsStatements
import Phi44Eps.Proofs.Foundations.InteractionWeight.Noise
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.Foundations.PeriodicPath.Main
import Phi44Eps.Proofs.S15.Langevin.NoiseLaw

/-!
# The dynamics on all tori and on `ℤ³` with one noise

One noise `W` on `ℤ³` drives the dynamics on every torus: on the torus of side `n` the noise at a site is that of its representative in the cube, continued periodically
(`periodicNoise`; Step 2 of the proof of Proposition 15.6, `paper/phi44eps.tex`, line 5700, "the periodic noise that equals `ξ` on the cube"). The initial field is the first coordinate of
the product space `ℤ³`-fields × samples of the noise, with its own law for every torus, so no coupling of the initial fields is needed.

* `eq_map_of_torus`: the law of the paths of the dynamics on the torus is that of this solution.
* `map_eq_of_initial`: the law of the paths of any solution on `ℤ³` with the initial law `μ` is that of the solution on the product space.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.TorusLimit

variable {ε g m : ℝ}

/-- The periodic noise of the torus of side `n` that agrees with `W` in the cube. -/
@[expose] def periodicNoise {Ω : Type} (n : ℕ) (W : Site → ℝ≥0 → Ω → ℝ) (x : Site) : ℝ≥0 → Ω → ℝ := W (torusRep (torusProj n x))

private theorem torusRep_injective (n : ℕ) : Function.Injective (torusRep : TorusSite n → Site) := fun x y h => by
  rw [← torusProj_torusRep x, h, torusProj_torusRep]

private theorem summable_const_weight (hε : 0 ≤ ε) (c : ℝ) : Summable fun x => dynamicsWeight ε x * c := (DynWeight.summable_dynamicsWeight hε).mul_right c

/-- A periodic field is in the weighted class. -/
private theorem isWeightedField_periodic (hε : 0 ≤ ε) (n : ℕ) [NeZero n] (φ : TorusField n) : IsWeightedField ε (periodicField n φ) :=
  (summable_const_weight hε (∑ a, |φ a|)).of_nonneg_of_le (fun x => mul_nonneg (DynWeight.dynamicsWeight_pos ε x).le (abs_nonneg _)) fun x =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => |φ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (torusProj n x))) (DynWeight.dynamicsWeight_pos ε x).le

/-- A periodic noise is in the weighted class. -/
private theorem isWeightedDriver_periodic (hε : 0 ≤ ε) (n : ℕ) [NeZero n] {w : TorusSite n → ℝ≥0 → ℝ} (h0 : ∀ a, w a 0 = 0) (hc : ∀ a, Continuous (w a)) :
    IsWeightedDriver ε fun x => w (torusProj n x) := by
  refine ⟨fun x => h0 _, fun x => hc _, fun T => ?_⟩
  have hn : ∀ a, 0 ≤ ⨆ t : Icc (0 : ℝ≥0) T, |w a t| := fun a => Real.iSup_nonneg fun _ => abs_nonneg _
  exact (summable_const_weight hε (∑ a, ⨆ t : Icc (0 : ℝ≥0) T, |w a t|)).of_nonneg_of_le (fun x => mul_nonneg (DynWeight.dynamicsWeight_pos ε x).le (hn _)) fun x =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => ⨆ t : Icc (0 : ℝ≥0) T, |w a t|) (fun a _ => hn a) (Finset.mem_univ (torusProj n x)))
      (DynWeight.dynamicsWeight_pos ε x).le

theorem ae_noise_regular {X Ω : Type} [Countable X] [MeasurableSpace Ω] {P : Measure Ω} {W : X → ℝ≥0 → Ω → ℝ} (hW : IsSiteNoise W P) :
    ∀ᵐ ω ∂P, ∀ x, noisePath W ω x 0 = 0 ∧ Continuous (noisePath W ω x) :=
  ae_all_iff.2 fun x => (hW.brownian x).eval_zero_ae_eq_zero.and (hW.brownian x).cont

/-- Almost every field is in the weighted class, if the first moments are bounded. -/
theorem ae_isWeightedField (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {ν : Measure Field} [IsProbabilityMeasure ν] {M : ℝ≥0} (h : ∀ x, ∫⁻ ψ, ‖ψ x‖ₑ ∂ν ≤ M) :
    ∀ᵐ ψ ∂ν, IsWeightedField ε ψ :=
  (weightedDriverOfNoise ε hε Field ν).2 id M measurable_id fun x => (h x).trans_eq (ENNReal.ofReal_coe_nnreal).symm

/-- The data on the product space. -/
private theorem hasLaw_product {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ν : Measure Field) [IsProbabilityMeasure ν]
    {N : Ω → Site → ℝ≥0 → ℝ} (hN : AEMeasurable N P) : HasLaw (fun z : Field × Ω => (z.1, N z.2)) (ν.prod (P.map N)) (ν.prod P) := by
  have h1 : AEMeasurable (fun z : Field × Ω => z.1) (ν.prod P) := measurable_fst.aemeasurable
  have h2 : AEMeasurable (fun z : Field × Ω => N z.2) (ν.prod P) := hN.comp_snd
  refine ⟨h1.prodMk h2, ?_⟩
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map h1 h2).1 (indepFun_prod₀ (X := id) aemeasurable_id hN)
  have h4 : (ν.prod P).map (fun z => N z.2) = P.map N := by
    have h5 : AEMeasurable N ((ν.prod P).map Prod.snd) := by rwa [measurePreserving_snd.map_eq]
    have h6 := AEMeasurable.map_map_of_aemeasurable h5 measurable_snd.aemeasurable
    rw [measurePreserving_snd.map_eq] at h6
    exact h6.symm
  rw [h3, h4, measurePreserving_fst.map_eq]

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {W : Site → ℝ≥0 → Ω₀ → ℝ}

theorem aemeasurable_data (ν : Measure Field) [IsProbabilityMeasure ν] {V : Site → ℝ≥0 → Ω₀ → ℝ} (hV : AEMeasurable (noisePath V) P₀) :
    AEMeasurable (fun z : Field × Ω₀ => (z.1, noisePath V z.2)) (ν.prod P₀) := (hasLaw_product ν hV).aemeasurable

omit [MeasurableSpace Ω₀] in
/-- The periodic noise is a function of a noise on the torus. -/
private theorem noisePath_periodic (n : ℕ) (W : Site → ℝ≥0 → Ω₀ → ℝ) :
    noisePath (periodicNoise n W) = (fun (w : TorusSite n → ℝ≥0 → ℝ) x => w (torusProj n x)) ∘ noisePath fun a => W (torusRep a) := rfl

private theorem measurable_lift (n : ℕ) : Measurable fun (w : TorusSite n → ℝ≥0 → ℝ) (x : Site) => w (torusProj n x) :=
  Measurable.of_eval fun x => measurable_pi_apply (torusProj n x)

omit [IsProbabilityMeasure P₀] in
theorem aemeasurable_periodicNoise (n : ℕ) [NeZero n] (hW : IsSiteNoise W P₀) : AEMeasurable (noisePath (periodicNoise n W)) P₀ := by
  rw [noisePath_periodic]
  exact (measurable_lift n).comp_aemeasurable (aemeasurable_noisePath (isSiteNoise_precomp hW (torusRep_injective n)))

omit [IsProbabilityMeasure P₀] in
theorem ae_isWeightedDriver_periodicNoise (hε : 0 ≤ ε) (n : ℕ) [NeZero n] (hW : IsSiteNoise W P₀) :
    ∀ᵐ ω ∂P₀, IsWeightedDriver ε (noisePath (periodicNoise n W) ω) := by
  filter_upwards [ae_noise_regular hW] with ω hω
  exact isWeightedDriver_periodic hε n (w := fun a => noisePath W ω (torusRep a)) (fun a => (hω _).1) fun a => (hω _).2

/-- **The law of the dynamics on a torus** is that of the solution on `ℤ³` for the periodic data on the product space. -/
theorem eq_map_of_torus (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} (n : ℕ) [NeZero n] (lam : ℝ) (hW : IsSiteNoise W P₀) {Q : Measure C(ℝ≥0, Field)}
    (hQ : IsTorusDynamicsLaw ε g lam n Q) {Z : Field × Ω₀ → C(ℝ≥0, Field)} (hZ : AEMeasurable Z (((torusLaw n ε g lam 0 0).map (periodicField n)).prod P₀))
    (hs : ∀ᵐ z ∂((torusLaw n ε g lam 0 0).map (periodicField n)).prod P₀, Solves ε lam g.toReal (z.1, noisePath (periodicNoise n W) z.2) (Z z)) :
    Q = (((torusLaw n ε g lam 0 0).map (periodicField n)).prod P₀).map Z := by
  obtain ⟨β, hβ, hnoise⟩ := exists_noiseLaw
  obtain ⟨Ω, mΩ, P, W', φ, hP, ⟨hd, hsol⟩, Y, hY, hYφ⟩ := hQ
  have hπ := (continuous_periodicField n).measurable
  have hprob : IsProbabilityMeasure (torusLaw n ε g lam 0 0) := by
    rw [← hd.initial_law.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hd.initial_law.aemeasurable).2 hP
  have hprob' : IsProbabilityMeasure ((torusLaw n ε g lam 0 0).map (periodicField n)) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 hprob
  have hT := isSiteNoise_precomp hW (torusRep_injective n)
  have hdata := hasLaw_data hd
  have hmod := hasLaw_product ((torusLaw n ε g lam 0 0).map (periodicField n)) (aemeasurable_periodicNoise n hW)
  have hlift : Measurable (Prod.map (periodicField n) fun (w : TorusSite n → ℝ≥0 → ℝ) (x : Site) => w (torusProj n x)) := hπ.prodMap (measurable_lift n)
  rw [← hY.map_eq]
  refine map_eq_of_data hε ENNReal.toReal_nonneg
    (p := (Prod.map (periodicField n) fun (w : TorusSite n → ℝ≥0 → ℝ) (x : Site) => w (torusProj n x)) ∘ fun ω => (φ 0 ω, noisePath W' ω))
    (hlift.comp_aemeasurable hdata.aemeasurable) hmod.aemeasurable ?_ hY.aemeasurable hZ ?_ hs
  · have hW' := hnoise (TorusSite n) Ω P W' hd.noise
    have hW₀ := hnoise (TorusSite n) Ω₀ P₀ _ hT
    rw [← AEMeasurable.map_map_of_aemeasurable hlift.aemeasurable hdata.aemeasurable, hdata.map_eq, hmod.map_eq, hW'.map_eq,
      ← Measure.map_prod_map _ _ hπ (measurable_lift n), noisePath_periodic,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_lift n).aemeasurable hW₀.aemeasurable, hW₀.map_eq]
  · filter_upwards [hsol, hYφ, ae_noise_regular hd.noise] with ω h1 h2 h3
    refine ⟨isWeightedField_periodic hε.1 n _, isWeightedDriver_periodic hε.1 n (fun a => (h3 a).1) fun a => (h3 a).2, h2 0, ?_⟩
    have h4 := (periodicLangevinPath ε hε n lam g.toReal (noisePath W' ω) fun t => φ t ω).1 h1
    rwa [show (Y ω : ℝ≥0 → Field) = fun t x => φ t ω (torusProj n x) from funext h2]

/-- **The law of a solution on `ℤ³`** with the initial law `μ` is that of the solution on the product space. -/
theorem map_eq_of_initial (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) {μ : Measure Field} [IsProbabilityMeasure μ] (hW : IsSiteNoise W P₀) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W' : Site → ℝ≥0 → Ω → ℝ} {φ₀ : Ω → Field} (hd : IsNoiseWithInitialField μ W' φ₀ P)
    {Z : Field × Ω₀ → C(ℝ≥0, Field)} (hZ : AEMeasurable Z (μ.prod P₀)) (hs : ∀ᵐ z ∂μ.prod P₀, Solves ε m g (z.1, noisePath W z.2) (Z z))
    {Y : Ω → C(ℝ≥0, Field)} (hY : AEMeasurable Y P) (hs' : ∀ᵐ ω ∂P, Solves ε m g (φ₀ ω, noisePath W' ω) (Y ω)) : P.map Y = (μ.prod P₀).map Z := by
  obtain ⟨β, hβ, hnoise⟩ := exists_noiseLaw
  have hdata := hasLaw_data hd
  have hW₀ := hnoise Site Ω₀ P₀ W hW
  have hmod := hasLaw_product μ hW₀.aemeasurable
  refine map_eq_of_data hε hg hdata.aemeasurable hmod.aemeasurable ?_ hY hZ hs' hs
  rw [hdata.map_eq, hmod.map_eq, hW₀.map_eq, (hnoise Site Ω P W' hd.noise).map_eq]

end Phi44Eps.Proofs.TorusLimit
