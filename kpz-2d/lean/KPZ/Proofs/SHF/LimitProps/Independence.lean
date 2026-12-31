module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.LimitProps.Law
import KPZ.Proofs.SHF.LimitProps.Slab
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.Integration

/-!
# Independence over disjoint intervals of time for a limit point

Proof of `KPZ.SHF.LimitIndependence.Stmt` (used as (a5), `paper-shf/sections/04-stationary.tex:49`).

* For the kernels of a regular white noise, a pairing at a test `(s, t, f)` agrees almost surely
  with a function of the noise in `[s, t] × ℝ²` (`LimitProps.ae_pairing_slab`). The noises in
  `(-∞, u] × ℝ²` and `[u, ∞) × ℝ²` are independent (`Foundations.noiseIndependence`; the two
  regions meet in a null set). So finitely many pairings at tests in `(-∞, u]` are independent of
  finitely many at tests in `[u, ∞)`: the means of products of bounded continuous functions
  factorise (`prodBcf_kernelFlow`).
* This identity passes to the limit in law (`prodBcf_of_fddTendsto`), and for the limit it gives
  the independence of the two processes of pairings (Mathlib's
  `ProbabilityTheory.process_indepFun_process_of_bcf`), that is of the σ-algebras `flowSigma`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BoundedContinuousFunction

namespace KPZ.SHF.LimitProps

/-- The means of products of bounded continuous functions of two finite subfamilies factorise. -/
public def ProdBcf {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) {S T : Type*}
    (X : S → Ω₀ → ℝ) (Y : T → Ω₀ → ℝ) : Prop :=
  ∀ (I : Finset S) (K : Finset T) (f : (I → ℝ) →ᵇ ℝ) (g : (K → ℝ) →ᵇ ℝ),
    ∫ ω, f (fun i => X i ω) * g (fun i => Y i ω) ∂μ =
      (∫ ω, f (fun i => X i ω) ∂μ) * ∫ ω, g (fun i => Y i ω) ∂μ

section Generic

variable {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Factorisation passes to limits in law.** -/
public theorem prodBcf_of_fddTendsto {S T : Type*} (a : S → J) (b : T → J)
    {X : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ} (h : FddTendsto P X P' Y)
    (hk : ∀ k, ProdBcf (P k) (fun s => X k (a s)) (fun t => X k (b t))) :
    ProdBcf P' (fun s => Y (a s)) (fun t => Y (b t)) := by
  intro I K f g
  classical
  let e := Fintype.equivFin (I ⊕ K)
  let j : Fin (Fintype.card (I ⊕ K)) → J := fun m =>
    Sum.elim (fun i : I => a i) (fun i : K => b i) (e.symm m)
  let F₁ := f.compContinuous
    (⟨fun x i => x (e (Sum.inl i)), by fun_prop⟩ : C(Fin (Fintype.card (I ⊕ K)) → ℝ, I → ℝ))
  let F₂ := g.compContinuous
    (⟨fun x i => x (e (Sum.inr i)), by fun_prop⟩ : C(Fin (Fintype.card (I ⊕ K)) → ℝ, K → ℝ))
  have t₁ := tendsto_integral_of_fddTendsto h j F₁
  have t₂ := tendsto_integral_of_fddTendsto h j F₂
  have t₃ := tendsto_integral_of_fddTendsto h j (F₁ * F₂)
  simp only [F₁, F₂, j, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at t₁ t₂ t₃
  have e₃ : (fun k => ∫ ω, f (fun i => X k (a i) ω) * g (fun i => X k (b i) ω) ∂P k) =
      fun k => (∫ ω, f (fun i => X k (a i) ω) ∂P k) * ∫ ω, g (fun i => X k (b i) ω) ∂P k :=
    funext fun k => hk k I K f g
  rw [e₃] at t₃
  exact tendsto_nhds_unique t₃ (t₁.mul t₂)

end Generic

/-- The σ-algebra of the pairings at a set of tests is that of the process of these pairings. -/
public theorem flowSigma_eq_comap {Ω : Type*} (Z : Flow Ω) (A : Set FlowTest) :
    flowSigma Z A =
      MeasurableSpace.comap (fun ω (s : A) => flowPairings Z s ω) MeasurableSpace.pi := by
  simp only [flowSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rw [iSup_subtype']
  rfl

/-- The noises before and after `u` are independent. -/
theorem indep_past_future {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (u : ℝ) :
    Indep (noiseSigma ξ (Iic u ×ˢ univ)) (noiseSigma ξ (Ici u ×ˢ univ)) P := by
  have hnull : spaceTimeMeasure ⊤ (Iic u ×ˢ (univ : Set Plane) ∩ Ici u ×ˢ univ) = 0 := by
    refine measure_mono_null (t := ({u} : Set ℝ) ×ˢ (univ : Set Plane)) ?_ ?_
    · rintro p ⟨⟨h₁, -⟩, h₂, -⟩
      exact ⟨le_antisymm h₁ h₂, trivial⟩
    · refine nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 Measure.restrict_le_self _).trans_eq ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  let S : Bool → Set (ℝ × Plane) := fun b => if b then Iic u ×ˢ univ else Ici u ×ˢ univ
  have hS : Pairwise fun i j => spaceTimeMeasure ⊤ (S i ∩ S j) = 0 := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · simpa only [S, Bool.false_eq_true, ite_false, ite_true, inter_comm] using hnull
    · simpa only [S, Bool.false_eq_true, ite_false, ite_true] using hnull
    · exact absurd rfl hij
  have h := (Foundations.noiseIndependence ⊤ Ω P ξ hξ S hS).indep (i := true) (j := false)
    (by decide)
  simpa only [S, ite_true, Bool.false_eq_true, ite_false] using h

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- **Independence of the kernels over `(-∞, u]` and `[u, ∞)`**, in the form of factorising
means of bounded continuous functions of finitely many pairings. -/
public theorem prodBcf_kernelFlow (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (u : ℝ) :
    ProdBcf P (fun s : {q : FlowTest | q.1.2.1 ≤ u} => flowPairings (kernelFlow η d v ξ) s)
      (fun t : {q : FlowTest | u ≤ q.1.1} => flowPairings (kernelFlow η d v ξ) t) := by
  intro I K f g
  choose G hGm hGe using fun q => ae_pairing_slab η hd hv hξ q
  have hle : ∀ R, noiseSigma ξ R ≤ ‹MeasurableSpace Ω› := fun R =>
    Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hm₁ : Measurable[noiseSigma ξ (Iic u ×ˢ univ)] fun ω (i : I) => G (i : FlowTest) ω := by
    refine @measurable_pi_iff Ω I (fun _ => ℝ) (noiseSigma ξ (Iic u ×ˢ univ)) _ _ |>.2 fun i => ?_
    refine (hGm i).mono (Foundations.Regional.noiseSigma_mono (prod_mono ?_ subset_rfl)) le_rfl
    exact fun x hx => hx.2.trans i.1.2
  have hm₂ : Measurable[noiseSigma ξ (Ici u ×ˢ univ)] fun ω (i : K) => G (i : FlowTest) ω := by
    refine @measurable_pi_iff Ω K (fun _ => ℝ) (noiseSigma ξ (Ici u ×ˢ univ)) _ _ |>.2 fun i => ?_
    refine (hGm i).mono (Foundations.Regional.noiseSigma_mono (prod_mono ?_ subset_rfl)) le_rfl
    exact fun x hx => (show u ≤ (i : FlowTest).1.1 from i.1.2).trans hx.1
  have hX : ∀ᵐ ω ∂P, (fun i : I => flowPairings (kernelFlow η d v ξ) i ω) =
      fun i : I => G (i : FlowTest) ω := by
    filter_upwards [ae_all_iff.2 fun i : I => hGe (i : FlowTest)] with ω hω
    exact funext hω
  have hY : ∀ᵐ ω ∂P, (fun i : K => flowPairings (kernelFlow η d v ξ) i ω) =
      fun i : K => G (i : FlowTest) ω := by
    filter_upwards [ae_all_iff.2 fun i : K => hGe (i : FlowTest)] with ω hω
    exact funext hω
  have hind : IndepFun (fun ω (i : I) => G (i : FlowTest) ω)
      (fun ω (i : K) => G (i : FlowTest) ω) P :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indep_past_future hξ.toIsWhiteNoise u) hm₂.comap_le) hm₁.comap_le
  have hf := (map_continuous f).measurable.comp (hm₁.mono (hle _) le_rfl)
  have hg := (map_continuous g).measurable.comp (hm₂.mono (hle _) le_rfl)
  have key := (hind.comp (map_continuous f).measurable (map_continuous g).measurable)
    |>.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable
  dsimp only
  have e₁ : ∫ ω, f (fun i : I => flowPairings (kernelFlow η d v ξ) i ω) *
      g (fun i : K => flowPairings (kernelFlow η d v ξ) i ω) ∂P =
      ∫ ω, f (fun i : I => G (i : FlowTest) ω) * g (fun i : K => G (i : FlowTest) ω) ∂P :=
    integral_congr_ae (by filter_upwards [hX, hY] with ω h₁ h₂; rw [h₁, h₂])
  have e₂ : ∫ ω, f (fun i : I => flowPairings (kernelFlow η d v ξ) i ω) ∂P =
      ∫ ω, f (fun i : I => G (i : FlowTest) ω) ∂P :=
    integral_congr_ae (by filter_upwards [hX] with ω h₁; rw [h₁])
  have e₃ : ∫ ω, g (fun i : K => flowPairings (kernelFlow η d v ξ) i ω) ∂P =
      ∫ ω, g (fun i : K => G (i : FlowTest) ω) ∂P :=
    integral_congr_ae (by filter_upwards [hY] with ω h₂; rw [h₂])
  rw [e₁, e₂, e₃]
  exact key

end KPZ.SHF.LimitProps

namespace KPZ.SHF

open LimitProps

/-- **Independence over disjoint intervals of time for a limit point** (used as (a5),
`04-stationary.tex:49`): the pairings at the tests in `(-∞, u]` are independent of those in
`[u, ∞)`. -/
public theorem limitIndependence : LimitIndependence.Stmt := by
  intro η Ω _ P _ Z hZ u
  obtain ⟨-, v, hv, -, N, hN⟩ := hZ
  have hd (k : ℕ) : 0 < refCutoff (v k) := Real.exp_pos _
  have hlim := prodBcf_of_fddTendsto (Subtype.val : {q : FlowTest | q.1.2.1 ≤ u} → FlowTest)
    (Subtype.val : {q : FlowTest | u ≤ q.1.1} → FlowTest) hN
    fun k => prodBcf_kernelFlow η (hd k) (hv k).le (N.white k) u
  have hind := process_indepFun_process_of_bcf (P := P)
    (X := fun (s : {q : FlowTest | q.1.2.1 ≤ u}) => flowPairings Z s)
    (Y := fun (t : {q : FlowTest | u ≤ q.1.1}) => flowPairings Z t)
    (fun s => aemeasurable_of_fddTendsto hN s) (fun t => aemeasurable_of_fddTendsto hN t) hlim
  rw [flowSigma_eq_comap, flowSigma_eq_comap]
  exact hind

end KPZ.SHF
