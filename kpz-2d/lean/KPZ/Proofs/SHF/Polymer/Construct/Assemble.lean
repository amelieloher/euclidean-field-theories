module

public import KPZ.Proofs.SHF.Polymer.Unique
public import KPZ.Proofs.SHF.Polymer.Construct.Ident

/-!
# Existence of the polymer of a flow from an approximating sequence (`PolymerExists.Stmt`)

Source: `paper-shf/sections/07-polymer.tex:47-64` (proof of Theorem E(a), Steps 1-4),
the fact that the polymer of a limit point is a function of the flow, `𝐏_T = Φ_T(Z)`, and
`IsPolymerOf` (the polymer is defined by its finite-dimensional integrals).

`exists_isPolymerOf_of_approx`: let `Z` be a flow on `(Ω, P)` and `b < T - b`. Suppose that
* for every finite-dimensional test `q = (t, ψ)` on `[b, T - b]` (`FddTest`), the ratio
  `N^ς(ψ)/N^ς(1)` of (e.flow.gaps) converges in probability as `ς → 0⁺` to some `R_q`
  (this is (CM1) of `07-polymer.tex:13` for the numerator and the denominator together with
  `N^*(1) > 0` a.s., see `tendstoInMeasure_div`);
* there are random probability measures `Q_k` on `C([b, T-b], ℝ²)`, on any probability spaces,
  tight in law, such that for every finite family of tests the integrals `(∫ g_{q_j} dQ_k)_j`
  converge in law to `(R_{q_j})_j` (for the polymers `𝐏^{v_k}_T` of the mollified equation this is
  Steps 1-3 of the proof of Theorem E(a), `07-polymer.tex:48-58`).
Then `Z` has a polymer: there is `Pol` with `IsPolymerOf P Z b T h Pol`.

Proof: the identification lemma (`Construct/Ident.lean`) applied to the countable determining
family of monomials of `Unique.lean`, augmented by one test `q`, gives a measurable `Pol_q` whose
integrals are `R` at these tests; by uniqueness (`eq_of_forall_mono`) all `Pol_q` agree almost
surely, so one `Pol` has `∫ g_q dPol = R_q` a.s. for every test `q`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerConstruct

open PolymerUnique

/-! ### Finite-dimensional tests -/

/-- A finite-dimensional test of a path on `[a, c]`: times `a = t_0 < … < t_{m+1} = c` and a
bounded continuous function of the positions at these times. -/
structure FddTest (a c : ℝ) where
  /-- The number of interior times. -/
  m : ℕ
  /-- The times. -/
  t : Fin (m + 2) → ℝ
  strictMono : StrictMono t
  first : t 0 = a
  last : t (Fin.last (m + 1)) = c
  /-- The function of the positions. -/
  ψ : (Fin (m + 2) → Plane) →ᵇ ℝ

variable {a c : ℝ}

/-- The positions of a path at the times `t`, as a continuous map. -/
def evalTimes (h : a ≤ c) {n : ℕ} (t : Fin n → ℝ) : C(PathOn a c, Fin n → Plane) :=
  ⟨fun X i => evalPath h X (t i), continuous_pi fun i =>
    continuous_eval_const (Set.projIcc a c h (t i))⟩

/-- A test as a bounded continuous function of the path: `X ↦ ψ(X_{t_0}, …, X_{t_{m+1}})`. -/
def FddTest.fn (h : a ≤ c) (q : FddTest a c) : PathOn a c →ᵇ ℝ :=
  q.ψ.compContinuous (evalTimes h q.t)

theorem FddTest.fn_apply (h : a ≤ c) (q : FddTest a c) (X : PathOn a c) :
    q.fn h X = q.ψ (fun i => evalPath h X (q.t i)) := rfl

/-! ### Two lemmas on convergence -/

/-- Convergence in law is not affected by changing the limit on a null set. -/
theorem tendstoInDistribution_congr_limit {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ k, Ωk k → E} {Y Y' : Ω → E}
    (hX : TendstoInDistribution X atTop Y Pk P) (hYY' : Y =ᵐ[P] Y') :
    TendstoInDistribution X atTop Y' Pk P := by
  have hY' : AEMeasurable Y' P := hX.aemeasurable_limit.congr hYY'
  refine ⟨hX.forall_aemeasurable, hY', ?_⟩
  have heq : (⟨P.map Y, inferInstance⟩ : ProbabilityMeasure E) = ⟨P.map Y', inferInstance⟩ :=
    Subtype.ext (Measure.map_congr hYY')
  rw [← heq]
  exact hX.tendsto

/-- Ratios of families that converge in probability converge in probability, when the limit of
the denominators does not vanish. -/
theorem tendstoInMeasure_div {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated] {f g : ι → α → ℝ} {F G : α → ℝ}
    (hf : ∀ i, AEMeasurable (f i) μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hfF : TendstoInMeasure μ f l F) (hgG : TendstoInMeasure μ g l G)
    (hG : ∀ᵐ x ∂μ, G x ≠ 0) :
    TendstoInMeasure μ (fun i x => f i x / g i x) l (fun x => F x / G x) := by
  intro ε hε
  rw [tendsto_iff_seq_tendsto]
  intro ns hns
  have key : TendstoInMeasure μ (fun n x => f (ns n) x / g (ns n) x) atTop
      (fun x => F x / G x) := by
    refine (exists_seq_tendstoInMeasure_atTop_iff (f := fun n x => f (ns n) x / g (ns n) x)
      (fun n => ((hf (ns n)).div (hg (ns n))).aestronglyMeasurable)).2 fun φ hφ => ?_
    obtain ⟨ψ, hψ, hψae⟩ := ((hfF.comp hns).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨χ, hχ, hχae⟩ :=
      (((hgG.comp hns).comp hφ.tendsto_atTop).comp hψ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ψ ∘ χ, hψ.comp hχ, ?_⟩
    filter_upwards [hψae, hχae, hG] with x h1 h2 h3
    exact (h1.comp hχ.tendsto_atTop).div h2 h3
  exact key ε hε

/-! ### The assembly -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The ratio `N^ς(ψ)/N^ς(1)` of (e.flow.gaps) at a test `q`. -/
def gapRatio (Z : Flow Ω) (b : ℝ) {c : ℝ} (q : FddTest b c) (ς : ℝ) (ω : Ω) : ℝ :=
  gapIntegral Z b ς q.t q.ψ ω / gapIntegral Z b ς q.t (fun _ => 1) ω

/-- **Existence of the polymer from an approximating sequence.** If the ratios `N^ς(ψ)/N^ς(1)`
converge in probability to `R_q` for every test `q`, and some random probability measures `Q_k`
are tight in law and have integrals converging in finite-dimensional law to `R`, then the flow
has a polymer. -/
theorem exists_isPolymerOf_of_approx (Z : Flow Ω) {b T : ℝ} (h : b ≤ T - b) (hbT : b < T - b)
    (R : FddTest b (T - b) → Ω → ℝ)
    (hR : ∀ q : FddTest b (T - b), TendstoInMeasure P (gapRatio Z b q) (𝓝[>] 0) (R q))
    {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] (Pk : ∀ k, Measure (Ωk k))
    [∀ k, IsProbabilityMeasure (Pk k)] (Q : ∀ k, Ωk k → ProbabilityMeasure (PathOn b (T - b)))
    (hT : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ProbabilityMeasure (PathOn b (T - b))), IsCompact K ∧
      ∀ k, Pk k {ω | Q k ω ∉ K} ≤ ε)
    (hF : ∀ (n : ℕ) (q : Fin n → FddTest b (T - b)),
      TendstoInDistribution (fun k ω (j : Fin n) => ∫ X, (q j).fn h X ∂(Q k ω : Measure _))
        atTop (fun ω j => R (q j) ω) Pk P) :
    ∃ Pol : Ω → ProbabilityMeasure (PathOn b (T - b)), IsPolymerOf P Z b T h Pol := by
  classical
  -- the monomials as tests
  choose M ψm hψm using fun l : List Gen => isGridFun_mono h l
  let qmono : List Gen → FddTest b (T - b) := fun l =>
    ⟨M l, gridTime b (T - b) (M l), gridTime_strictMono hbT _, gridTime_zero _ _ _,
      gridTime_last _ _ _, ψm l⟩
  have hqmono : ∀ l X, (qmono l).fn h X = mono h l X := fun l X => (hψm l X).symm
  -- measurable versions of the limits
  have hRae : ∀ q, AEMeasurable (R q) P := fun q =>
    (measurable_pi_apply 0).comp_aemeasurable (hF 1 fun _ => q).aemeasurable_limit
  have hRR' : ∀ q, R q =ᵐ[P] AEMeasurable.mk (R q) (hRae q) := fun q => (hRae q).ae_eq_mk
  let μ₀ : ProbabilityMeasure (PathOn b (T - b)) :=
    ⟨Measure.dirac (ContinuousMap.const _ 0), inferInstance⟩
  -- for every test `q₀`, a polymer with the right integrals at `q₀` and at the monomials
  have hpol : ∀ q₀ : FddTest b (T - b), ∃ Pol : Ω → ProbabilityMeasure (PathOn b (T - b)),
      Measurable Pol ∧ ∀ᵐ ω ∂P, (∫ X, q₀.fn h X ∂(Pol ω : Measure _)) = R q₀ ω ∧
        ∀ l, ∫ X, mono h l X ∂(Pol ω : Measure _) = R (qmono l) ω := by
    intro q₀
    let tq : Option (List Gen) → FddTest b (T - b) := fun i => i.elim q₀ qmono
    let gq : Option (List Gen) → PathOn b (T - b) →ᵇ ℝ := fun i => (tq i).fn h
    have hinj : Injective (integrals gq) := by
      intro μ ν hμν
      have := μ.2
      have := ν.2
      refine Subtype.ext (eq_of_forall_mono h hbT fun l => ?_)
      have hl := congrFun hμν (some l)
      simp only [integrals, gq, tq, Option.elim, hqmono] at hl
      exact hl
    have hV : Measurable fun ω (i : Option (List Gen)) => AEMeasurable.mk (R (tq i)) (hRae (tq i)) ω :=
      measurable_pi_iff.2 fun i => (hRae (tq i)).measurable_mk
    obtain ⟨Pol, hmeas, hae⟩ := exists_measurable_integrals_eq μ₀ gq hinj Q
      (fun ω i => AEMeasurable.mk (R (tq i)) (hRae (tq i)) ω) hV hT fun n i => by
        refine tendstoInDistribution_congr_limit (hF n fun j => tq (i j)) ?_
        filter_upwards [ae_all_iff.2 fun j => hRR' (tq (i j))] with ω hω
        funext j
        exact hω j
    refine ⟨Pol, hmeas, ?_⟩
    filter_upwards [hae, ae_all_iff.2 fun i => hRR' (tq i)] with ω h1 h2
    refine ⟨?_, fun l => ?_⟩
    · have h3 := congrFun h1 none
      simp only [integrals, gq, tq, Option.elim] at h3
      rw [h3]
      exact (h2 none).symm
    · have h3 := congrFun h1 (some l)
      simp only [integrals, gq, tq, Option.elim, hqmono] at h3
      rw [h3]
      exact (h2 (some l)).symm
  -- one polymer for all tests
  obtain ⟨Pol, hmeas, hae⟩ := hpol (qmono [])
  refine ⟨Pol, hmeas, fun m t hmono h0 hlast ψ => ?_⟩
  let q : FddTest b (T - b) := ⟨m, t, hmono, h0, hlast, ψ⟩
  obtain ⟨Polq, -, haeq⟩ := hpol q
  have hsame : ∀ᵐ ω ∂P, Pol ω = Polq ω := by
    filter_upwards [hae, haeq] with ω h1 h2
    have := (Pol ω).2
    have := (Polq ω).2
    exact Subtype.ext (eq_of_forall_mono h hbT fun l => (h1.2 l).trans (h2.2 l).symm)
  refine (hR q).congr_right ?_
  filter_upwards [hsame, haeq] with ω h1 h2
  rw [h1, ← h2.1]
  rfl

end KPZ.SHF.PolymerConstruct
