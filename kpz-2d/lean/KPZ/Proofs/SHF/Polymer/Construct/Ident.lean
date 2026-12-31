module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# A random measure with prescribed integrals, from a tight sequence (construction of the polymer)

Source: `paper-shf/sections/07-polymer.tex:52-64` (Steps 3 and 4 of the proof of Theorem E(a):
tightness of the polymers on `𝒫(𝒞)` by Prokhorov's theorem, and the class `𝒜` that determines
the law), and ("`𝐏_T` is a.s. a function of the flow": the map
`ι : μ ↦ (∫ g dμ)_{g ∈ 𝒜₀}` is continuous and injective, and `𝐏 = ι⁻¹(…)`).

Let `E` be a metric space with its Borel σ-algebra, `g_i`, `i ∈ I` countable, bounded continuous
functions such that `ι(μ) = (∫ g_i dμ)_i` is injective on the probability measures. Let
`V : Ω → ℝ^I` be measurable, and let `Q_k` be random probability measures on `E` (on any
probability spaces) that are tight in law and such that `ι(Q_k)` converges to `V` in
finite-dimensional law. Then there is a measurable `Pol : Ω → 𝒫(E)` with `ι(Pol) = V` almost
surely (`exists_measurable_integrals_eq`).

Proof. For a compact `𝒦 ⊆ 𝒫(E)` with `P(Q_k ∉ 𝒦) ≤ ε` for all `k`, the set `A = ι(𝒦)` is
compact, so its projections to finitely many coordinates are closed, and the portmanteau theorem
gives `P(V ∉ A) ≤ ε`: `V ∈ A` as soon as all its finite projections lie in those of `A`
(compactness). So `V` lies almost surely in the union of the compact sets `ι(𝒦_m)`, on each of
which `ι` has a continuous inverse; a continuous map into `𝒫(E)` is measurable for the Giry
σ-algebra (`measurable_of_continuous`: the measures of closed sets are upper semicontinuous), and
the pieces are glued by `Measurable.find`. The paper's graph argument and Lusin–Souslin are not
needed: the inverse is continuous on each compact piece.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerConstruct

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A continuous map into the probability measures (weak topology) is measurable for the Giry
σ-algebra: the measure of a closed set is upper semicontinuous (portmanteau). -/
theorem measurable_of_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ProbabilityMeasure E} (hf : Continuous f) :
    Measurable f := by
  have hprob : ∀ x, IsProbabilityMeasure (f x).val := fun x => (f x).2
  refine Measurable.subtype_mk ?_
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed ?_
  intro F hF
  refine UpperSemicontinuous.measurable ?_
  rw [upperSemicontinuous_iff_limsup_le]
  intro x
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hf.tendsto x) hF

variable {I : Type*}

/-- The integrals `(∫ g_i dμ)_i` of a family of bounded continuous functions. -/
def integrals (g : I → E →ᵇ ℝ) (μ : ProbabilityMeasure E) : I → ℝ :=
  fun i => ∫ x, g i x ∂(μ : Measure E)

theorem continuous_integrals (g : I → E →ᵇ ℝ) : Continuous (integrals g) :=
  continuous_pi fun i => ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g i)

/-- A point lies in a compact set of `ℝ^I` if each of its finite projections lies in the
projection of the set. -/
theorem mem_of_forall_proj {A : Set (I → ℝ)} (hA : IsCompact A) {e : ℕ → I}
    (he : Surjective e) {v : I → ℝ} (hv : ∀ n : ℕ, ∃ a ∈ A, ∀ j : Fin n, a (e j) = v (e j)) :
    v ∈ A := by
  set t : ℕ → Set (I → ℝ) := fun n => A ∩ {a | ∀ j : Fin n, a (e j) = v (e j)} with ht_def
  have hsub : ∀ n, t (n + 1) ⊆ t n := by
    intro n a ha
    exact ⟨ha.1, fun j => ha.2 (Fin.castSucc j)⟩
  have hne : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨a, ha, hav⟩ := hv n
    exact ⟨a, ha, hav⟩
  have hcl : ∀ n, IsClosed (t n) := by
    intro n
    refine hA.isClosed.inter ?_
    have : {a : I → ℝ | ∀ j : Fin n, a (e j) = v (e j)} = ⋂ j : Fin n, {a | a (e j) = v (e j)} := by
      ext a
      simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_eq (continuous_apply _) continuous_const
  have h0 : IsCompact (t 0) := hA.of_isClosed_subset (hcl 0) inter_subset_left
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hsub hne
    h0 hcl
  rw [mem_iInter] at ha
  have hav : a = v := by
    funext i
    obtain ⟨n, rfl⟩ := he i
    exact (ha (n + 1)).2 ⟨n, Nat.lt_succ_self n⟩
  exact hav ▸ (ha 0).1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)]

/-- The limit `V` of `ι(Q_k)` in finite-dimensional law lies in `ι(𝒦)` with probability at least
`1 - ε` when every `Q_k` lies in the compact set `𝒦` with probability at least `1 - ε`. -/
theorem measure_notMem_image_le [Nonempty I] [Countable I] (g : I → E →ᵇ ℝ)
    (Q : ∀ k, Ωk k → ProbabilityMeasure E) (V : Ω → I → ℝ)
    (hF : ∀ (n : ℕ) (i : Fin n → I),
      TendstoInDistribution (fun k ω (j : Fin n) => integrals g (Q k ω) (i j)) atTop
        (fun ω j => V ω (i j)) Pk P)
    {K : Set (ProbabilityMeasure E)} (hK : IsCompact K) {ε : ℝ≥0∞}
    (hKε : ∀ k, Pk k {ω | Q k ω ∉ K} ≤ ε) :
    P {ω | V ω ∉ integrals g '' K} ≤ ε := by
  obtain ⟨e, he⟩ := exists_surjective_nat I
  set A := integrals g '' K with hA_def
  have hAc : IsCompact A := hK.image (continuous_integrals g)
  -- the projections to the first `n` coordinates
  set π : ∀ n : ℕ, (I → ℝ) → (Fin n → ℝ) := fun n v j => v (e j) with hπ
  have hπc : ∀ n, Continuous (π n) := fun n => continuous_pi fun j => continuous_apply _
  set B : ∀ n : ℕ, Set (Fin n → ℝ) := fun n => π n '' A with hB
  have hBc : ∀ n, IsClosed (B n) := fun n => (hAc.image (hπc n)).isClosed
  set S : ℕ → Set Ω := fun n => {ω | π n (V ω) ∉ B n} with hS
  -- `V ∉ A` implies that some finite projection is not in the projection of `A`
  have hsub : {ω | V ω ∉ A} ⊆ ⋃ n, S n := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, not_exists, hS, mem_ofPred_eq, not_not] at hcon
    refine hω (mem_of_forall_proj hAc he fun n => ?_)
    obtain ⟨a, ha, hav⟩ := hcon n
    exact ⟨a, ha, fun j => congrFun hav j⟩
  have hmono : Monotone S := by
    intro n n' hnn' ω hω hω'
    apply hω
    obtain ⟨a, ha, hav⟩ := hω'
    refine ⟨a, ha, funext fun j => ?_⟩
    exact congrFun hav ⟨j, lt_of_lt_of_le j.2 hnn'⟩
  -- each `S n` has probability at most `ε`, by the portmanteau theorem for open sets
  have hSn : ∀ n, P (S n) ≤ ε := by
    intro n
    have hT := hF n (fun j => e j)
    have hopen : IsOpen (B n)ᶜ := (hBc n).isOpen_compl
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT.tendsto hopen
    simp only [ProbabilityMeasure.coe_mk] at hlim
    rw [Measure.map_apply_of_aemeasurable hT.aemeasurable_limit hopen.measurableSet] at hlim
    refine le_trans hlim (liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable k) hopen.measurableSet]
    refine le_trans (measure_mono fun ω hω => ?_) (hKε k)
    intro hQ
    exact hω ⟨integrals g (Q k ω), ⟨Q k ω, hQ, rfl⟩, rfl⟩
  calc P {ω | V ω ∉ A} ≤ P (⋃ n, S n) := measure_mono hsub
    _ = ⨆ n, P (S n) := hmono.measure_iUnion
    _ ≤ ε := iSup_le hSn

/-- **A random probability measure with prescribed integrals.** If `ι = integrals g` is injective,
`Q_k` is tight in law and `ι(Q_k) → V` in finite-dimensional law, then `V = ι(Pol)` almost
surely for a measurable random probability measure `Pol`. -/
theorem exists_measurable_integrals_eq [Nonempty I] [Countable I] (μ₀ : ProbabilityMeasure E)
    (g : I → E →ᵇ ℝ) (hinj : Injective (integrals g))
    (Q : ∀ k, Ωk k → ProbabilityMeasure E) (V : Ω → I → ℝ) (hV : Measurable V)
    (hT : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ProbabilityMeasure E), IsCompact K ∧
      ∀ k, Pk k {ω | Q k ω ∉ K} ≤ ε)
    (hF : ∀ (n : ℕ) (i : Fin n → I),
      TendstoInDistribution (fun k ω (j : Fin n) => integrals g (Q k ω) (i j)) atTop
        (fun ω j => V ω (i j)) Pk P) :
    ∃ Pol : Ω → ProbabilityMeasure E, Measurable Pol ∧ ∀ᵐ ω ∂P, integrals g (Pol ω) = V ω := by
  classical
  choose K hK hKε using fun m : ℕ => hT ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ (by simp)
  -- `V` lies almost surely in the union of the compact sets `ι(K m)`
  have hnull : P {ω | ∀ m, V ω ∉ integrals g '' K m} = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' ((ENNReal.tendsto_inv_nat_nhds_zero).comp
      (tendsto_add_atTop_nat 1)) fun m => ?_)
    exact le_trans (measure_mono fun ω hω => hω m)
      (measure_notMem_image_le g Q V hF (hK m) (hKε m))
  -- the continuous inverse of `ι` on `ι(K m)`
  set κ : ∀ m, K m → I → ℝ := fun m μ => integrals g μ with hκ
  have hcomp : ∀ m, CompactSpace (K m) := fun m => isCompact_iff_compactSpace.mp (hK m)
  have hemb : ∀ m, Topology.IsEmbedding (κ m) := fun m =>
    ((continuous_integrals g).comp continuous_subtype_val).isClosedEmbedding
      (hinj.comp Subtype.val_injective) |>.isEmbedding
  set inv : ∀ m, range (κ m) → ProbabilityMeasure E :=
    fun m v => ((hemb m).toHomeomorph.symm v : ProbabilityMeasure E) with hinv
  have hinv_cont : ∀ m, Continuous (inv m) := fun m =>
    continuous_subtype_val.comp (hemb m).toHomeomorph.symm.continuous
  have hinv_spec : ∀ m (v : range (κ m)), integrals g (inv m v) = v := by
    intro m v
    have h1 : (((hemb m).toHomeomorph ((hemb m).toHomeomorph.symm v)) : I → ℝ) = v := by
      rw [Homeomorph.apply_symm_apply]
    rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at h1
    exact h1
  have hrange_meas : ∀ m, MeasurableSet {ω | V ω ∈ range (κ m)} := by
    intro m
    have : IsClosed (range (κ m)) := by
      rw [← image_univ]
      exact (isCompact_univ.image (by fun_prop)).isClosed
    exact hV this.measurableSet
  -- the pieces
  set f : ℕ → Ω → ProbabilityMeasure E := fun m ω =>
    if hω : V ω ∈ range (κ m) then inv m ⟨V ω, hω⟩ else μ₀ with hf
  have hf_meas : ∀ m, Measurable (f m) := by
    intro m
    have h := Measurable.dite (s := {ω | V ω ∈ range (κ m)})
      (f := fun x => inv m ⟨V x.1, x.2⟩) (g := fun _ => μ₀)
      ((measurable_of_continuous (hinv_cont m)).comp
        ((hV.comp measurable_subtype_coe).subtype_mk)) measurable_const (hrange_meas m)
    exact h
  set p : ℕ → Ω → Prop := fun m ω => V ω ∈ range (κ m) ∨ ∀ m', V ω ∉ range (κ m') with hp
  have hp_meas : ∀ m, MeasurableSet {ω | p m ω} := by
    intro m
    have h2 : MeasurableSet {ω | ∀ m', V ω ∉ range (κ m')} := by
      have : {ω | ∀ m', V ω ∉ range (κ m')} = ⋂ m', {ω | V ω ∈ range (κ m')}ᶜ := by
        ext ω
        simp
      rw [this]
      exact MeasurableSet.iInter fun m' => (hrange_meas m').compl
    exact (hrange_meas m).union h2
  have hp_ex : ∀ ω, ∃ m, p m ω := by
    intro ω
    by_cases h : ∃ m, V ω ∈ range (κ m)
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, Or.inl hm⟩
    · push Not at h
      exact ⟨0, Or.inr h⟩
  refine ⟨fun ω => f (Nat.find (hp_ex ω)) ω, Measurable.find hf_meas hp_meas hp_ex, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∃ m, V ω ∈ integrals g '' K m := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [hae] with ω hω
  have hrange : ∀ m, range (κ m) = integrals g '' K m := fun m => by
    rw [image_eq_range]
  have hspec := Nat.find_spec (hp_ex ω)
  have hmem : V ω ∈ range (κ (Nat.find (hp_ex ω))) := by
    rcases hspec with h | h
    · exact h
    · obtain ⟨m, hm⟩ := hω
      exact absurd (hrange m ▸ hm) (h m)
  simp only [hf, hmem, dite_true]
  exact hinv_spec _ _

end KPZ.SHF.PolymerConstruct
