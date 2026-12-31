module

public import SigmaModel.Statements.Gap.Split
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Kernels
import SigmaModel.Proofs.Compact.Laws.HistoryNormalisation
import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# The reverse kernels of the chain, P2:L1864–1890, L3492–3496
`GapChainReverse.Stmt` from the normalization of the histories and the conditional law of an
observation. On the enlarged chart the kernels are the literal formulas; off it they are a
fixed point mass.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

namespace GapChainReverse

/-- A family of probability measures which is measurable on a measurable set extends to a
Markov kernel. -/
theorem exists_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty β]
    {D : Set α} (hD : MeasurableSet D) (F : α → Measure β)
    (hF : ∀ A : Set β, MeasurableSet A → Measurable (fun a : D => F a A))
    (hP : ∀ a ∈ D, IsProbabilityMeasure (F a)) :
    ∃ K : Kernel α β, IsMarkovKernel K ∧ ∀ a ∈ D, K a = F a := by
  classical
  let y₀ : β := Classical.arbitrary β
  let G : α → Measure β := fun a => if a ∈ D then F a else Measure.dirac y₀
  have hG₁ : ∀ a ∈ D, G a = F a := fun a ha => by simp [G, ha]
  have hG₂ : ∀ a ∉ D, G a = Measure.dirac y₀ := fun a ha => by simp [G, ha]
  have hG : Measurable G := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
    · convert hF A hA using 1
      funext a
      exact congrArg (fun μ : Measure β => μ A) (hG₁ a a.2)
    · convert (measurable_const : Measurable fun _ : (Dᶜ : Set α) => Measure.dirac y₀ A)
        using 1
      funext a
      exact congrArg (fun μ : Measure β => μ A) (hG₂ a a.2)
  refine ⟨⟨G, hG⟩, ⟨fun a => ?_⟩, fun a ha => hG₁ a ha⟩
  change IsProbabilityMeasure (G a)
  by_cases ha : a ∈ D
  · rw [hG₁ a ha]
    exact hP a ha
  · rw [hG₂ a ha]
    infer_instance

theorem config_nonempty (X : Type*) {n : ℕ} (hn : 3 ≤ n) : Nonempty (Config X n) := by
  have : Nonempty (Sph n) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  infer_instance

/-- The reverse law of the histories is a probability on the chart and measurable there. -/
theorem reverse_facts (norm : HistoryNormalisation.Stmt) {n R : ℕ} [NeZero R]
    {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
    [LinearOrder J] (hn : 3 ≤ n) (hR : 3 ≤ R) (d : StepData X Y (Site R R) J n)
    {C c₀ cPath : ℝ} {P : ℕ} (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P) :
    (∀ r ∈ d.chart, IsProbabilityMeasure ((d.weights ∅).reverse r)) ∧
    ∀ A : Set (Config X n), MeasurableSet A →
      Measurable (fun r : d.chart => (d.weights ∅).reverse r A) := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := norm n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
    hd.positive.2.2.2 R hR X Y J d hd hsm ∅ MeasurableSet.empty
  obtain ⟨g1, -, g3, -⟩ := CompactHistoryNormalisation.proof (d.weights ∅) d.chart h1
    hd.domains.1.measurableSet h3 h4 h5 (fun r hr => ⟨(h6 r hr).1, (h6 r hr).2.1⟩)
  exact ⟨fun r hr => (g1 r hr).2.1, g3⟩

theorem measurable_spinState {R n : ℕ} [NeZero R] :
    Measurable (spinState (R := R) (n := n)) :=
  measurable_id.prodMk measurable_const

/-- The endpoint kernels: at the first and at the last stage there is no observation. -/
theorem exists_endpoint (norm : HistoryNormalisation.Stmt) {n R : ℕ} [NeZero R]
    {J : Type} [Fintype J] [LinearOrder J] (hn : 3 ≤ n) (hR : 3 ≤ R)
    (d : StepData (Site R R) Empty (Site R R) J n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P) (τ : ℝ)
    (hc : ∀ q ∈ chart τ, spinState q ∈ d.chart) :
    ∃ K : Kernel (Config (Site R R) n) (Config (Site R R) n), IsMarkovKernel K ∧
      ∀ q ∈ chart τ, K q = (d.weights ∅).reverse (spinState q) := by
  have := config_nonempty (Site R R) hn
  obtain ⟨h1, h2⟩ := reverse_facts norm hn hR d hd hsm
  refine exists_kernel (CompactLaws.isOpen_chart τ).measurableSet
    (fun q => (d.weights ∅).reverse (spinState q)) (fun A hA => ?_) (fun q hq => h1 _ (hc q hq))
  have hm : Measurable (fun q : (chart τ : Set (Config (Site R R) n)) =>
      (⟨spinState q, hc q q.2⟩ : d.chart)) :=
    (measurable_spinState.comp measurable_subtype_coe).subtype_mk
  exact (h2 A hA).comp hm

/-- The centres are smooth as one map on the enlarged chart. -/
theorem centres_smooth {n : ℕ} {g : Grid} {τ : ℝ} (hτ : 0 < τ) {j : ℕ}
    {S : Config g.Y n → Config g.X n} (h : g.LocalCentres τ j S) :
    ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb n)))
      (ambientChart (chart τ)) := by
  have hsub : (ambientChart (chart τ) : Set (g.Y → Amb n)) ⊆ ambientChart (chart (4 * τ)) := by
    rintro v ⟨hv, hq⟩
    exact ⟨hv, fun e => (hq e).trans (by linarith)⟩
  rw [contDiffOn_pi]
  intro x
  refine ((h.2.2 x).mono hsub).congr fun v hv => ?_
  have hv' : ∀ x, v x ≠ 0 := hv.choose
  simp [normalizedExtension, hv']

/-- The kernel of an observation from the conditional law of the fine field and the
histories. -/
theorem exists_step (norm : HistoryNormalisation.Stmt) (obs : HistoryObservationKernel.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ) {t : Tests} {g : Grid} (hg : g.Legal)
    [LinearOrder g.TestLabel] (d : StepData g.X g.Y g.Y g.TestLabel n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (hf : CutoffGuards (R := g.fine) (n := n) t) (hc : CutoffGuards (R := g.coarse) (n := n) t)
    {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {θ : ℝ} {a : Allocation g}
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 2) (hs : ObservationStep g d φ t U S θ a) {j : ℕ}
    (hS : g.LocalCentres t.τ j S) :
    ∃ K : Kernel (Config g.Y n) (Config g.X n), IsMarkovKernel K ∧
      ∀ V ∈ chart t.τ, K V = (g.reverseJoint φ t d.b U S (d.weights ∅) V).map
        (fun z => (Collection.undo z.2 z.1).1) := by
  have := config_nonempty g.X hn
  have hτ : 0 < t.τ := hc.1.2.2.2.2.1
  obtain ⟨-, -, h3, -, h5, -⟩ := obs n hn φ hφ t C P c₀ cPath hd.positive.1 hd.positive.2.2.1
    hd.positive.2.2.2 g hg hf hc d hd hsm U S θ a hθ hθ' hs (centres_smooth hτ hS)
  obtain ⟨-, -, -, hu, -, -⟩ := norm n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
    hd.positive.2.2.2 g.coarse hg.1 g.X g.Y g.TestLabel d hd hsm ∅ MeasurableSet.empty
  have hu' : Measurable (fun z : State g.X g.Y n × d.Collection =>
      (Collection.undo z.2 z.1).1) := hu
  refine exists_kernel (CompactLaws.isOpen_chart t.τ).measurableSet _ (fun A hA => ?_)
    (fun V hV => ?_)
  · have h := h5 _ (hu' hA)
    convert h using 1
    funext V
    exact Measure.map_apply hu' hA
  · have := (h3 V hV).2.2.1
    exact (Measure.isProbabilityMeasure_map_iff hu'.aemeasurable).mpr this

/-- P2:L1864–1890, L3492–3496. The threshold for `H` is trivial. -/
theorem proof_of (norm : HistoryNormalisation.Stmt) (obs : HistoryObservationKernel.Stmt) :
    GapChainReverse.Stmt := by
  intro n L r hr
  refine ⟨1, le_rfl, ?_⟩
  intro H _ β R hs D hD
  obtain ⟨hn, -, -, hφ, -⟩ := hr
  obtain ⟨hh, -, ho, -, hg, -⟩ := hD
  obtain ⟨he, h0, h1, h2⟩ := hh false
  have hside := hs.2.2.2.2.2.2.2.2.1 false
  let s := r.schedule H β R
  have hinit : ∃ K : Kernel (Config (s.LevelSite false 0) s.n) (Config (s.LevelSite false 0) s.n),
      IsMarkovKernel K ∧
      (letI : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
       letI := (D.initial false).order
       letI := s.levelNeZero hs false 0
       ∀ q ∈ chart r.t.τ, K q = ((D.initial false).data.weights ∅).reverse (spinState q)) := by
    let : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
    let := (D.initial false).order
    refine exists_endpoint norm (n := s.n) (R := s.sideAt false 0) hn (hside 0 (Nat.zero_le _))
      (D.initial false).data h0.1 h0.2.1 r.t.τ fun q _ => ?_
    rw [h0.2.2.1.2.2.1]
    exact Set.mem_univ _
  have hterm : ∃ K : Kernel (Config (s.LevelSite false (Fin.last s.J)) s.n)
      (Config (s.LevelSite false (Fin.last s.J)) s.n), IsMarkovKernel K ∧
      (letI := s.levelNeZero hs false (Fin.last s.J)
       letI := (D.terminal false).order
       ∀ q ∈ chart r.t.τ, K q = ((D.terminal false).data.weights ∅).reverse (spinState q)) := by
    let := s.levelNeZero hs false (Fin.last s.J)
    let := (D.terminal false).order
    refine exists_endpoint norm (n := s.n) (R := s.sideAt false (Fin.last s.J)) hn
      (hside _ le_rfl) (D.terminal false).data h2.1 h2.2.1 r.t.τ fun q hq => ?_
    rw [h2.2.2.1.2.2.1]
    exact hq
  have hstep : ∀ i : Fin s.J, ∃ K : Kernel (Config (s.grid hs false i).Y s.n)
      (Config (s.grid hs false i).X s.n), IsMarkovKernel K ∧
      ∀ V ∈ chart r.t.τ, K V = reverseLaw D r.φ r.t i V := by
    intro i
    let := (D.steps false i).order
    obtain ⟨p1, p2, p3, -, p5, p6⟩ := h1 i
    obtain ⟨hleg, -, -, -, -, -, -, -, ⟨Sstar, hc⟩, -⟩ := ho false i
    have hθ := he.1.2.2.2 i.val i.isLt
    obtain ⟨K, hK, hK'⟩ := exists_step norm obs (n := s.n) hn hφ hleg (D.steps false i).data
      p1 p2 (hg false i.castSucc).1 (hg false i.succ).1 hθ.1 hθ.2 p3 hc.2.1
    refine ⟨K, hK, fun V hV => ?_⟩
    rw [hK' V hV, p5]
    rfl
  choose Ks hKs hKs' using hstep
  obtain ⟨K₀, hK₀, hK₀'⟩ := hinit
  obtain ⟨K₁, hK₁, hK₁'⟩ := hterm
  exact ⟨⟨K₀, Ks, K₁⟩, hK₀, hKs, hK₁, hK₁', hK₀', hKs'⟩

end GapChainReverse

end SigmaModel
