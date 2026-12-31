module

public import SigmaModel.Defs.Lift.History
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import SigmaModel.Proofs.Tools.History.Forward

/-! The conditional means of L4878–L4892 and their moment bounds. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostLabelOne

/-- The conditional resampling mean is measurable, exterior dependent and contractive. -/
theorem exteriorAvg_bounds {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (D : Finset (Site R R)) (f : Config (Site R R) n → ℝ)
    (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p)
    (hLp : MemLp f (ENNReal.ofReal p) (torusLaw β R R n)) :
    Measurable (liftExteriorAvg β D f) ∧
    DependsOn (liftExteriorAvg β D f) ((D : Set (Site R R))ᶜ) ∧
    MemLp (liftExteriorAvg β D f) (ENNReal.ofReal p) (torusLaw β R R n) ∧
    lpNorm (liftExteriorAvg β D f) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      lpNorm f (ENNReal.ofReal p) (torusLaw β R R n) := by
  obtain ⟨κ, hκ, he⟩ := Bg.CondUpdateKernel.proof n R R hn β D
  let : IsMarkovKernel κ := hκ
  have hbind : (torusLaw β R R n).bind κ = torusLaw β R R n := by
    rw [show (⇑κ) = Bg.condUpdate β D from funext he]
    exact (Bg.TorusDisintegration.proof n hn β R R).2 D
  have heq (η : Config (Site R R) n) :
      liftExteriorAvg β D f η = ∫ q, f q ∂κ η := by
    rw [he, Bg.condUpdate, integral_map (continuous_glue D η).measurable.aemeasurable
      hf.aestronglyMeasurable]
    rfl
  have hLp' : MemLp f (ENNReal.ofReal p) ((torusLaw β R R n).bind κ) := by
    rwa [hbind]
  have hJ := Bg.LpTools.proof.2.2.2.2.1 _ _ ℝ (torusLaw β R R n) κ p f hp hLp'
  simp only [← heq, hbind] at hJ
  have hEq : liftExteriorAvg β D f = (fun η => ∫ q, f q ∂κ η) := funext heq
  refine ⟨?_, ?_, hJ.2⟩
  · rw [hEq]
    exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  · intro η η' hη
    unfold liftExteriorAvg
    have hext : Set.EqOn η η' (Bg.exteriorNeighbours D) := by
      intro x hx
      exact hη x hx.1
    rw [Bg.CondLawLocality.proof n R R β D η η' hext]
    congr 1
    funext q
    congr 1
    funext x
    by_cases hx : x ∈ D
    · simp [glue, hx]
    · simp [glue, hx, hη x hx]

/-- Exterior averages of a coefficient vanishing everywhere also vanish everywhere. -/
theorem exteriorAvg_zero {n R : ℕ} (β : ℝ) (D : Finset (Site R R)) :
    liftExteriorAvg β D (0 : Config (Site R R) n → ℝ) = 0 := by
  funext η
  simp [liftExteriorAvg]

/-- Forward averages of measurable history coefficients are measurable. -/
theorem measurable_liftHat {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (f : X.LocHistory J n → ℝ) (hf : Measurable f) :
    Measurable (X.liftHat g b f) := by
  obtain ⟨κ, hκ, he, _⟩ := Tools.liftFutureLaw_kernel (n := n) (J := J) X g b A hn β hr
  let F (z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val + 1)) n)) :=
    f (Fin.cases z.1 z.2)
  have hm : Measurable F := by
    apply hf.comp
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  let : IsMarkovKernel κ := hκ
  have hmeas := hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hEq : (fun q => ∫ V, F (q, V) ∂κ q) = X.liftHat g b f := by
    funext q
    rw [he]
    rfl
  rw [← hEq]
  exact hmeas.measurable

end SigmaModel.CostLabelOne
