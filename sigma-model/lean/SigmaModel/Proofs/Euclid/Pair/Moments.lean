module

public import SigmaModel.Proofs.Euclid.Pair.Blocks
public import SigmaModel.Statements.Euclid.Gibbs
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Moments on the common stationary law
P2:L2570–2586. Moment estimates are transported by the exact marginals.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem jets_site_memLp (hn : EuclidNormalize.Stmt) {γ b : ℝ}
    {W : EuclidCoords ι d → ℝ} (hb : 0 < b) (hW : EuclidPotential W γ)
    {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ c, Bg.HasPolynomialJets (fun z => f z c)) (p : ℝ≥0) (x : ι) :
    MemLp (fun z => euclidSite (f z) x) (p : ℝ≥0∞) (euclidLaw b W) := by
  apply memLp_piLp_iff.mpr
  intro k
  exact (hn d γ b W hb hW).2.2.2 _ (hf (x,k)) p

omit [DecidableEq ι] in
theorem site_jets_measurable {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ c, Bg.HasPolynomialJets (fun z => f z c)) :
    Measurable f :=
  Measurable.of_eval fun c => (hf c).1.continuous.measurable

theorem hessianBlock_memLp (hn : EuclidNormalize.Stmt) {γ b : ℝ}
    {W : EuclidCoords ι d → ℝ} (hb : 0 < b) (hW : EuclidPotential W γ)
    (p : ℝ≥0) (x y : ι) :
    MemLp (fun z => euclidHessianBlock W z x y) (p : ℝ≥0∞) (euclidLaw b W) := by
  apply memLp_piLp_iff.mpr
  intro k
  exact (hn d γ b W hb hW).2.2.2 _
    (Bg.Homotopy.jets_coordDeriv (Bg.Homotopy.jets_coordDeriv hW.2.1 (x,k.1)) (y,k.2)) p

theorem hessianBlock_continuous {γ : ℝ} {W : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) (x y : ι) :
    Continuous (fun z => euclidHessianBlock W z x y) := by
  unfold euclidHessianBlock
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun k =>
    (Bg.Homotopy.jets_coordDeriv
      (Bg.Homotopy.jets_coordDeriv hW.2.1 (x,k.1)) (y,k.2)).1.continuous

variable {N : EuclidNoise ι d}

theorem flow_measurable {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
    (hX : X.IsSolution N W) :
    letI := N.space
    ∀ t, Measurable (fun p : N.Ω × EuclidCoords ι d => X p.1 p.2 t) := by
  let := N.space
  intro t
  exact hX.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- Joint time evaluation for the synchronous pair. -/
theorem pair_measurable {W V : EuclidCoords ι d → ℝ} {X Y : EuclidFlow N}
    (hX : X.IsSolution N W) (hY : Y.IsSolution N V) :
    letI := N.space
    Measurable (fun p : ((EuclidCoords ι d × EuclidCoords ι d) × N.Ω) × ℝ =>
      (X p.1.2 p.1.1.1 p.2, Y p.1.2 p.1.1.2 p.2)) := by
  let := N.space
  exact (hX.1.comp (measurable_fst.snd.prodMk
    (measurable_fst.fst.fst.prodMk measurable_snd))).prodMk
    (hY.1.comp (measurable_fst.snd.prodMk
      (measurable_fst.fst.snd.prodMk measurable_snd)))

/-- Pullback of an Lp norm along a measurable map with the specified image law. -/
theorem pullback_moment {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] {μ : Measure A} {ν : Measure B} {T : A → B}
    (hT : Measurable T) (hmap : μ.map T = ν) {f : B → E} {p : ℝ≥0}
    (hf : MemLp f (p : ℝ≥0∞) ν) :
    MemLp (fun a => f (T a)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun a => f (T a)) = euclidLp ν p f := by
  subst ν
  exact ⟨hf.comp_of_map hT.aemeasurable,
    congrArg ENNReal.toReal (eLpNorm_map_measure hf.aestronglyMeasurable hT.aemeasurable).symm⟩

end

end SigmaModel.EuclidPair
