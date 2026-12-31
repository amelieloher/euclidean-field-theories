module

public import YMFlow.M2.Proofs.BypartsP.PTil
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import YMFlow.Lib.Misc.Misc20

/-!
# BypartsP, helper: measurability of the averages

`V ↦ P̃_V` is a Markov kernel (CondLaw (a)), so `V ↦ ⟨g⟩(V)` is Borel for a Borel `g` (M1
`Kcompare.CMeas`, copied). The gradients `∂_{e'}f(A,B)` of a jointly Borel `f` which is differentiable
in `A` are jointly Borel (limits of difference quotients).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory ProbabilityTheory Metric YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The kernel `V ↦ P̃_V`. -/
def condKer (hA : CondLaw.PartA N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    Kernel (F.Coarse m) (F.Fine m × Ω (F.side (m + 1))) :=
  ⟨fun V => F.condLaw m hm1 V, Measure.measurable_of_measurable_coe _ fun S hS =>
    (hA F m hm1).2.2.1 S hS⟩

instance (hA : CondLaw.PartA N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    IsMarkovKernel (condKer hA F m hm1) :=
  ⟨fun V => ((hA F m hm1).2.1 V).1⟩

theorem measurable_integral_condLaw (hA : CondLaw.PartA N ε K) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → E) (hg : Measurable g) :
    Measurable fun V => ∫ q, g (q, V) ∂(F.condLaw m hm1 V) :=
  (StronglyMeasurable.integral_kernel_prod_left' (κ := condKer hA F m hm1)
    hg.stronglyMeasurable).measurable

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- **`V ↦ ⟨g⟩(V)` is Borel** for a Borel `g` (vector valued). -/
theorem measurable_avg (hA : CondLaw.PartA N ε K) (hL : LogRadius N c₁) (hχ : Continuous χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D)
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → Lie N)
    (hg : Measurable (fun p : Field (Torus (F.side m)) (Lie N) ×
      Field (Torus (F.side (m + 1))) (Lie N) => g p.1 p.2)) :
    Measurable (fun V => S.avg g V) := by
  let g' : (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) ×
      Field (Torus (F.side (m + 1))) (SU N) → Lie N := fun q =>
    S.chi q.1.1 q.2 • g (S.Afld q.1.1 q.2) (S.Bfld q.2)
  have hm : Measurable g' := by
    have h1 : Measurable (fun q : (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) ×
        Field (Torus (F.side (m + 1))) (SU N) => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    refine ((Lib.Misc.measurable_chi_joint hL hχ S).comp h1).smul ?_
    exact hg.comp (((Lib.Misc.measurable_Afld_joint hL S).comp h1).prodMk
      ((Lib.Misc.measurable_Bfld hL S).comp measurable_snd))
  exact measurable_integral_condLaw hA F m hm1 g' hm

end YMFlow.M2.Proofs.BypartsP
