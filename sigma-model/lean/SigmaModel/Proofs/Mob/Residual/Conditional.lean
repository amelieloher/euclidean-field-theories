module

public import SigmaModel.Statements.Mob.Residual
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Conditional expectation bounds for the exterior error in L5368–L5372. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.MobResidualProof

open Bg FormCalc

/-- Conditional averaging of a nonnegative measurable test preserves its moment bound
and depends only on the exterior. -/
theorem conditional_average {R n : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site R R)) {p D : ℝ} (hp : 1 ≤ p) (hD : 0 ≤ D)
    (f : Config (Site R R) n → ℝ) (hf : Measurable f) (hf₀ : ∀ q, 0 ≤ f q)
    (hLp : eLpNorm f (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal D) :
    let E := fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η
    Measurable E ∧
      (∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → E η = E η') ∧
      eLpNorm E (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal D ∧
      (∀ η, 0 ≤ E η) ∧
      ∀ᵐ η ∂torusLaw β R R n, Integrable (fun q => f (glue Q q η)) (condLaw β Q η) := by
  intro E
  let μ := torusLaw β R R n
  have hμ := TorusDisintegration.proof n hn β R R
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨κ, hκ, hk⟩ := CondUpdateKernel.proof n R R hn β Q
  have hbind : μ.bind κ = μ := by
    change μ.bind (fun η => κ η) = μ
    simp only [hk]
    exact hμ.2 Q
  have hmem : MemLp f (ENNReal.ofReal p) (μ.bind κ) := by
    rw [hbind]
    exact memLp_iff.mpr (hLp.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hi, hm, hb⟩ := LpTools.proof.2.2.2.2.1 _ _ ℝ μ κ p f hp hmem
  have he (η : Config (Site R R) n) : (∫ q, f q ∂κ η) = E η := by
    rw [hk, condUpdate]
    exact integral_map (continuous_glue Q η).measurable.aemeasurable hf.aestronglyMeasurable
  simp_rw [he] at hm hb
  rw [hbind] at hb
  refine ⟨?_, ?_, ?_, fun η => integral_nonneg (fun q => hf₀ _), ?_⟩
  · simpa only [he] using (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  · intro η η' hη
    have hg (q : Config Q n) : glue Q q η = glue Q q η' := by
      funext x
      by_cases hx : x ∈ Q
      · rw [glue_of_mem q η hx, glue_of_mem q η' hx]
      · rw [glue_of_notMem q η hx, glue_of_notMem q η' hx]
        exact hη hx
    have hc : condLaw β Q η = condLaw β Q η' := by
      simp only [condLaw, hg]
    simp only [E, hc, hg]
  · rw [← ofReal_lpNorm hm]
    exact ENNReal.ofReal_le_ofReal (hb.trans (ENNReal.toReal_le_of_le_ofReal hD hLp))
  · filter_upwards [hi] with η hfiber
    have hI := hfiber.integrable (by simpa using hp : 1 ≤ ENNReal.ofReal p)
    rw [hk, condUpdate] at hI
    exact (integrable_map_measure hI.aestronglyMeasurable
      (continuous_glue Q η).measurable.aemeasurable).mp hI

/-- The mean direction, with the zero convention, is measurable. -/
theorem measurable_meanDir {ι : Type*} {n : ℕ} (S : Finset ι) :
    Measurable (fun q : Config ι n => meanDir q S) := by
  have h : Measurable fun q : Config ι n => ∑ x ∈ S, (q x : Amb n) :=
    Finset.measurable_sum _ (fun x _ => measurable_subtype_coe.comp (measurable_pi_apply x))
  exact h.norm.inv.smul h

private theorem continuous_frame' {ι : Type} {n : ℕ} (b : ι × Fin n) :
    Continuous fun q : Config ι n => frame q b := by
  classical
  have hx : Continuous fun q : Config ι n => (q b.1 : Amb n) :=
    continuous_subtype_val.comp (continuous_apply b.1)
  have ht : Continuous fun q : Config ι n => tang (q b.1 : Amb n) (basisVec b.2) :=
    continuous_const.sub ((hx.inner (𝕜 := ℝ) continuous_const).smul hx)
  apply continuous_pi
  intro x
  by_cases h : x = b.1
  · subst x
    simpa [frame, ambFrame, ambient] using ht
  · have hz : (fun q : Config ι n => frame q b x) = 0 := by
      funext q
      unfold frame ambFrame Pi.single Function.update
      split_ifs
      rfl
    rw [hz]
    exact continuous_const

/-- A smooth direction has a continuous Gram matrix on spin configurations. -/
theorem continuous_mobGram {ι : Type} [Fintype ι] {n : ℕ}
    (t : ℝ) (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) :
    Continuous (mobGram t y) := by
  have ha : Continuous (ambient : Config ι n → ι → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hdy : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ y) := hy.fderiv_right (by simp)
  have hd : Continuous fun q : Config ι n => fderiv ℝ y (ambient q) :=
    hdy.continuous.comp ha
  have hJ : Continuous (mobJacobian y) := by
    apply continuous_matrix
    intro i b
    exact (PiLp.continuous_apply 2 _ i).comp (hd.clm_apply (continuous_frame' b))
  have hI : Continuous (mobDirectionAdjoint t y) := by
    unfold mobDirectionAdjoint
    exact (continuous_const (y := Real.sqrt (t * Fintype.card ι))).smul hJ.matrix_transpose
  exact hI.matrix_transpose.matrix_mul hI

/-- Readout of cell spins is continuous. -/
theorem continuous_cellSpins {R n s : ℕ} (a : Site R R) :
    Continuous (mobCellSpins (n := n) (s := s) a) :=
  continuous_pi fun x => continuous_apply (mobSite a x)

/-- The two full-law error observables are measurable. -/
theorem measurable_errors {R n s : ℕ} (a : Site R R) (t : ℝ)
    (y : (MobOffset s → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) :
    Measurable (fun η => y (ambient (mobCellSpins a η)) - mobRightDir a s η) ∧
      Measurable (fun η => mobGram t y (mobCellSpins a η) -
        mobProjection (mobRightDir a s η)) := by
  have hr : Measurable (mobRightDir (n := n) a s) := measurable_meanDir _
  have hcell := continuous_cellSpins (n := n) (s := s) a
  have ha : Continuous (ambient : Config (MobOffset s) n → MobOffset s → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  refine ⟨(hy.continuous.comp (ha.comp hcell)).measurable.sub hr, ?_⟩
  have hP : Continuous (mobProjection (n := n)) :=
    continuous_const.sub ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).matrix_vecMulVec
      (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)))
  exact ((continuous_mobGram t y hy).comp hcell).measurable.sub (hP.measurable.comp hr)

end SigmaModel.MobResidualProof
