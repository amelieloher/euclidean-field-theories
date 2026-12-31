module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.S7b.Ord5.Parameter
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Interpolation
import Phi44.Proofs.Foundations.Fnd.Cumul.Map
import Mathlib.Tactic.Ring

/-!
# Affine parameter path with a variable number of observations

The parameter derivative of paper lines 1421–1425 and 1453
adds one factor to a cumulant.
-/

open Filter MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N k : ℕ} [NeZero b] [NeZero N]
private theorem cumulantReindex {Ω I J : Type} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) (F : I → Ω → ℝ) (e : J ≃ I) :
    jointCumulant μ (F ∘ e) = jointCumulant μ F := by
  have he : (univ : Finset J).map e.toEmbedding = univ := by
    ext x
    exact iff_of_true (mem_map.mpr ⟨e.symm x, mem_univ _, e.apply_symm_apply x⟩) (mem_univ _)
  let M (B : Finset I) := ∫ x, ∏ j ∈ B, F j x ∂μ
  calc
    _ = ∑ P : Finpartition (univ : Finset J), (-1 : ℝ) ^ (#P.parts - 1) *
        (#P.parts - 1).factorial * ∏ B ∈ P.parts, M (B.map e.toEmbedding) := by
      simp only [jointCumulant, M, prod_map, Equiv.toEmbedding_apply, Function.comp_apply]
    _ = _ := by
      rw [← partitionSum_map e.toEmbedding M, he]
      rfl

/-- Prepending a scalar factor commutes with appending the observations,
up to the order-preserving reindexing of the finite tuple. -/
public theorem cumulantAppendCons {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {l k : ℕ} (a : Ω → ℝ) (F : Fin l → Ω → ℝ) (obs : Fin k → Ω → ℝ) :
    jointCumulant μ (Fin.append (Fin.cons a F) obs) =
      jointCumulant μ (Fin.cons a (Fin.append F obs)) := by
  rw [Fin.append_cons]
  exact cumulantReindex μ _ (finCongr (Nat.add_right_comm l 1 k))

/-- The parameter derivative for any affine path of fine energies. -/
public theorem conditionalParameter (hparam : JointCumulant.DerivParameter.Stmt)
    {V : ℝ → TorusField (b * N) → ℝ} {G : TorusField (b * N) → ℝ}
    (hV : ∀ t, V t = fun x => V 0 x + t * G x)
    (hV₀ : ContDiff ℝ ∞ (V 0)) (hG : HasBoundedHigherDerivs G) {c t : ℝ} (hc : 0 < c)
    (z' : TorusField N) (ys : Fin k → TorusSite N) (hk : 1 ≤ k)
    (hco : HessianGE c (conditionalPotential b (V t) z'))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i)) :
    HasDerivAt (fun s => observedCumulant (V s) z' ys F)
      (-observedCumulant (V t) z' ys (Fin.cons G F)) t := by
  let Ω := fun (i : Fin k) z => (blockAvg b N *ᵥ z) (ys i)
  have he (s : ℝ) : conditionalPotential b (V s) z' =
      fun x => conditionalPotential b (V 0) z' x + s * G x := by
    funext x
    rw [hV s]
    simp only [conditionalPotential]
    ring
  have H := ordFive_cumulant_parameter hparam (ordFive_potential_hessian hV₀ z').1
    hG (ordFive_hasExpGrowth hG) hc (he t ▸ hco) (by omega : 1 ≤ l + k)
    (Fin.append F Ω) (Fin.addCases
      (motive := fun i => HasExpGrowth (Fin.append F Ω i))
      (fun i => (Fin.append_left F Ω i).symm ▸ hF i)
      (fun i => (Fin.append_right F Ω i).symm ▸ ordFive_observation_growth (b := b) (ys i)))
  simp_rw [← he] at H
  simpa only [observedCumulant, cumulantAppendCons, conditionalLaw, Ω] using H

/-- Uniform control of the inserted factor controls the change of a
conditional cumulant between the endpoints of the affine path. -/
public theorem conditionalChange (hparam : JointCumulant.DerivParameter.Stmt)
    {V : ℝ → TorusField (b * N) → ℝ} {G : TorusField (b * N) → ℝ}
    (hV : ∀ t, V t = fun x => V 0 x + t * G x)
    (hV₀ : ContDiff ℝ ∞ (V 0)) (hG : HasBoundedHigherDerivs G) {c : ℝ} (hc : 0 < c)
    (z' : TorusField N) (ys : Fin k → TorusSite N) (hk : 1 ≤ k)
    (hco : ∀ t ∈ Set.Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (V t) z'))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    {C : ℝ} (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |observedCumulant (V t) z' ys (Fin.cons G F)| ≤ C) :
    |observedCumulant (V 1) z' ys F - observedCumulant (V 0) z' ys F| ≤ C := by
  let f (t : ℝ) := observedCumulant (V t) z' ys F
  let g (t : ℝ) := -observedCumulant (V t) z' ys (Fin.cons G F)
  change |f 1 - f 0| ≤ C
  refine ordFive_interpolation (f := f) (g := g) ?_ ?_
  · intro t ht
    exact conditionalParameter hparam hV hV₀ hG hc z' ys hk (hco t ht) F hF
  · intro t ht
    exact (abs_neg _).trans_le (hbound t ht)

end Phi44.Proofs.Ord24
