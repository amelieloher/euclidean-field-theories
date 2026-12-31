module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.FiniteSet.Criterion
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S5.Limits.Rows

/-!
# The isolated spin

Paper `paper/phi44eps.tex`, line 1115. Let `v` be the variance of an isolated spin, that is, of the free law in `Λ = {0}`. For `λ > 0` integration by parts gives `v (A(0) + λ) ≤ 1`. The row sums of `A` vanish,
so `ρ_{{0}}(1) = v A(0)`, and Lemma 5.7(i) gives `χ(λ) ≤ 1/λ`.

* `twoPoint_isolated`: `v` is the second moment of one spin with the weight `e^{-gs⁴/4 + as²/2}`, `a = -(A(0) + λ)`;
* `susceptibility_le_inv`: `χ(λ) ≤ 1/λ` for `λ > 0` and `g < ∞`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Threshold

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The parameter `b` is read only for `g = ∞`. -/
theorem ferroLaw_congr_param {X : Type*} [Fintype X] (hg : g ≠ ⊤) (b b' : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ferroLaw g b J h = ferroLaw g b' J h := by
  have hs : singleSpin g b = singleSpin g b' := by simp only [singleSpin, hg, ite_false]
  simp only [ferroLaw, ferroPartition, ferroMeasure, hs]

theorem cutInteraction_top_zero (ε lam : ℝ) : cutInteraction ε lam ⊤ 0 = -(kineticKernel ε 0 + lam) := by
  simp [cutInteraction, interactionKernel, cutKernelTop]

private theorem isFerromagnetic_unit (a : ℝ) : IsFerromagnetic (fun _ _ => a : Matrix Unit Unit ℝ) :=
  ⟨Matrix.IsSymm.ext fun _ _ => rfl, fun x y h => absurd (Subsingleton.elim x y) h⟩

/-- The variance of the isolated spin at the origin is the second moment of one spin. -/
theorem twoPoint_isolated (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) :
    twoPoint (cutBoxLaw ε g lam ⊤ {0}) 0 = ∫ φ : Unit → ℝ, φ () ^ 2 ∂ferroLaw g (-lam) (fun _ _ => cutInteraction ε lam ⊤ 0) 0 := by
  have hJ := isFerromagnetic_kernelMatrix (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top) {0}
  have hU := isFerromagnetic_unit (cutInteraction ε lam ⊤ 0)
  let o : ({0} : Finset Site) := ⟨0, mem_singleton_self 0⟩
  have ho (u : ({0} : Finset Site)) : u = o := Subtype.ext (mem_singleton.1 u.2)
  have hK (u v : ({0} : Finset Site)) : kernelMatrix (cutInteraction ε lam ⊤) {0} u v = cutInteraction ε lam ⊤ 0 := by
    rw [ho u, ho v]
    simp [kernelMatrix]
  have h1 := FreeLaws.spinMoment_embed (f := fun _ : ({0} : Finset Site) => ()) (fun u v _ => (ho u).trans (ho v).symm) hgb hJ hU le_rfl
    (fun u v => (hK u v).le) ![o, o]
  have h2 := FreeLaws.spinMoment_embed (f := fun _ : Unit => o) (fun _ _ _ => rfl) hgb hU hJ le_rfl (fun _ _ => (hK _ _).ge) ![(), ()]
  have h3 := FreeLaws.spinMoment_boxLaw_coe g (-lam) (cutInteraction ε lam ⊤) univ ![o, o]
  have e1 : (fun i => ((![o, o] i : ({0} : Finset Site)) : Site)) = ![0, 0] := by
    funext i
    fin_cases i <;> rfl
  rw [e1] at h3
  simp only [spinMoment, Fin.prod_univ_two, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3
  simp only [twoPoint, cutBoxLaw, pow_two]
  exact h3.trans (le_antisymm h1 h2)

/-- `v (A(0) + λ) ≤ 1` by integration by parts (line 1115). -/
theorem twoPoint_isolated_mul_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (ht : g < ⊤) (lam : ℝ) :
    twoPoint (cutBoxLaw ε g lam ⊤ {0}) 0 * (kineticKernel ε 0 + lam) ≤ 1 := by
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h ht.ne⟩
  rw [twoPoint_isolated hε hgb, cutInteraction_top_zero]
  set a := kineticKernel ε 0 + lam
  set μ := ferroLaw g (-lam) (fun _ _ : Unit => -a) 0
  obtain ⟨h0, h1, hint⟩ := ferroLawIsProbability Unit g (-lam) (fun _ _ => -a) 0 hg
  have hP : IsProbabilityMeasure μ := ferroLaw_isProbabilityMeasure h0 h1
  have hi (n : ℕ) : Integrable (fun φ : Unit → ℝ => φ () ^ n) μ := hint _ (by fun_prop) (OneSite.expBounded_pow (OneSite.expBounded_apply ()) n)
  have h := (siteIntegrationByParts Unit g (-lam) (fun _ _ => -a) 0 hg ht (Matrix.IsSymm.ext fun _ _ => rfl) () (fun φ => φ ()) (fun _ => 1)
    (by fun_prop) continuous_const (OneSite.expBounded_apply ()) ⟨1, fun z => ?_⟩ fun φ => ?_).2.2
  · have e (φ : Unit → ℝ) : φ () * (g.toReal * φ () ^ 3 - ∑ y : Unit, -a * φ y - (0 : Unit → ℝ) ()) = g.toReal * φ () ^ 4 + a * φ () ^ 2 := by
      simp only [univ_unique, sum_singleton, Pi.zero_apply, PUnit.default_eq_unit]
      ring
    simp only [e] at h
    rw [integral_add ((hi 4).const_mul _) ((hi 2).const_mul _), integral_const_mul, integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    have h4 : 0 ≤ g.toReal * ∫ φ, φ () ^ 4 ∂μ := mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun φ => by positivity)
    rw [mul_comm]
    linarith
  · rw [abs_one, one_mul]
    exact Real.one_le_exp (by positivity)
  · exact (hasDerivAt_id (φ ())).congr_of_eventuallyEq (.of_forall fun s => by simp)

/-- The row sums of `A` vanish, so the entries off the diagonal have the sum `A(0)`. -/
private theorem tsum_row (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) :
    ∑' z : Site, (if z ∈ ({0} : Finset Site) then 0 else ENNReal.ofReal (cutInteraction ε lam ⊤ (0 - z))) = ENNReal.ofReal (kineticKernel ε 0) := by
  have hJ := Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top
  have hs : HasSum (fun z : Site => -kineticKernel ε z + if z = 0 then kineticKernel ε 0 else 0) (kineticKernel ε 0) := by
    simpa using (kernelRowSums ε hε).1.neg.add (hasSum_ite_eq (0 : Site) (kineticKernel ε 0))
  have hv (z : Site) (hz : z ≠ 0) : cutInteraction ε lam ⊤ z = -kineticKernel ε z + if z = 0 then kineticKernel ε 0 else 0 := by
    simp [cutInteraction, interactionKernel, cutKernelTop, hz]
  have h0 (z : Site) : 0 ≤ -kineticKernel ε z + if z = 0 then kineticKernel ε 0 else 0 := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [← hv z hz]
      exact hJ.2.1 z hz
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 hs.summable]
  refine tsum_congr fun z => ?_
  by_cases hz : z = 0
  · simp [hz]
  · rw [zero_sub, hJ.1, hv z hz]
    simp [hz]

/-- `χ(λ) ≤ 1/λ` for `λ > 0` (Proposition 5.10(i), line 1115). -/
theorem susceptibility_le_inv (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (ht : g < ⊤) (hlam : 0 < lam) :
    susceptibility ε g lam 0 ≤ ENNReal.ofReal (1 / lam) := by
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h ht.ne⟩
  have hle := twoPoint_isolated_mul_le hε hg ht lam
  have h0 : 0 ≤ twoPoint (cutBoxLaw ε g lam ⊤ {0}) 0 := by
    rw [twoPoint_isolated hε hgb]
    exact integral_nonneg fun φ => sq_nonneg _
  have hpos : 0 < twoPoint (cutBoxLaw ε g lam ⊤ {0}) 0 ∨ twoPoint (cutBoxLaw ε g lam ⊤ {0}) 0 = 0 := h0.lt_or_eq.imp id Eq.symm
  have htest := finiteSetTestCriterion ε hε g lam ⊤ hgb ENNReal.zero_lt_top {0} 0 (mem_singleton_self _) le_rfl
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one, exitWeight, sum_singleton, tsum_row hε lam] at htest
  rw [← cutBoxLaw, ← ENNReal.ofReal_mul h0] at htest
  set v := twoPoint (cutBoxLaw ε g lam ⊤ {0}) 0
  have hlt : v * kineticKernel ε 0 < 1 := by
    rcases hpos with h | h
    · linarith [mul_pos h hlam]
    · rw [h, zero_mul]
      exact one_pos
  have h1 := (htest (ENNReal.ofReal_lt_one.2 hlt)).2.1
  rw [← chiTop_top, chiTop_eq_lawSusceptibility]
  refine h1.trans ?_
  have hsub : 0 < 1 - v * kineticKernel ε 0 := sub_pos.2 hlt
  have hvA : 0 ≤ v * kineticKernel ε 0 := by
    obtain ⟨c, hc, C, hC⟩ := kineticKernelBounds
    exact mul_nonneg h0 (hc.le.trans (hC ε hε).2.1)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hvA, ← ENNReal.ofReal_inv_of_pos hsub, ← ENNReal.ofReal_mul (inv_pos.2 hsub).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hsub, mul_one_div, le_div_iff₀ hlam]
  linarith

end Phi44Eps.Proofs.Threshold
