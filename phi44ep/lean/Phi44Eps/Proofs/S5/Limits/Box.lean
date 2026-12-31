module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroContinuity.Law
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Interaction.Continuous
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Local

/-!
# A fixed finite set under convergent parameters

Paper `paper/phi44eps.tex`, lines 1041–1044: "In a fixed finite set `Λ` the moments are continuous in the parameters" and "In (ii) let first `Λ` be a fixed finite set. The moments of `E^{(k)}_Λ` converge to
those of `E_Λ`. This needs a reason only if `g = ∞` and `g_k < ∞`." The limit of the laws is `FerroLawContinuous`, that of the couplings `InteractionContinuous`.

* `tendsto_of_ofReal_abs`: convergence of numbers from convergence of the distances in `[0,∞]`.
* `tendsto_kernel`, `tendsto_kernel_tsum`: the kernels without the mass, and their sums.
* `tendsto_spinMoment_box`, `tendsto_twoPoint_box`: the moments of the free laws in `Λ`.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Limits

theorem tendsto_of_ofReal_abs {ι : Type*} {l : Filter ι} {f : ι → ℝ} {a : ℝ} (h : Tendsto (fun i => ENNReal.ofReal |f i - a|) l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h1
  exact h1.congr fun i => ENNReal.toReal_ofReal (abs_nonneg _)

variable {ι : Type} {l : Filter ι} {εs : ι → ℝ} {gs : ι → ℝ≥0∞} {lams : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

private theorem tendsto_l1 (h : ParamsConverge l εs gs lams Rs ε g lam R) :
    Tendsto (fun i => ∑' x : Site, ENNReal.ofReal |cutInteraction (εs i) 0 (Rs i) x - cutInteraction ε 0 R x|) l (𝓝 0) :=
  (interactionContinuous ι l εs Rs ε R (h.1.mono fun _ hi => ⟨hi.1, hi.2.2⟩) h.2.1.2.2 h.2.2.1 h.2.2.2.2.1).1

/-- The entries of the interaction converge. The mass is left out. -/
theorem tendsto_kernel (h : ParamsConverge l εs gs lams Rs ε g lam R) (z : Site) :
    Tendsto (fun i => cutInteraction (εs i) 0 (Rs i) z) l (𝓝 (cutInteraction ε 0 R z)) :=
  tendsto_of_ofReal_abs (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_l1 h) (fun _ => zero_le)
    fun i => ENNReal.le_tsum (f := fun x : Site => ENNReal.ofReal |cutInteraction (εs i) 0 (Rs i) x - cutInteraction ε 0 R x|) z)

/-- The row sums of the interaction converge. -/
theorem tendsto_kernel_tsum (h : ParamsConverge l εs gs lams Rs ε g lam R) :
    Tendsto (fun i => ∑' z, cutInteraction (εs i) 0 (Rs i) z) l (𝓝 (∑' z, cutInteraction ε 0 R z)) := by
  refine tendsto_of_ofReal_abs (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_l1 h) (.of_forall fun _ => zero_le) ?_)
  filter_upwards [h.1] with i hi
  have h1 := (Interaction.summable_cutInteraction hi.1 0 hi.2.2).sub (Interaction.summable_cutInteraction h.2.1.1 0 h.2.1.2.2)
  rw [← (Interaction.summable_cutInteraction hi.1 0 hi.2.2).tsum_sub (Interaction.summable_cutInteraction h.2.1.1 0 h.2.1.2.2),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h1.abs]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm h1.norm)

/-- **The moments of the free law in a fixed finite set are continuous in the parameters**, also in the Ising limit. -/
theorem tendsto_spinMoment_box (h : ParamsConverge l εs gs lams Rs ε g lam R) (Λ : Finset Site) {m : ℕ} (x : Fin m → Site) :
    Tendsto (fun i => spinMoment (cutBoxLaw (εs i) (gs i) (lams i) (Rs i) Λ) univ x) l (𝓝 (spinMoment (cutBoxLaw ε g lam R Λ) univ x)) := by
  by_cases hx : ∀ i, x i ∈ Λ
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    simp only [cutBoxLaw, FreeLaws.spinMoment_boxLaw_of_notMem _ _ _ (mem_univ i) hi]
    exact tendsto_const_nhds
  lift x to Fin m → Λ using hx
  simp only [cutBoxLaw, FreeLaws.spinMoment_boxLaw_coe]
  refine (ferroLawContinuous Λ ι l gs (fun i => -lams i) (fun i => kernelMatrix (cutInteraction (εs i) (lams i) (Rs i)) Λ) 0 g (-lam)
    (kernelMatrix (cutInteraction ε lam R) Λ) 0 (h.1.mono fun _ hi => hi.2.1) h.2.1.2.1 h.2.2.2.1 (fun u v huv => ?_) (fun _ => tendsto_const_nhds)
    (fun hg u => ?_) (fun hg u => ?_) (fun φ => ∏ i, φ (x i)) (by fun_prop) (Sources.expBounded_monomial x)).2.2
  · have h1 : u.1 - v.1 ≠ 0 := sub_ne_zero.2 fun e => huv (Subtype.ext e)
    simp only [kernelMatrix, cutInteraction_add _ (lams _), cutInteraction_add _ lam, h1, ite_false, sub_zero]
    exact tendsto_kernel h _
  · simp only [kernelMatrix, sub_self, cutInteraction_add _ (lams _), cutInteraction_add _ lam, ite_true]
    exact (tendsto_kernel h 0).sub (h.2.2.2.2.2.1 hg)
  · have h1 := h.2.2.2.2.2.2 hg
    have h2 : Tendsto (fun i => ((gs i)⁻¹).toReal) l (𝓝 0) := by
      have h3 := h.2.2.2.1.inv
      rw [hg, ENNReal.inv_top] at h3
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    have h4 := h1.neg.add ((tendsto_kernel h 0).mul h2)
    rw [mul_zero, add_zero] at h4
    refine h4.congr fun i => ?_
    simp only [kernelMatrix, sub_self, cutInteraction_add _ (lams _), ite_true]
    split_ifs with hi
    · simp [hi]
    · rw [ENNReal.toReal_inv]
      ring

theorem tendsto_twoPoint_box (h : ParamsConverge l εs gs lams Rs ε g lam R) (Λ : Finset Site) (x : Site) :
    Tendsto (fun i => twoPoint (cutBoxLaw (εs i) (gs i) (lams i) (Rs i) Λ) x) l (𝓝 (twoPoint (cutBoxLaw ε g lam R Λ) x)) := by
  have h1 := tendsto_spinMoment_box h Λ ![0, x]
  simpa only [spinMoment_pair, Matrix.cons_val_zero, Matrix.cons_val_one, ← twoPoint_eq_pairMoment] using h1

end Phi44Eps.Proofs.Limits
