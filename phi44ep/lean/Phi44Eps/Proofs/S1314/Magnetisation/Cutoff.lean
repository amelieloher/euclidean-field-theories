module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S1314.LeeYang.Main
import Phi44Eps.Proofs.S1314.Magnetisation.Finite
import Phi44Eps.Proofs.S1314.UniformField.Law
import Phi44Eps.Proofs.S1314.UniformField.Monotone
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma 13.1, first part: the interaction beyond the length `R`

Target `uniformFieldMagnetisationCutoff : Phi44Eps.UniformFieldMagnetisation.partCutoff.Stmt`; paper `paper/phi44eps.tex`, e.magn.cut, lines 4652–4681.

The paper differentiates in the length, from `R` to infinity. Here the kernel `D_R` is switched on linearly: on the torus let `m(s)` be the mean in the field `h` for the additional energy
`(s/2)⟨φ,D_Rφ⟩`, `0 ≤ s ≤ 1`. The same inequalities give `-(d_R/h) m² ≤ m' ≤ 0`, so `0 ≤ (1/m)' ≤ d_R/h`, and the integral over `[0,1]` is the claim on the torus. No derivative in the length
is needed. The means on the tori converge by e.magn.mean.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CutMagnetisation

/-- If `-c m² ≤ m' ≤ 0` on `[0,1]` and `m(1) > 0`, then `0 ≤ 1/m(1) - 1/m(0) ≤ c`. -/
private theorem inv_sub_inv_mem {m m' : ℝ → ℝ} {c : ℝ} (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m (m' s) s) (h0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, m' s ≤ 0)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, -(c * m s ^ 2) ≤ m' s) (hm : 0 < m 1) : 0 < m 0 ∧ 0 ≤ 1 / m 1 - 1 / m 0 ∧ 1 / m 1 - 1 / m 0 ≤ c := by
  have hanti : AntitoneOn m (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s (interior_subset hs)).deriv]
    exact h0 s (interior_subset hs)
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < m s := fun s hs => hm.trans_le (hanti hs (Set.right_mem_Icc.2 zero_le_one) hs.2)
  have hi : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => (m s)⁻¹) (-m' s / m s ^ 2) s := fun s hs => (hd s hs).fun_inv (hpos s hs).ne'
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun s => (m s)⁻¹) (fun s => -m' s / m s ^ 2) zero_lt_one
    (fun s hs => (hi s hs).continuousAt.continuousWithinAt) fun s hs => hi s (Set.Ioo_subset_Icc_self hs)
  rw [sub_zero, div_one] at he
  have hs' := Set.Ioo_subset_Icc_self hs
  have hsq : 0 < m s ^ 2 := pow_pos (hpos s hs') 2
  rw [one_div, one_div, ← he]
  refine ⟨hpos 0 (Set.left_mem_Icc.2 zero_le_one), div_nonneg (neg_nonneg.2 (h0 s hs')) hsq.le, (div_le_iff₀ hsq).2 ?_⟩
  linarith only [h1 s hs']

section Torus

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The matrix with a part `s` of the cutoff is a convex combination. -/
private theorem torusMatrix_line (D : TorusSite N → ℝ) (s : ℝ) (x y : TorusSite N) :
    torusMatrix N ε lam (s • D) x y = (1 - s) * torusMatrix N ε lam 0 x y + s * torusMatrix N ε lam D x y := by
  simp only [torusMatrix, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

private theorem mean_const (g : ℝ≥0∞) (D : TorusSite N → ℝ) (h : ℝ) (a : TorusSite N) :
    fieldMean (torusLaw N ε g lam D fun _ => h) a = fieldMean (torusLaw N ε g lam D fun _ => h) 0 := by
  have hm : Measurable fun (φ : TorusField N) (x : TorusSite N) => φ (x + a) := by fun_prop
  conv_rhs => rw [← freeStateInvariant.2 N ε g lam D h a, fieldMean, integral_map hm.aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
  simp only [zero_add, fieldMean]

/-- The estimate e.magn.cut on a torus on which the mean with the cutoff is positive. -/
theorem torus_cutoff (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {h : ℝ} (hh : 0 < h)
    (hm : 0 < fieldMean (torusLaw N ε g lam (torusCutKernel N ε R) fun _ => h) 0) :
    0 < fieldMean (torusLaw N ε g lam 0 fun _ => h) 0 ∧
      0 ≤ 1 / fieldMean (torusLaw N ε g lam (torusCutKernel N ε R) fun _ => h) 0 - 1 / fieldMean (torusLaw N ε g lam 0 fun _ => h) 0 ∧
      1 / fieldMean (torusLaw N ε g lam (torusCutKernel N ε R) fun _ => h) 0 - 1 / fieldMean (torusLaw N ε g lam 0 fun _ => h) 0 ≤ cutMass ε R / h := by
  set D := torusCutKernel N ε R with hD
  obtain ⟨hD0, hDs⟩ := ((kernelRowSums ε hε).2.2.2 N).2 R hR
  have hF := ((interactionIncreases ε hε lam).2.2 N).1
  have hF0 : IsFerromagnetic (torusMatrix N ε lam 0) := by
    simpa only [torusCutInteraction, torusCutKernelTop, ite_true] using hF ⊤ ENNReal.zero_lt_top
  have hF1 : IsFerromagnetic (torusMatrix N ε lam D) := by
    simpa only [torusCutInteraction, torusCutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le] using hF _ (ENNReal.ofReal_pos.2 hR)
  have hFs {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsFerromagnetic (torusMatrix N ε lam (s • D)) := by
    refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
    · rw [torusMatrix_line, torusMatrix_line, hF0.1.apply, hF1.1.apply]
    · rw [torusMatrix_line]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (hF0.2 x y hxy)) (mul_nonneg hs.1 (hF1.2 x y hxy))
  let E : Matrix (TorusSite N) (TorusSite N) ℝ := fun x y => D (x - y)
  have hE (x y : TorusSite N) : E x y = torusMatrix N ε lam 0 x y - torusMatrix N ε lam D x y := by
    simp only [E, torusMatrix, Pi.zero_apply]
    ring
  have hEs : E.IsSymm := Matrix.IsSymm.ext fun x y => by rw [hE, hE, hF0.1.apply, hF1.1.apply]
  have hEr (y : TorusSite N) : ∑ z, E y z = cutMass ε R := ((Equiv.subLeft y).sum_comp D).trans hDs
  have hd (s : ℝ) (y z : TorusSite N) : HasDerivAt (fun s : ℝ => torusMatrix N ε lam (s • D) y z) (-E y z) s := by
    have h1 : HasDerivAt (fun s : ℝ => torusMatrix N ε lam 0 y z + s * -E y z) (1 * -E y z) s := ((hasDerivAt_id s).mul_const _).const_add _
    rw [one_mul] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [torusMatrix_line, hE]
    ring
  have key (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) := hasDerivAt_mean_line hgb (hd s) (hFs hs) (fun y z => hD0 _) hEs hEr hh 0 (mean_const g (s • D) h)
  choose! m' h1 h2 h3 using key
  have h := inv_sub_inv_mem h1 h2 h3 (by rw [one_smul]; exact hm)
  simp only [one_smul, zero_smul] at h
  exact h

end Torus

end CutMagnetisation

open CutMagnetisation

/-- **Lemma 13.1**, first part (e.magn.cut, line 4656). -/
theorem uniformFieldMagnetisationCutoff : Phi44Eps.UniformFieldMagnetisation.partCutoff.Stmt := by
  intro ε hε0 hε1 g lam hgb R h hR hh
  have hR' := ENNReal.ofReal_pos.2 hR
  have hc : IsCutoff ε (cutKernel ε R) := .inr ⟨R, hR, rfl⟩
  have hp1 := (uniformFieldMonotone ε hε0 hε1 g lam hgb _ hc h hh).1
  have hp0 := (uniformFieldMonotone ε hε0 hε1 g lam hgb 0 (.inl rfl) h hh).1
  have l1 := ((magnetisationDerivative ε hε0 hε1 g lam hgb _ hR').2.2 h hh).2
  have l0 := ((magnetisationDerivative ε hε0 hε1 g lam hgb ⊤ ENNReal.zero_lt_top).2.2 h hh).2
  simp only [torusCutLawTop, torusCutKernelTop, cutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le] at l1
  simp only [torusCutLawTop, torusCutKernelTop, cutKernelTop, ite_true] at l0
  have hl := ((l1.inv₀ hp1.ne').sub (l0.inv₀ hp0.ne'))
  simp only [← one_div] at hl
  have hev : ∀ᶠ N : ℕ+ in atTop, 0 < fieldMean (torusLaw N ε g lam (torusCutKernel N ε R) fun _ => h) 0 := l1.eventually (lt_mem_nhds hp1)
  refine ⟨(uniformFieldLaw ε hε0 hε1 g lam hgb _ hc h hh.le).1, (uniformFieldLaw ε hε0 hε1 g lam hgb 0 (.inl rfl) h hh.le).1, hp1, hp0, ?_, ?_⟩
  · exact ge_of_tendsto hl (hev.mono fun N hN => (torus_cutoff ⟨hε0, hε1⟩ hgb hR hh hN).2.1)
  · exact le_of_tendsto hl (hev.mono fun N hN => (torus_cutoff ⟨hε0, hε1⟩ hgb hR hh hN).2.2)

end Phi44Eps.Proofs
