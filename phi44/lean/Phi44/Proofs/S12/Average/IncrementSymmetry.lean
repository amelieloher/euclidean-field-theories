module

public import Phi44.Proofs.S12.Average.Symmetry
public import Phi44.Proofs.S12.Average.ScaleIncrement
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.TwoGrad.WeakUnique
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.P1.DynExist.TorusInvariance

/-!
# Translation of an increment and its weak Hessian

The zero-momentum symmetry in paper line 4295 is applied before
conditioning, to each increment and each of its weighted rows.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

open TwoGrad

variable {L : ℕ} [NeZero L]

private theorem translated_increment (hD : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g)
    {A : ℝ → ℝ} {Z : ℝ → TorusField L → ℂ} {G : ℝ → TorusField L → TorusSite L → ℂ}
    (hF : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (j : ℕ) (a x : TorusSite L) :
    let v := scaleIncrement (fun i => G (r i)) (fun _ => waveCoeff 0) j
    (fun φ => v (fun z => φ (z + a)) (x - a)) =ᵐ[torusGibbs L mass g] fun φ => v φ x := by
  intro v
  cases j with
  | zero =>
    filter_upwards [response_zero_grad_shift hD mass g hg hF (hr 0) a x] with φ hφ
    change G (r 0) (fun z => φ (z + a)) (x - a) - waveCoeff 0 (x - a) = G (r 0) φ x - waveCoeff 0 x
    rw [hφ, waveCoeff_zero_eq, waveCoeff_zero_eq]
  | succ j =>
    filter_upwards [response_zero_grad_shift hD mass g hg hF (hr (j + 1)) a x,
      response_zero_grad_shift hD mass g hg hF (hr j) a x] with φ hφ hφ'
    change G (r (j + 1)) (fun z => φ (z + a)) (x - a) - G (r j) (fun z => φ (z + a)) (x - a) =
      G (r (j + 1)) φ x - G (r j) φ x
    rw [hφ, hφ']

private theorem torus_row_symmetry (hD : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g)
    (v : TorusField L → TorusSite L → ℂ) (U : TorusField L → TorusSite L → TorusSite L → ℂ) :
    let μ := torusGibbs L mass g
    (∀ x, IsWeakGrad μ (fun φ => v φ x) (fun φ u => U φ x u)) →
    (∀ a x, (fun φ => v (fun z => φ (z + a)) (x - a)) =ᵐ[μ] fun φ => v φ x) →
    ∀ x y, sqNorm μ (fun φ => v φ x) = sqNorm μ (fun φ => v φ y) ∧
      ∀ w : ℝ → ℂ,
        sqNormField μ (fun φ u => w (torusDist x u) * U φ x u) =
          sqNormField μ (fun φ u => w (torusDist y u) * U φ y u) := by
  intro μ hU htrans x y
  let a := x - y
  let e := DynExist.torusShift L a
  have he : ⇑e = fun (φ : TorusField L) z => φ (z + a) := by
    funext φ u
    exact DynExist.torusShift_apply L a φ u
  have hp : MeasurePreserving e μ μ := by
    rw [he]
    exact measurePreserving_torusGibbs_shift mass g a
  have hxy : x - a = y := by dsimp [a]; abel
  have hv := htrans a x
  refine ⟨?_, fun w => ?_⟩
  · rw [hxy] at hv
    unfold sqNorm
    rw [← hp.lintegral_comp_emb e.measurableEmbedding (fun φ => ‖v φ y‖ₑ ^ 2)]
    apply lintegral_congr_ae
    filter_upwards [hv] with φ hφ
    rw [he, hφ]
  · have hd := S12Exist.torusDensity hD mass g hg (L := L)
    have hH := (S12Exist.smoothEnergy mass g (L := L)).continuous
    have habs : (volume : Measure (TorusField L)) ≪ μ := absolutelyContinuous_tilted hd.1
    let E := (Equiv.addRight a).symm
    have h := isWeakGrad_comp_fieldPerm E (measurePreserving_torusGibbs_shift mass g a) (hU (x - a))
    have hh : IsWeakGrad μ (fun φ => v (fun z => φ (z + a)) (x - a))
        (fun φ u => U (fun z => φ (z + a)) (x - a) (u - a)) := by
      have heq : (fun (φ : TorusField L) i => U (fun j => φ (E.symm j)) (x - a) (E i)) =
          fun φ u => U (fun z => φ (z + a)) (x - a) (u - a) := by
        funext φ u
        change U (fun z => φ (z + a)) (x - a) ((Equiv.addRight a).symm u) = _
        simp [sub_eq_add_neg]
      rw [heq] at h
      exact h
    have hw := TwoGrad.weakGrad_congr_ae habs hh hv (fun _ => EventuallyEq.rfl)
    have hrow (u : TorusSite L) :
        (fun φ => U (fun z => φ (z + a)) (x - a) (u - a)) =ᵐ[μ] fun φ => U φ x u :=
      TwoGrad.weakGrad_unique_gibbs hH hd hw (hU x) u
    unfold sqNormField
    rw [← hp.lintegral_comp_emb e.measurableEmbedding
      (fun φ => ∑ u, ‖w (torusDist y u) * U φ y u‖ₑ ^ 2)]
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hrow] with φ hφ
    rw [he]
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun u => ?_
    have hval := hφ u
    rw [hxy] at hval
    change ‖w (torusDist x u) * U φ x u‖ₑ ^ 2 =
      ‖w (torusDist y (u - a)) * U (fun z => φ (z + a)) y (u - a)‖ₑ ^ 2
    rw [hval]
    have hdist : torusDist (x - a) (u - a) = torusDist x u := by
      simp only [torusDist, Pi.sub_apply, cdist, sub_sub_sub_cancel_right]
    rw [show torusDist y (u - a) = torusDist x u from hxy ▸ hdist]

public theorem increment_zero_row_symmetry (hD : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g)
    {A : ℝ → ℝ} {Z : ℝ → TorusField L → ℂ} {G : ℝ → TorusField L → TorusSite L → ℂ}
    (hF : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (j : ℕ)
    (U : TorusField L → TorusSite L → TorusSite L → ℂ) :
    let μ := torusGibbs L mass g
    let v := scaleIncrement (fun i => G (r i)) (fun _ => waveCoeff 0) j
    (∀ x, IsWeakGrad μ (fun φ => v φ x) (fun φ u => U φ x u)) →
    ∀ x y, sqNorm μ (fun φ => v φ x) = sqNorm μ (fun φ => v φ y) ∧
      ∀ w : ℝ → ℂ,
        sqNormField μ (fun φ u => w (torusDist x u) * U φ x u) =
          sqNormField μ (fun φ u => w (torusDist y u) * U φ y u) := by
  intro μ v hU x y
  exact torus_row_symmetry hD mass g hg v U hU (translated_increment hD mass g hg hF r hr j) x y

end Phi44.Proofs.Average
