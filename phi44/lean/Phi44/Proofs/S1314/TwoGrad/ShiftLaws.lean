module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.P1.DynExist.TorusInvariance
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.TwoGrad.WeakUnique
import Phi44.Proofs.S1314.TwoGrad.WeakDomain

/-!
# Translating the observation laws and weak tests

Step 2 uses the same rare-event estimate about the center of
each coarse block. These identities translate the conditional
laws and the weak test gradients.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.TwoGrad

private abbrev shift {L : ℕ} (a : TorusSite L) (φ : TorusField L) : TorusField L :=
  fun x => φ (x + a)

private theorem shift_equiv_apply {L : ℕ} (a : TorusSite L) :
    (⇑(DynExist.torusShift L a)) = shift a := by
  funext φ x
  exact DynExist.torusShift_apply L a φ x

/-- If the potential is transported by a shift, the Gibbs law is the
push-forward by that shift. The normalizer transports by the same
volume-preserving permutation. -/
public theorem gibbsLaw_map_shift {L : ℕ} [NeZero L]
    (a : TorusSite L) (H H' : TorusField L → ℝ)
    (hH : ∀ φ, H' (fun x => φ (x + a)) = H φ) :
    (gibbsLaw H).map (fun (φ : TorusField L) x => φ (x + a)) = gibbsLaw H' := by
  let e := DynExist.torusShift L a
  have he : ⇑e = shift a := shift_equiv_apply a
  change (gibbsLaw H).map (shift a) = _
  rw [← he]
  have hpres : MeasurePreserving e (volume : Measure (TorusField L)) volume :=
    DynExist.measurePreserving_torusShift L a
  have hE (φ : TorusField L) : H' (e φ) = H φ := by
    rw [show e φ = (fun x => φ (x + a)) from congrFun he φ]
    exact hH φ
  have hInt : (∫ φ : TorusField L, Real.exp (-H φ)) = ∫ φ : TorusField L, Real.exp (-H' φ) := by
    simpa only [Function.comp_apply, hE] using
      hpres.integral_comp e.measurableEmbedding (fun φ => Real.exp (-H' φ))
  refine Measure.ext_of_lintegral _ fun F _ => ?_
  rw [e.measurableEmbedding.lintegral_map]
  simp only [gibbsLaw, lintegral_tilted, hInt]
  simpa only [hE] using
    hpres.lintegral_comp_emb e.measurableEmbedding
      (fun φ => ENNReal.ofReal (Real.exp (-H' φ) / ∫ ψ, Real.exp (-H' ψ)) * F φ)

/-- A translation-invariant potential has a translation-invariant law. -/
public theorem gibbsLaw_shift_preserving {L : ℕ} [NeZero L] (a : TorusSite L)
    (H : TorusField L → ℝ) (hH : IsLatticeSymmetric H) :
    MeasurePreserving (fun (φ : TorusField L) x => φ (x + a)) (gibbsLaw H) (gibbsLaw H) :=
  ⟨by fun_prop, gibbsLaw_map_shift a H H (hH.1 a)⟩

/-- Translated sector-zero functions have translated derivatives,
with the equality in the underlying Gibbs law. -/
public theorem sector_zero_gradient_shift {L : ℕ} [NeZero L] {H : TorusField L → ℝ}
    (hH : Continuous H) (hSym : IsLatticeSymmetric H) (hD : HasGibbsDensity H)
    {f : TorusField L → ℂ} {v : TorusField L → TorusSite L → ℂ}
    (hf : InSector (gibbsLaw H) 0 f) (hGrad : IsWeakGrad (gibbsLaw H) f v)
    (a x : TorusSite L) :
    (fun φ => v (fun z => φ (z + a)) x) =ᵐ[gibbsLaw H] fun φ => v φ (x + a) := by
  let e := (Equiv.addRight a).symm
  have hv := isWeakGrad_comp_fieldPerm e (gibbsLaw_shift_preserving a H hSym) hGrad
  have he : (fun φ => f (shift a φ)) =ᵐ[gibbsLaw H] f := by
    have hfa := hf (-a)
    have hphase : wavePhase (0 : TorusSite L) (-a) = 0 := by simp [wavePhase]
    change ∀ᵐ φ ∂gibbsLaw H, f (fun x => φ (x - -a)) =
      Complex.exp (wavePhase (0 : TorusSite L) (-a) * Complex.I) * f φ at hfa
    change ∀ᵐ φ ∂gibbsLaw H, f (fun x => φ (x + a)) = f φ
    simpa only [sub_neg_eq_add, hphase, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul] using hfa
  have hvol : (volume : Measure (TorusField L)) ≪ gibbsLaw H := absolutelyContinuous_tilted hD.1
  have hv' : IsWeakGrad (gibbsLaw H) f (fun φ i => v (shift a φ) (i - a)) :=
    weakGrad_congr_ae hvol hv he (fun i => ae_of_all _ fun φ => by
      change v (fun j => φ ((Equiv.addRight a) j)) ((Equiv.addRight a).symm i) = v (fun j => φ (j + a)) (i - a)
      simp [sub_eq_add_neg])
  have hh := weakGrad_unique_gibbs hH hD hv' hGrad (x + a)
  simpa only [add_sub_cancel_right] using hh

/-- The embedding of a coarse center into its fine torus is additive. -/
public theorem scaleSite_add {s N : ℕ} [NeZero s] [NeZero N] (a b : TorusSite N) :
    scaleSite s (a + b) = scaleSite s a + scaleSite s b := by
  funext i
  simp only [scaleSite, Pi.add_apply, ZMod.val_add]
  rw [Nat.mul_comm (_ % N), ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.mul_add, Nat.cast_add]
  simp only [Nat.mul_comm s]

private theorem blockAvg_shift {s N : ℕ} [NeZero s] [NeZero N]
    (a y : TorusSite N) (x : TorusSite (s * N)) :
    blockAvg s N (y + a) (x + scaleSite s a) = blockAvg s N y x := by
  have he : inBlock s (y + a) (x + scaleSite s a) ↔ inBlock s y x := by
    simp only [inBlock, torusDistInf, scaleSite_add, Pi.add_apply, cdist, add_sub_add_right_eq_sub]
  simp only [blockAvg, Matrix.of_apply, he]

private theorem blockAvg_mulVec_shift {s N : ℕ} [NeZero s] [NeZero N]
    (a : TorusSite N) (φ : TorusField (s * N)) :
    blockAvg s N *ᵥ shift (scaleSite s a) φ = shift a (blockAvg s N *ᵥ φ) := by
  funext y
  unfold Matrix.mulVec dotProduct
  change (∑ x, blockAvg s N y x * φ (x + scaleSite s a)) =
    ∑ x, blockAvg s N (y + a) x * φ x
  exact Fintype.sum_equiv (Equiv.addRight (scaleSite s a)) _ _
    (fun x => by rw [Equiv.coe_addRight, blockAvg_shift])

/-- The first posterior only contains a sum of one-site terms,
which translates with the observed field. -/
public theorem spinConditionalLaw_map_shift {L : ℕ} [NeZero L]
    (mass g : ℝ) (a : TorusSite L) (ψ : TorusField L) :
    (spinConditionalLaw L mass g ψ).map (fun (φ : TorusField L) x => φ (x + a)) =
      spinConditionalLaw L mass g (fun x => ψ (x + a)) := by
  unfold spinConditionalLaw
  apply gibbsLaw_map_shift
  intro φ
  unfold spinPotential
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => rfl)

/-- The posterior of a block observation translates on the fine
torus by the block width times the coarse shift. -/
public theorem conditionalLaw_map_shift {s N : ℕ} [NeZero s] [NeZero N]
    (H : TorusField (s * N) → ℝ) (hH : IsLatticeSymmetric H) (a : TorusSite N) (ψ : TorusField N) :
    (conditionalLaw s H ψ).map (fun (φ : TorusField (s * N)) x => φ (x + scaleSite s a)) =
      conditionalLaw s H (fun x => ψ (x + a)) := by
  unfold conditionalLaw
  apply gibbsLaw_map_shift
  intro φ
  unfold conditionalPotential
  rw [hH.1 (scaleSite s a) φ]
  change H φ + 1 / 2 * ∑ y, ((blockAvg s N *ᵥ shift (scaleSite s a) φ) y - shift a ψ y) ^ 2 = _
  rw [blockAvg_mulVec_shift]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

end Phi44.Proofs.TwoGrad
