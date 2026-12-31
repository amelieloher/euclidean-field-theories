module

public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.TwoGrad.ShiftLaws
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.P1.DynExist.TorusInvariance

/-!
# Second moment of one stationary component

For the translation-invariant test in line 5260, the moment at
one site is the full squared norm divided by the torus volume.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- The sector-zero weak gradient has the same squared norm at
every translated site. -/
public theorem stationary_gradient_component_le {L : ℕ} [NeZero L] {H : TorusField L → ℝ}
    (hH : Continuous H) (hSym : IsLatticeSymmetric H) (hD : HasGibbsDensity H)
    {f : TorusField L → ℂ} {v : TorusField L → TorusSite L → ℂ}
    (hf : InSector (gibbsLaw H) 0 f) (hGrad : IsWeakGrad (gibbsLaw H) f v)
    (x : TorusSite L) :
    (sqNorm (gibbsLaw H) (fun φ => v φ x)).toReal =
      (sqNormField (gibbsLaw H) v).toReal / (L : ℝ) ^ 4 := by
  let μ := gibbsLaw H
  let V (y : TorusSite L) := (sqNorm μ (fun φ => v φ y)).toReal
  have he (y : TorusSite L) : V x = V y := by
    let a := y - x
    let e := DynExist.torusShift L a
    have heq : ⇑e = fun (φ : TorusField L) z => φ (z + a) :=
      funext fun φ => funext (DynExist.torusShift_apply L a φ)
    have hpres : MeasurePreserving e μ μ := heq ▸ gibbsLaw_shift_preserving a H hSym
    have hh := sector_zero_gradient_shift hH hSym hD hf hGrad a x
    have hxy : x + a = y := by dsimp only [a]; abel
    rw [hxy] at hh
    have hh' : (fun φ => v (e φ) x) =ᵐ[μ] fun φ => v φ y := by
      filter_upwards [hh] with φ hφ
      exact (congrArg (fun ψ => v ψ x) (congrFun heq φ)).trans hφ
    change (sqNorm μ (fun φ => v φ x)).toReal = (sqNorm μ (fun φ => v φ y)).toReal
    congr 1
    unfold sqNorm
    rw [← hpres.lintegral_comp_emb e.measurableEmbedding (fun φ => ‖v φ x‖ₑ ^ 2)]
    exact lintegral_congr_ae (hh'.mono fun _ eq => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) eq)
  have hsum : (sqNormField μ v).toReal = (L : ℝ)^4 * V x := by
    rw [field_norm_sum hGrad.2.1]
    change (∑ i, V i) = (L : ℝ)^4 * V x
    simp_rw [← he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [TorusSite, Fintype.card_pi, ZMod.card]
  change V x = (sqNormField μ v).toReal / (L : ℝ)^4
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  rw [hsum, eq_div_iff (pow_ne_zero _ hL.ne')]
  ring

end Phi44.Proofs.TwoGrad
