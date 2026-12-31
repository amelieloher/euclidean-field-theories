module

public import SigmaModel.Defs.FormCalc.Hodge
import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent
import SigmaModel.Proofs.FormCalc.Response.Graph
import SigmaModel.Proofs.FormCalc.Score.Scaling

/-!
# Pairing at positive mass

The graph resolvent pairing on exact fields (L6272–L6280).
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Mass

open Bg

variable {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weak scalar equation and the exact-field Hodge resolvent give the
pairing with two gradients, measured at a common real speed. -/
theorem resolventPairing (G₀ : Submodule ℂ (WithLp 2 (E × F)))
    (G₁ : Submodule ℂ (WithLp 2 (F × H)))
    (K : Submodule ℂ (WithLp 2 (F × WithLp 2 (E × H))))
    [G₀.HasOrthogonalProjection] [K.HasOrthogonalProjection]
    (hK : K = jointGraph ℂ G₀ G₁)
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, 0) ∈ G₁)
    (a : ℝ) (g f : E) (Dg Df : F)
    (hg : WithLp.toLp 2 (g, (a : ℂ) • Dg) ∈ G₀)
    (hf : WithLp.toLp 2 (f, (a : ℂ) • Df) ∈ G₀) :
    ⟪g, f - (minPair G₀ f).fst⟫_ℂ = ((a ^ 2 : ℝ) : ℂ) *
      ⟪Dg, (minPair (F := WithLp 2 (E × H)) K Df).fst⟫_ℂ := by
  subst K
  let K := jointGraph ℂ G₀ G₁
  let m := minPair G₀ f
  have hlift := HilbertMiddle.lift_unit_solution hcomplex hf
    (HilbertMiddle.minPair_solves G₀ f)
  have he : minPair K ((a : ℂ) • Df) =
      WithLp.toLp 2 (m.snd, WithLp.toLp 2 (f - m.fst, 0)) :=
    Spectrum.solvesGraphForm_unique one_pos (HilbertMiddle.minPair_solves K _) hlift
  rw [minPair_smul] at he
  have h := congrArg (fun p : WithLp 2 (F × WithLp 2 (E × H)) => p.fst) he
  change (a : ℂ) • (minPair K Df).fst = m.snd at h
  have ha := Response.minPair_adj G₀ f _ hg
  change ⟪f - m.fst, g⟫_ℂ = ⟪m.snd, (a : ℂ) • Dg⟫_ℂ at ha
  have hb := congrArg (starRingEnd ℂ) ha
  simp only [inner_conj_symm] at hb
  change ⟪g, f - m.fst⟫_ℂ = _
  rw [hb, ← h, inner_smul_left, show (starRingEnd ℂ) (a : ℂ) = (a : ℂ) from Complex.conj_ofReal a,
    inner_smul_right, ← mul_assoc,
    ← Complex.ofReal_mul, ← pow_two]

end SigmaModel.FormCalc.Mass
