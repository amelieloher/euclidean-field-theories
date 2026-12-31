module

public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Proofs.Geom.Flow.Constant

/-! # CompactProjectedFlow
P2:L1541, L1594. Restrict the constant projected flow to the sphere.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel
open Compact

theorem CompactProjectedFlow.proof : CompactProjectedFlow.Stmt := by
  intro n _ η t z
  obtain ⟨F, hF, _, h⟩ := ProjectedConstantFlow.proof n
  have formula (u : ℝ) (q : Sph n) :
      F ((η, u), ((z : Amb n), (q : Amb n))) = projectedFlow η u z q :=
    hF η u z q
  let move (u : ℝ) (q : Sph n) : Sph n :=
    ⟨F ((η, u), ((z : Amb n), (q : Amb n))), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (h η u z q).2.1⟩
  have move_val (u : ℝ) (q : Sph n) :
      (move u q : Amb n) = F ((η, u), ((z : Amb n), (q : Amb n))) := rfl
  have inverse (u : ℝ) (q : Sph n) : move (-u) (move u q) = q := by
    apply Subtype.ext
    rw [move_val, move_val]
    exact (h η u z q).2.2.2.1
  let f : Sph n ≃ Sph n :=
    { toFun := move t
      invFun := move (-t)
      left_inv := inverse t
      right_inv := fun q => by simpa only [neg_neg] using inverse (-t) q }
  refine ⟨f, ?_, ?_, ?_⟩
  · intro q
    exact (move_val t q).trans (formula t q)
  · intro q
    exact (move_val (-t) q).trans (formula (-t) q)
  · intro q
    have hcurve : (fun u => F ((η, u), ((z : Amb n), (q : Amb n)))) =
        fun u => projectedFlow η u z q := funext (fun u => formula u q)
    have hv := (h η t z q).2.2.2.2.1
    dsimp only at hv
    rw [Bg.spinProj, real_inner_comm, ← move_val t q, hcurve] at hv
    exact hv

end SigmaModel
