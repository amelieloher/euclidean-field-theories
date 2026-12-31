module

public import SigmaModel.Statements.Lift.Copy
import SigmaModel.Proofs.Lift.Products.GradientMajorant
import SigmaModel.Proofs.Lift.Products.Measurability
import SigmaModel.Proofs.Lift.CopyMatrices.Fields
import SigmaModel.Proofs.Tools.Kernels.Schur

/-!
# LiftCopyGradient

The pointwise first-copy estimate (L4160) retains the original coarse gradient.
Apply Schur with the descendant count of L4164 to obtain L4147.
-/

public section

namespace SigmaModel

open MeasureTheory LiftCopyProof LiftProductProof
open scoped Matrix

private theorem liftAtSite_sub {G : Type} {n : ℕ} (v w : LiftLabel G n → ℝ) (x : G) :
    liftAtSite (v - w) x = liftAtSite v x - liftAtSite w x := rfl

theorem LiftCopyGradient.proof : LiftCopyGradient.Stmt := by
  intro n ρ H₀ hρ hρ' hH
  refine ⟨H₀, hH, ?_⟩
  intro φ L hφ hL g X i m hX U hU Ω _ μ p q hp hUmeas f hf
  let k := i+(m+1)
  let V := fun ω j => U j (q j ω) (q (j+1) ω)
  let K := fun ω => X.liftProduct (V ω) i (m+1) - X.liftTailCopy g (V ω) i m
  let diff := fun x ω => liftAtSite (K ω *ᵥ f ω) x
  let df := liftSpatialGrad (X.per k).step (fun x ω => liftAtSite (f ω) x)
  let r := H₀ * ρ^m
  let t := (L : ℝ)^(m+1)
  have hr : 0 ≤ r := by positivity
  have ht : 0 ≤ t := by positivity
  obtain ⟨H, hHpt⟩ := error_majorant (L := L) hρ.le U hU
  have hrow (x) : ∑ e, H.val x e ≤ r := H.row x
  have hcol (e) : ∑ x, H.val x e ≤ r*t^2 := by
    have he := edge_columns (by omega : 0 < L) hX (by omega : i ≤ k) H e
    have hm : k-i = m+1 := by omega
    rw [hm, Nat.mul_comm 2, pow_mul] at he
    simpa only [r, t, mul_comm] using he
  have hfsite (x : X.Grp k) : MemLp (fun ω => liftAtSite (f ω) x) (ENNReal.ofReal p) μ :=
    memLp_piLp_iff.mpr fun τ => hf (x, τ)
  have hdf (e) : MemLp (df e) (ENNReal.ofReal p) μ :=
    (hfsite (e.1+(X.per k).step e.2)).sub (hfsite e.1)
  have hK (x) (y) : Measurable fun ω => K ω x y :=
    (X.liftProduct_measurable V hUmeas i (m+1) x y).sub
      (X.liftTailCopy_measurable g V hUmeas i m x y)
  have hdiff (x) : AEStronglyMeasurable (diff x) μ := by
    apply liftAtSite_aestronglyMeasurable
    intro a
    change AEStronglyMeasurable (fun ω => ∑ y, K ω a y * f ω y) μ
    exact Finset.univ.aestronglyMeasurable_fun_sum fun y _ =>
      (hK a y).aestronglyMeasurable.mul (hf y).aestronglyMeasurable
  have hpt (x) (ω : Ω) : ‖diff x ω‖ ≤ ∑ e, H.val x e * ‖df e ω‖ := by
    obtain ⟨B, hk, hB⟩ := exists_fields (V ω) k (f ω)
    let F : BackwardField U k := ⟨fun j => q j ω, B, hB⟩
    have hfull : X.liftProduct (V ω) i (m+1) *ᵥ f ω = B i := by
      rw [← hk]
      exact product_field (V ω) B hB i (m+1) le_rfl
    have htail :
        liftAtSite (X.liftTailCopy g (V ω) i m *ᵥ f ω) x =
          liftAtSite (B (i+1)) ((X.per i).blockOf (g i) (X.per (i+1)) x) := by
      ext τ
      change (X.liftTailCopy g (V ω) i m *ᵥ f ω) (x, τ) =
        B (i+1) ((X.per i).blockOf (g i) (X.per (i+1)) x, τ)
      rw [← hk]
      exact tail_field (V ω) g B hB i m le_rfl (x, τ)
    have hd (e) : F.grad k e = ‖df e ω‖ := by
      simp only [BackwardField.grad, F, hk, df, liftSpatialGrad]
    have herr := hHpt F x
    change ‖liftAtSite (B i) x -
      liftAtSite (B (i+1)) ((X.per i).blockOf (g i) (X.per (i+1)) x)‖ ≤
        ∑ e, H.val x e * F.grad k e at herr
    change ‖liftAtSite ((X.liftProduct (V ω) i (m+1) -
      X.liftTailCopy g (V ω) i m) *ᵥ f ω) x‖ ≤ _
    rw [Matrix.sub_mulVec, liftAtSite_sub, hfull, htail]
    simpa only [hd] using herr
  obtain ⟨hm, hb⟩ := Tools.schur_of_real_sums μ hp hr (by positivity : 0 ≤ r*t^2)
    H.val H.nonneg hrow hcol df diff hdf hdiff
    (fun x => Filter.Eventually.of_forall (hpt x))
  rw [show r * (r*t^2) = (r*t)^2 by ring, Real.sqrt_sq (mul_nonneg hr ht)] at hb
  exact ⟨hm, hb⟩

end SigmaModel
