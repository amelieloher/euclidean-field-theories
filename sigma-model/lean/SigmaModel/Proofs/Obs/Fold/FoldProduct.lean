module

public import SigmaModel.Statements.Obs.Grid
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Folding commutes with kernel products (L782, L1011). -/

public section

namespace SigmaModel

private theorem sum_by_fibres {Y Y' : Type*} (p : Y → Y') {f : Y → ℝ}
    (hf : Summable f) :
    (∑' y : Y', ∑' z : {z // p z = y}, f z) = ∑' z, f z := by
  let e := Equiv.sigmaFiberEquiv p
  exact (e.summable_iff.mpr hf).tsum_sigma.symm.trans (e.tsum_eq f)

private def fibreTranslate {Γ Z Z' : Type*} [AddGroup Γ] [AddAction Γ Z]
    (p : Z → Z') (hp : ∀ (γ : Γ) z, p (γ +ᵥ z) = p z) (γ : Γ) (z : Z') :
    {v // p v = z} ≃ {v // p v = z} where
  toFun v := ⟨γ +ᵥ v.val, (hp γ v.val).trans v.property⟩
  invFun v := ⟨-γ +ᵥ v.val, (hp (-γ) v.val).trans v.property⟩
  left_inv v := Subtype.ext (neg_vadd_vadd γ v.val)
  right_inv v := Subtype.ext (vadd_neg_vadd γ v.val)

private theorem foldProductAux : FoldProduct.Stmt := by
  intro Γ X Y Z X' Y' Z' _ _ _ _ liftX liftY projY projZ A B hY horbY horbZ hB habs _ _
  funext x z
  let W := {v : Z // projZ v = z}
  have hsum : Summable (Function.uncurry fun (y : Y) (v : W) => A (liftX x) y * B y v) :=
    ((habs (liftX x)).comp_injective
      (i := fun p : Y × W => (p.1, p.2.val))
      (fun p q h => Prod.ext (congrArg (fun v : Y × Z => v.1) h)
        (Subtype.ext (congrArg (fun v : Y × Z => v.2) h)))).of_norm
  have hconst (y : Y) :
      (∑' v : W, B y v) = ∑' v : W, B (liftY (projY y)) v := by
    obtain ⟨γ, hγ⟩ := (horbY _ _).mp (hY (projY y))
    let e := fibreTranslate projZ (fun γ v => ((horbZ _ _).mpr ⟨γ, rfl⟩).symm) γ z
    rw [← e.tsum_eq (fun v : W => B y v)]
    exact tsum_congr fun v => by
      change B y (γ +ᵥ v.val) = _
      exact (congrArg (fun u => B u (γ +ᵥ v.val)) hγ).symm.trans (hB γ _ _)
  have hs : Summable (fun y : Y => A (liftX x) y * ∑' v : W, B y v) := by
    simpa only [Function.uncurry, tsum_mul_left] using hsum.prod
  calc
    foldKernel liftX projZ (kerMul A B) x z =
        ∑' y : Y, ∑' v : W, A (liftX x) y * B y v := hsum.tsum_comm
    _ = ∑' y : Y, A (liftX x) y * ∑' v : W, B y v := by simp only [tsum_mul_left]
    _ = ∑' y' : Y', ∑' y : {y // projY y = y'},
        A (liftX x) y * ∑' v : W, B y v := (sum_by_fibres projY hs).symm
    _ = kerMul (foldKernel liftX projY A) (foldKernel liftY projZ B) x z := by
      apply tsum_congr
      intro y'
      change (∑' y : {y // projY y = y'}, A (liftX x) y * (∑' v : W, B y v)) =
        (∑' y : {y // projY y = y'}, A (liftX x) y) * (∑' v : W, B (liftY y') v)
      rw [← tsum_mul_right]
      exact tsum_congr fun y => congrArg (A (liftX x) y * ·) (by rw [hconst y, y.property])

theorem FoldProduct.proof : FoldProduct.Stmt := foldProductAux

end SigmaModel
