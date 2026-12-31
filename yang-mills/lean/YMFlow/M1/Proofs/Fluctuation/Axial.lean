module

public import YMFlow.M1.Proofs.Fluctuation.Gauge
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor20

/-!
# The axial gauge: every field is gauge equivalent to one vanishing on the tree (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem lamA_corner (b : ℕ) (A : Field ℤ ℝ) (y : Pt ℤ) : Lib.Taylor.lamA b A (coarseZ b y) = 0 := by
  have h : Lib.Misc.modP b (coarseZ b y) = 0 := by
    funext l; simp [Lib.Misc.modP, coarseZ]
  unfold Lib.Taylor.lamA Lib.Taylor.pathSum
  rw [h]
  simp

namespace KData

variable {K : Kern} (G : Lib.Misc.KData K)
include G

/-- (M): `stepInf` is at most the energy of every square summable field. -/
theorem stepInf_le (p : BlockParams) (hb : 1 ≤ p.b) (hg : TbGrad p) (B : Field ℤ ℝ) (hB : Memℓ2 B)
    (A : Field ℤ ℝ) (hA : Memℓ2 A) : stepInf p K B ≤ stepEnergy p K B A := by
  refine (YMFlow.M1.Fluctuation.KData.le_energy_of_trunc G) p hb B hB A hA fun s => ?_
  set A' := Lib.Misc.truncF s A
  set φ : Pt ℤ →₀ ℝ := -Lib.Taylor.lamF hb A'
  have hE := (YMFlow.M1.Fluctuation.KData.energy_add_grad G) p B ⇑A' (Lib.Poly.memℓ2_finsupp A') φ
  have hT : p.Tb (grad ⇑φ) = 0 := by
    rw [hg]
    funext e
    simp only [grad, φ, Finsupp.coe_neg, Pi.neg_apply, Lib.Taylor.lamF_apply, lamA_corner, neg_zero, sub_self,
      Pi.zero_apply]
  rw [hT, sub_zero] at hE
  have hfree : FreeL2 p.b (⇑A' + grad ⇑φ) := by
    refine ⟨Lib.Misc.memℓ2_add (Lib.Poly.memℓ2_finsupp A') (memℓ2_grad φ), fun e he => ?_⟩
    have h1 := Lib.Taylor.grad_lamA_tree hb (⇑A') he
    have h2 : grad (⇑φ) e = - grad (Lib.Taylor.lamA p.b ⇑A') e := by
      simp only [grad, φ, Finsupp.coe_neg, Pi.neg_apply, Lib.Taylor.lamF_apply]; ring
    rw [Pi.add_apply, h2, h1]; ring
  have := (YMFlow.M1.Fluctuation.KData.stepInf_le_free G) p B _ hfree
  rw [hE] at this
  unfold stepEnergy
  exact this

end KData

end YMFlow.M1.Fluctuation
