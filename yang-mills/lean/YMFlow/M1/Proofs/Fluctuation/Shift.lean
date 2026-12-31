module

public import YMFlow.M1.Proofs.Fluctuation.Fields
import YMFlow.Lib.Graphs.Graphs07
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Torus.Torus13

/-!
# `K'` is translation invariant (helper of Fluctuation)

`stepInf(B(· + v)) = stepInf(B)`: the fine field is shifted by `bv`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem sh_sub (w : Pt ℤ) (X Y : Field ℤ ℝ) : Lib.Torus.sh w (X - Y) = Lib.Torus.sh w X - Lib.Torus.sh w Y := rfl

namespace KData

variable {K : Kern} (G : Lib.Misc.KData K)
include G

theorem stepInf_sh_le (hK : K.TransInv) (p : BlockParams) (hb : 1 ≤ p.b) (hg : TbGrad p)
    (v : Pt ℤ) (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    stepInf p K (Lib.Torus.sh v B) ≤ stepInf p K B := by
  refine (YMFlow.M1.Fluctuation.KData.le_stepInf G) p hb B hB fun A _ => ?_
  have h := (YMFlow.M1.Fluctuation.KData.stepInf_le G) p hb hg (Lib.Torus.sh v B) (Lib.Graphs.memℓ2_sh v hB) (Lib.Torus.sh (coarseZ p.b v) ⇑A)
    (Lib.Graphs.memℓ2_sh _ (Lib.Poly.memℓ2_finsupp A))
  unfold stepEnergy at h ⊢
  rwa [Lib.Torus.pair_sh hK, Lib.Torus.Tb_sh, ← sh_sub, Lib.Torus.l2sq_sh] at h

theorem stepInf_sh (hK : K.TransInv) (p : BlockParams) (hb : 1 ≤ p.b) (hg : TbGrad p)
    (v : Pt ℤ) (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    stepInf p K (Lib.Torus.sh v B) = stepInf p K B := by
  refine le_antisymm ((YMFlow.M1.Fluctuation.KData.stepInf_sh_le G) hK p hb hg v B hB) ?_
  have := (YMFlow.M1.Fluctuation.KData.stepInf_sh_le G) hK p hb hg (-v) (Lib.Torus.sh v B) (Lib.Graphs.memℓ2_sh v hB)
  rwa [Lib.Torus.sh_sh, neg_add_cancel, Lib.Torus.sh_zero] at this

end KData

theorem memℓ2_unit' (f : Link ℤ) : Memℓ2 (unitField f) := by
  have : unitField f = ⇑(Finsupp.single f (1 : ℝ)) := by rw [Finsupp.single_eq_pi_single]; rfl
  rw [this]; exact Lib.Poly.memℓ2_finsupp _

theorem prime_transInv {K : Kern} (G : Lib.Misc.KData K) (hK : K.TransInv) (p : BlockParams) (hb : 1 ≤ p.b)
    (hg : TbGrad p) : (K.prime p).TransInv := by
  intro v f f'
  have h2 : ∀ g : Link ℤ, stepInf p K (unitField (g.1 + v, g.2)) = stepInf p K (unitField g) :=
    fun g => by rw [← (YMFlow.M1.Fluctuation.KData.stepInf_sh G) hK p hb hg v _ (memℓ2_unit' _), Lib.Torus.sh_unit]
  have h1 : stepInf p K (unitField (f.1 + v, f.2) + unitField (f'.1 + v, f'.2)) =
      stepInf p K (unitField f + unitField f') := by
    rw [← (YMFlow.M1.Fluctuation.KData.stepInf_sh G) hK p hb hg v _ (Lib.Misc.memℓ2_add (memℓ2_unit' _) (memℓ2_unit' _))]
    congr 1
    funext e
    have a1 := congrFun (Lib.Torus.sh_unit v f) e
    have a2 := congrFun (Lib.Torus.sh_unit v f') e
    simp only [Lib.Torus.sh, Pi.add_apply] at a1 a2 ⊢
    rw [a1, a2]
  simp only [Kern.prime]
  rw [h1, h2, h2]

theorem prime_symm (p : BlockParams) (K : Kern) : (K.prime p).IsSymm := by
  intro f f'
  simp only [Kern.prime]
  rw [add_comm (unitField f)]
  ring

end YMFlow.M1.Fluctuation
