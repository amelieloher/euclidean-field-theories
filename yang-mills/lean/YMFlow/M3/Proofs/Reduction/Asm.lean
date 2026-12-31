module

public import YMFlow.M3.Proofs.Reduction.VId2

/-!
# l.reduction, helper: the algebra of the reduction over `T3`

With (V) for `δ = (a - c, b - d)` and the linearity of the sums:
`∂L[ġ,ṅ] + ∂Ψ¹[a,b] - ∂Ψ¹[c,d] = ∂L[ġ - δ𝒢, ṅ - δ𝒩] + fV(δ)` (`asm`), and `fV` is additive (`fv_add`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

namespace VI

variable {v : Lib.Ward.VD (FLab N) (GLab N)} {g a c gd : FLab N → FLab N → Lib.Ward.T3} {n b d nd : GLab N → FLab N → Lib.Ward.T3} {X : Lie N}

/-- The six sums of `∂Ψ¹[dg,dn]` converge absolutely. -/
structure PsiSm (v : Lib.Ward.VD (FLab N) (GLab N)) (g dg : FLab N → FLab N → Lib.Ward.T3) (n dn : GLab N → FLab N → Lib.Ward.T3) : Prop where
  c1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 5 → FLab N) => v.S (cellF p.1) (p.2 0) (p.2 1) * v.S (p.2 2) (p.2 3) (p.2 4) *
    dg (cellF p.1) (p.2 2) * g (p.2 0) (p.2 3) * g (p.2 1) (p.2 4)
  c2 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 5 → FLab N) => v.S (cellF p.1) (p.2 0) (p.2 1) * v.S (p.2 2) (p.2 3) (p.2 4) *
    g (cellF p.1) (p.2 2) * dg (p.2 0) (p.2 3) * g (p.2 1) (p.2 4)
  c3 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 5 → FLab N) => v.S (cellF p.1) (p.2 0) (p.2 1) * v.S (p.2 2) (p.2 3) (p.2 4) *
    g (cellF p.1) (p.2 2) * g (p.2 0) (p.2 3) * dg (p.2 1) (p.2 4)
  g1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N => dn p.2.2.1 p.2.2.2.1 *
    v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * n p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 * g (cellF p.1) p.2.1
  g2 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N => n p.2.2.1 p.2.2.2.1 *
    v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * dn p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 * g (cellF p.1) p.2.1
  g3 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N => n p.2.2.1 p.2.2.2.1 *
    v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * n p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 * dg (cellF p.1) p.2.1

/-- The five sums of `∂L[dg,dn]` converge absolutely. -/
structure LSm (v : Lib.Ward.VD (FLab N) (GLab N)) (g dg : FLab N → FLab N → Lib.Ward.T3) (n dn : GLab N → FLab N → Lib.Ward.T3) : Prop where
  l1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N => v.W2 (cellF p.1) p.2 * dg p.2 (cellF p.1)
  l2 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) => v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * dg (cellF p.1) (p.2 0) *
    g (p.2 1) (p.2 2)
  l3 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) => v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * g (cellF p.1) (p.2 0) *
    dg (p.2 1) (p.2 2)
  l4 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N => dn p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 *
    g (cellF p.1) p.2.1
  l5 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N => n p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 *
    dg (cellF p.1) p.2.1

theorem lSm_of (h : Hyp v g gd n nd X) : LSm v g gd n nd where
  l1 := Sm.of_slices h.hW
  l2 := sm_L2a h
  l3 := sm_L2b h
  l4 := Sm.of_slices fun c => (Sm.equiv (h := (h.hd1 (cellF c)))) (d1E _ _) fun _ => rfl
  l5 := sm_L3b h

theorem dPsi_sub (h1 : PsiSm v g a n b) (h2 : PsiSm v g c n d) :
    dPsi v g (fun i j => a i j - c i j) n (fun φ j => b φ j - d φ j) = dPsi v g a n b - dPsi v g c n d := by
  unfold dPsi Cub Gh
  simp only [mul_sub, sub_mul]
  rw [h1.c1.summable.tsum_sub h2.c1.summable, h1.c2.summable.tsum_sub h2.c2.summable,
    h1.c3.summable.tsum_sub h2.c3.summable, h1.g1.summable.tsum_sub h2.g1.summable,
    h1.g2.summable.tsum_sub h2.g2.summable, h1.g3.summable.tsum_sub h2.g3.summable]
  module

theorem dL_sub (h1 : LSm v g a n b) (h2 : LSm v g c n d) :
    dL v g (fun i j => a i j - c i j) n (fun φ j => b φ j - d φ j) = dL v g a n b - dL v g c n d := by
  unfold dL L1 L2 L3
  simp only [mul_sub, sub_mul]
  rw [h1.l1.summable.tsum_sub h2.l1.summable, h1.l2.summable.tsum_sub h2.l2.summable,
    h1.l3.summable.tsum_sub h2.l3.summable, h1.l4.summable.tsum_sub h2.l4.summable,
    h1.l5.summable.tsum_sub h2.l5.summable]
  module

/-- **The reduction over `T3`.** -/
theorem asm (h : Hyp v g (fun i j => a i j - c i j) n (fun φ j => b φ j - d φ j) X) (hL : LSm v g gd n nd)
    (h1 : PsiSm v g a n b) (h2 : PsiSm v g c n d) :
    dL v g gd n nd + dPsi v g a n b - dPsi v g c n d =
      dL v g (fun i j => gd i j - (a i j - c i j)) n (fun φ j => nd φ j - (b φ j - d φ j)) +
        FV v g (fun i j => a i j - c i j) n (fun φ j => b φ j - d φ j) := by
  rw [dL_sub hL (lSm_of h), ← vid h, dPsi_sub h1 h2]
  abel

/-- `fV` is additive. -/
theorem fv_add {p q : FLab N → FLab N → Lib.Ward.T3} {r s : GLab N → FLab N → Lib.Ward.T3}
    (h1 : Lib.Ward.Sm fun x : Lib.Misc.Ix N × FLab N => Sig v g n (cellF x.1) x.2 * p x.2 (cellF x.1))
    (h2 : Lib.Ward.Sm fun x : Lib.Misc.Ix N × FLab N => Sig v g n (cellF x.1) x.2 * q x.2 (cellF x.1))
    (h3 : Lib.Ward.Sm fun x : LieIdx N × FLab N => r (0, x.1) x.2 * Y v g n x.2 (0, x.1))
    (h4 : Lib.Ward.Sm fun x : LieIdx N × FLab N => s (0, x.1) x.2 * Y v g n x.2 (0, x.1)) :
    FV v g (fun i j => p i j + q i j) n (fun φ j => r φ j + s φ j) = FV v g p n r + FV v g q n s := by
  unfold FV
  simp only [mul_add, add_mul]
  rw [h1.summable.tsum_add h2.summable, h3.summable.tsum_add h4.summable]
  module

end VI

end YMFlow.M3.Proofs.Reduction
