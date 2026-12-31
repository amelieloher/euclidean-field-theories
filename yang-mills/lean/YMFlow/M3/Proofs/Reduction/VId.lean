module

public import YMFlow.M3.Proofs.Reduction.VDef

/-!
# l.reduction, helper: (V), the variation of the functional is (e.var)

`dL + dPsi = FV` for a variation with the symmetries of a pair and the absolute convergence of all sums: the terms
of `Tr(Σδ𝒢)` and `Tr(δ𝒩𝒴)` are the terms of the varied functional, after the exchange of the cell label
(`x_quart`, `x_dv2`, `x_cub`, `x_gh1`, `x_gh2`) and the symmetry of the vertices and lines.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

theorem tsum_cell_equiv {C T U : Type} [Fintype C] {f : C × T → Lib.Ward.T3} (hf : Lib.Ward.Sm f) (e : U ≃ T) :
    ∑' p, f p = ∑ c, ∑' u, f (c, e u) := by
  rw [tsum_cell hf]; exact Finset.sum_congr rfl fun c _ => (e.tsum_eq fun t => f (c, t)).symm

theorem tsum_cell2_equiv {C A P U : Type} [Fintype C] {f : (C × A) × P → Lib.Ward.T3} (hf : Lib.Ward.Sm f) (e : U ≃ A × P) :
    ∑' x, f x = ∑ c, ∑' u, f ((c, (e u).1), (e u).2) := by
  rw [← (Equiv.prodAssoc C A P).symm.tsum_eq f]
  exact tsum_cell_equiv (hf.comp_inj (Equiv.prodAssoc C A P).symm.injective) e

namespace VI

section Eqv

variable (F G C : Type)

/-- `(j,(a,b)) ↦ (a,j,b)`. -/
def q1E : F × (F × F) ≃ (Fin 3 → F) where
  toFun x := ![x.2.1, x.1, x.2.2]
  invFun t := (t 1, (t 0, t 2))
  left_inv _ := rfl
  right_inv t := by funext i; fin_cases i <;> rfl

/-- `(j,(a,b)) ↦ (b,j,a)`. -/
def q2E : F × (F × F) ≃ (Fin 3 → F) where
  toFun x := ![x.2.2, x.1, x.2.1]
  invFun t := (t 1, (t 2, t 0))
  left_inv _ := rfl
  right_inv t := by funext i; fin_cases i <;> rfl

/-- `((c,j),(a,b)) ↦ (c,(j,a,b))`. -/
def e3E : (C × F) × (F × F) ≃ C × (Fin 3 → F) where
  toFun x := (x.1.1, ![x.1.2, x.2.1, x.2.2])
  invFun p := ((p.1, p.2 0), (p.2 1, p.2 2))
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl

/-- `((c,j),p) ↦ (c,(p₁,p₂,j,p₀,p₃))`. -/
def e5E : (C × F) × (Fin 4 → F) ≃ C × (Fin 5 → F) where
  toFun x := (x.1.1, ![x.2 1, x.2 2, x.1.2, x.2 0, x.2 3])
  invFun p := ((p.1, p.2 2), ![p.2 3, p.2 0, p.2 1, p.2 4])
  left_inv x := by
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl

/-- The labels of the cubic graph as in `x_cub`. -/
def c1E : F × (F × F × F × F) ≃ (Fin 5 → F) where
  toFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]
  invFun l := (l 0, l 1, l 2, l 3, l 4)
  left_inv _ := rfl
  right_inv l := by funext i; fin_cases i <;> rfl

/-- The labels of the cubic graph with the second vertex reordered. -/
def c2E : F × (F × F × F × F) ≃ (Fin 5 → F) where
  toFun x := ![x.1, x.2.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2]
  invFun l := (l 0, l 1, l 3, l 2, l 4)
  left_inv _ := rfl
  right_inv l := by funext i; fin_cases i <;> rfl

/-- `(l₀,l₁,l₂,l₃,l₄) ↦ (l₁,l₀,l₂,l₄,l₃)`. -/
def c3E : (Fin 5 → F) ≃ (Fin 5 → F) where
  toFun l := ![l 1, l 0, l 2, l 4, l 3]
  invFun l := ![l 1, l 0, l 2, l 4, l 3]
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv l := by funext i; fin_cases i <;> rfl

/-- `(j,φ,k) ↦ (φ,(j,k))`. -/
def d1E : F × G × F ≃ G × (F × F) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, y.1, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(p₁,(p₂,k)) ↦ (k,(p₁,p₂))`. -/
def d2E : F × (F × F) ≃ F × (F × F) where
  toFun x := (x.2.2, (x.1, x.2.1))
  invFun y := (y.2.1, (y.2.2, y.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The labels of the ghost graph as in `x_gh1`. -/
def g1E : F × G × F × G × F ≃ G × (F × F × G × F) where
  toFun x := (x.2.1, (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
  invFun y := (y.2.1, y.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The labels of the ghost graph as in `x_gh2`. -/
def g2E : F × G × F × G × F ≃ G × (F × G × F × F) where
  toFun x := (x.2.2.2.1, (x.1, x.2.1, x.2.2.1, x.2.2.2.2))
  invFun y := (y.2.1, y.2.2.1, y.2.2.2.1, y.1, y.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The labels of `Tr(δ𝒩𝒴)` as in `x_gh1`. -/
def r1E : F × (F × F × G × F) ≃ F × ((F × F) × (G × F)) where
  toFun x := (x.2.2.1, ((x.1, x.2.1), (x.2.2.2.1, x.2.2.2.2)))
  invFun y := (y.2.1.1, y.2.1.2, y.1, y.2.2.1, y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The labels of `Tr(δ𝒩𝒴)` as in `x_gh2`. -/
def r2E : F × (F × G × F × F) ≃ F × ((F × F) × (G × F)) where
  toFun x := (x.2.2.2.2, ((x.2.1, x.1), (x.2.2.1, x.2.2.2.1)))
  invFun y := (y.2.1.2, y.2.1.1, y.2.2.1, y.2.2.2, y.1)
  left_inv _ := rfl
  right_inv _ := rfl

end Eqv

variable {v : Lib.Ward.VD (FLab N) (GLab N)} {g dg : FLab N → FLab N → Lib.Ward.T3} {n dn : GLab N → FLab N → Lib.Ward.T3} {X : Lie N}

section Parts

variable (h : Hyp v g dg n dn X)
include h

/-- The sums with the variation next to the cell. -/
theorem sm_L2a : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) =>
    v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * dg (cellF p.1) (p.2 0) * g (p.2 1) (p.2 2) :=
  Sm.of_slices fun c => h.hq3 (cellF c)

theorem sm_L2b : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) =>
    v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * g (cellF p.1) (p.2 0) * dg (p.2 1) (p.2 2) :=
  Sm.of_slices fun c => (Sm.equiv (h := (h.hq1 (cellF c)))) (q1E _).symm fun _ => rfl

/-- **E1, E2**: both quartic sums are `Q₁`. -/
theorem E2 : L2 v g dg = L2 v dg g := by
  unfold L2
  rw [tsum_cell_equiv (sm_L2b h) (q1E _), tsum_cell_equiv (sm_L2a h) (q2E _)]
  refine (x_quart h.cv h.hg h.hdg h.hq1 h.hq2).trans (Finset.sum_congr rfl fun c _ => tsum_congr fun x => ?_)
  show _ = v.V4 (cellF c) x.2.2 x.1 x.2.1 * dg (cellF c) x.2.2 * g x.1 x.2.1
  rw [h.Vsw]; ring

theorem sm_Q1 : Lib.Ward.Sm fun x : (Lib.Misc.Ix N × FLab N) × (FLab N × FLab N) =>
    v.V4 (cellF x.1.1) x.1.2 x.2.1 x.2.2 * g x.2.1 x.2.2 * dg x.1.2 (cellF x.1.1) :=
  (Sm.equiv (h := (sm_L2a h))) (e3E _ _) fun x => by
    show _ = v.V4 (cellF x.1.1) x.1.2 x.2.1 x.2.2 * dg (cellF x.1.1) x.1.2 * g x.2.1 x.2.2
    rw [h.dgs]; ring

theorem E1 : ∑' x : (Lib.Misc.Ix N × FLab N) × (FLab N × FLab N),
    v.V4 (cellF x.1.1) x.1.2 x.2.1 x.2.2 * g x.2.1 x.2.2 * dg x.1.2 (cellF x.1.1) = L2 v dg g := by
  unfold L2
  rw [← (e3E _ _).tsum_eq]
  refine tsum_congr fun x => ?_
  show _ = v.V4 (cellF x.1.1) x.1.2 x.2.1 x.2.2 * dg (cellF x.1.1) x.1.2 * g x.2.1 x.2.2
  rw [h.dgs]; ring

/-- **E3**. -/
theorem sm_L3b : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N =>
    n p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * dg (cellF p.1) p.2.1 :=
  Sm.of_slices fun c => h.hd3 (cellF c)

theorem sm_Q3 : Lib.Ward.Sm fun x : (Lib.Misc.Ix N × FLab N) × (GLab N × FLab N) =>
    n x.2.1 x.2.2 * v.D2 (cellF x.1.1) x.1.2 x.2.2 x.2.1 * dg x.1.2 (cellF x.1.1) :=
  (Sm.equiv (h := (sm_L3b h))) (Equiv.prodAssoc _ _ _) fun x => by
    show _ = n x.2.1 x.2.2 * v.D2 (cellF x.1.1) x.1.2 x.2.2 x.2.1 * dg (cellF x.1.1) x.1.2
    rw [h.dgs]

theorem E3 : ∑' x : (Lib.Misc.Ix N × FLab N) × (GLab N × FLab N),
    n x.2.1 x.2.2 * v.D2 (cellF x.1.1) x.1.2 x.2.2 x.2.1 * dg x.1.2 (cellF x.1.1) = L3 v n dg := by
  unfold L3
  rw [← (Equiv.prodAssoc (Lib.Misc.Ix N) (FLab N) (GLab N × FLab N)).tsum_eq]
  refine tsum_congr fun x => ?_
  show _ = n x.2.1 x.2.2 * v.D2 (cellF x.1.1) x.1.2 x.2.2 x.2.1 * dg (cellF x.1.1) x.1.2
  rw [h.dgs]

/-- **E4**. -/
theorem sm_R2 : Lib.Ward.Sm fun x : (LieIdx N × FLab N) × (FLab N × FLab N) =>
    dn (0, x.1.1) x.1.2 * (v.D2 x.2.1 x.2.2 x.1.2 (0, x.1.1) * g x.2.1 x.2.2) := by
  have s2 : Lib.Ward.Sm fun x : LieIdx N × (FLab N × (FLab N × FLab N)) =>
      dn (0, x.1) x.2.1 * (v.D2 x.2.2.1 x.2.2.2 x.2.1 (0, x.1) * g x.2.2.1 x.2.2.2) :=
    Sm.of_slices fun d => (Sm.equiv (h := (h.hd2 (0, d)))) (d2E _).symm fun x => by
      dsimp only [d2E, Equiv.coe_fn_symm_mk]; ring
  exact (Sm.equiv (h := s2)) (Equiv.prodAssoc _ _ _) fun _ => rfl

theorem E4 : L3 v dn g = ∑' x : (LieIdx N × FLab N) × (FLab N × FLab N),
    dn (0, x.1.1) x.1.2 * (v.D2 x.2.1 x.2.2 x.1.2 (0, x.1.1) * g x.2.1 x.2.2) := by
  unfold L3
  have s1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N =>
      dn p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * g (cellF p.1) p.2.1 :=
    Sm.of_slices fun c => (Sm.equiv (h := (h.hd1 (cellF c)))) (d1E _ _) fun _ => rfl
  rw [tsum_cell_equiv s1 (d1E _ _).symm, tsum_cell2_equiv (sm_R2 h) (d2E _)]
  refine (x_dv2 h.cv h.hg h.hdn h.hd1 h.hd2).trans (Finset.sum_congr rfl fun d _ => tsum_congr fun x => ?_)
  dsimp only [d2E, Equiv.coe_fn_mk]
  ring

/-- **E5**. -/
theorem sm_C1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 5 → FLab N) => v.S (cellF p.1) (p.2 0) (p.2 1) *
    v.S (p.2 2) (p.2 3) (p.2 4) * dg (cellF p.1) (p.2 2) * g (p.2 0) (p.2 3) * g (p.2 1) (p.2 4) :=
  Sm.of_slices fun c => h.hc3 (cellF c)

theorem sm_C2 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 5 → FLab N) => v.S (cellF p.1) (p.2 0) (p.2 1) *
    v.S (p.2 2) (p.2 3) (p.2 4) * g (cellF p.1) (p.2 2) * dg (p.2 0) (p.2 3) * g (p.2 1) (p.2 4) :=
  Sm.of_slices fun c => (Sm.equiv (h := (h.hc1 (cellF c)))) (c1E _).symm fun _ => rfl

theorem sm_Q2 : Lib.Ward.Sm fun x : (Lib.Misc.Ix N × FLab N) × (Fin 4 → FLab N) => g (x.2 0) (x.2 1) * v.S (cellF x.1.1) (x.2 1) (x.2 2) *
    g (x.2 2) (x.2 3) * v.S x.1.2 (x.2 3) (x.2 0) * dg x.1.2 (cellF x.1.1) :=
  (Sm.equiv (h := (sm_C1 h))) (e5E _ _) fun x => by
    show _ = v.S (cellF x.1.1) (x.2 1) (x.2 2) * v.S x.1.2 (x.2 0) (x.2 3) * dg (cellF x.1.1) x.1.2 *
      g (x.2 1) (x.2 0) * g (x.2 2) (x.2 3)
    rw [h.dgs, h.gs (x.2 1), h.S2 x.1.2]; ring

theorem E5 : ∑' x : (Lib.Misc.Ix N × FLab N) × (Fin 4 → FLab N), g (x.2 0) (x.2 1) * v.S (cellF x.1.1) (x.2 1) (x.2 2) *
    g (x.2 2) (x.2 3) * v.S x.1.2 (x.2 3) (x.2 0) * dg x.1.2 (cellF x.1.1) = Cub v dg g g := by
  unfold Cub
  rw [← (e5E _ _).tsum_eq]
  refine tsum_congr fun x => ?_
  show _ = v.S (cellF x.1.1) (x.2 1) (x.2 2) * v.S x.1.2 (x.2 0) (x.2 3) * dg (cellF x.1.1) x.1.2 *
    g (x.2 1) (x.2 0) * g (x.2 2) (x.2 3)
  rw [h.dgs, h.gs (x.2 1), h.S2 x.1.2]; ring

/-- **E6**. -/
theorem E6 : Cub v g dg g = Cub v dg g g := by
  unfold Cub
  rw [tsum_cell_equiv (sm_C2 h) (c1E _), tsum_cell_equiv (sm_C1 h) (c2E _)]
  refine (x_cub h.cv h.hg h.hdg h.hc1 h.hc2).trans (Finset.sum_congr rfl fun c _ => tsum_congr fun x => ?_)
  show _ = v.S (cellF c) x.1 x.2.1 * v.S x.2.2.2.1 x.2.2.1 x.2.2.2.2 * dg (cellF c) x.2.2.2.1 * g x.1 x.2.2.1 *
    g x.2.1 x.2.2.2.2
  rw [h.S1 x.1, h.S1 x.2.2.2.1]; ring

/-- **E7**. -/
theorem E7 : Cub v g g dg = Cub v g dg g := by
  unfold Cub
  rw [← ((Equiv.refl (Lib.Misc.Ix N)).prodCongr (c3E (FLab N))).tsum_eq]
  refine tsum_congr fun p => ?_
  show v.S (cellF p.1) (p.2 1) (p.2 0) * v.S (p.2 2) (p.2 4) (p.2 3) * g (cellF p.1) (p.2 2) *
    g (p.2 1) (p.2 4) * dg (p.2 0) (p.2 3) = _
  rw [h.S2 (cellF p.1) (p.2 1), h.S2 (p.2 2) (p.2 4)]; ring

/-- **E8**. -/
theorem sm_G5 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N => n p.2.2.1 p.2.2.2.1 *
    v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * n p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 *
    dg (cellF p.1) p.2.1 :=
  Sm.of_slices fun c => h.hg5 (cellF c)

theorem sm_Q4 : Lib.Ward.Sm fun x : (Lib.Misc.Ix N × FLab N) × (GLab N × FLab N × GLab N × FLab N) => n x.2.1 x.2.2.1 *
    v.D1 (cellF x.1.1) x.2.2.1 x.2.2.2.1 * n x.2.2.2.1 x.2.2.2.2 * v.D1 x.1.2 x.2.2.2.2 x.2.1 *
    dg x.1.2 (cellF x.1.1) :=
  (Sm.equiv (h := (sm_G5 h))) (Equiv.prodAssoc _ _ _) fun x => by
    rw [h.dgs]; rfl

theorem E8 : ∑' x : (Lib.Misc.Ix N × FLab N) × (GLab N × FLab N × GLab N × FLab N), n x.2.1 x.2.2.1 *
    v.D1 (cellF x.1.1) x.2.2.1 x.2.2.2.1 * n x.2.2.2.1 x.2.2.2.2 * v.D1 x.1.2 x.2.2.2.2 x.2.1 *
    dg x.1.2 (cellF x.1.1) = Gh v n n dg := by
  unfold Gh
  rw [← (Equiv.prodAssoc (Lib.Misc.Ix N) (FLab N) (GLab N × FLab N × GLab N × FLab N)).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [h.dgs]; rfl

/-- **E9, E10**: both ghost sums with the variation of `𝒩` are `R₁`. -/
theorem sm_R1 : Lib.Ward.Sm fun x : (LieIdx N × FLab N) × ((FLab N × FLab N) × (GLab N × FLab N)) =>
    dn (0, x.1.1) x.1.2 * (v.D1 x.2.1.1 x.1.2 x.2.2.1 * n x.2.2.1 x.2.2.2 * v.D1 x.2.1.2 x.2.2.2 (0, x.1.1) *
      g x.2.1.1 x.2.1.2) := by
  have s2 : Lib.Ward.Sm fun x : LieIdx N × (FLab N × ((FLab N × FLab N) × (GLab N × FLab N))) =>
      dn (0, x.1) x.2.1 * (v.D1 x.2.2.1.1 x.2.1 x.2.2.2.1 * n x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.2.1.2 x.2.2.2.2 (0, x.1) *
        g x.2.2.1.1 x.2.2.1.2) :=
    Sm.of_slices fun d => (Sm.equiv (h := (h.hg2 (0, d)))) (r1E _ _).symm fun x => by
      dsimp only [r1E, Equiv.coe_fn_symm_mk]; ring
  exact (Sm.equiv (h := s2)) (Equiv.prodAssoc _ _ _) fun _ => rfl

theorem E9 : Gh v dn n g = ∑' x : (LieIdx N × FLab N) × ((FLab N × FLab N) × (GLab N × FLab N)),
    dn (0, x.1.1) x.1.2 * (v.D1 x.2.1.1 x.1.2 x.2.2.1 * n x.2.2.1 x.2.2.2 * v.D1 x.2.1.2 x.2.2.2 (0, x.1.1) *
      g x.2.1.1 x.2.1.2) := by
  unfold Gh
  have s1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N => dn p.2.2.1 p.2.2.2.1 *
      v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * n p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 *
      g (cellF p.1) p.2.1 :=
    Sm.of_slices fun c => (Sm.equiv (h := (h.hg1 (cellF c)))) (g1E _ _) fun _ => rfl
  rw [tsum_cell_equiv s1 (g1E _ _).symm, tsum_cell2_equiv (sm_R1 h) (r1E _ _)]
  refine (x_gh1 h.cv h.hg h.hdn h.hn h.hg1 h.hg2).trans (Finset.sum_congr rfl fun d _ => tsum_congr fun x => ?_)
  dsimp only [r1E, Equiv.coe_fn_mk]
  ring

theorem E10 : Gh v n dn g = ∑' x : (LieIdx N × FLab N) × ((FLab N × FLab N) × (GLab N × FLab N)),
    dn (0, x.1.1) x.1.2 * (v.D1 x.2.1.1 x.1.2 x.2.2.1 * n x.2.2.1 x.2.2.2 * v.D1 x.2.1.2 x.2.2.2 (0, x.1.1) *
      g x.2.1.1 x.2.1.2) := by
  unfold Gh
  have s1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N => n p.2.2.1 p.2.2.2.1 *
      v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * dn p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 *
      g (cellF p.1) p.2.1 :=
    Sm.of_slices fun c => (Sm.equiv (h := (h.hg3 (cellF c)))) (g2E _ _) fun _ => rfl
  rw [tsum_cell_equiv s1 (g2E _ _).symm, tsum_cell2_equiv (sm_R1 h) (r2E _ _)]
  refine (x_gh2 h.cv h.hg h.hn h.hdn h.hg3 h.hg4).trans (Finset.sum_congr rfl fun d _ => tsum_congr fun x => ?_)
  dsimp only [r2E, Equiv.coe_fn_mk]
  rw [h.gs x.2.1]; ring

end Parts

end VI

end YMFlow.M3.Proofs.Reduction
