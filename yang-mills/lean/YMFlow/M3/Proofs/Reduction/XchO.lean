module

public import YMFlow.M3.Proofs.Reduction.Xch

/-!
# l.reduction, helper: the exchanges of the cell label on one lattice

The five exchanges used for (e.var): the quartic vertex with two lines (`x_quart`), the cubic graph (`x_cub`),
`𝒟_{ij}` with a line and a ghost line (`x_dv2`), the ghost graph with the cell moved to either gauge label
(`x_gh1`, `x_gh2`). The vertices are covariant (`CvOk`), the lines are covariant (`C2`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {A B : Type} {X : Lie N}

theorem C2.swap {dA : SiteData A} {dB : SiteData B} {f : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} (h : Lib.Ward.C2 X dA dB f) :
    Lib.Ward.C2 X dB dA fun b a => f a b := fun u s s' r r' => (h u s' s r' r).trans (Lib.Ward.tw_comm _ _ _ _ _ _ _)

theorem shL_neg (u : Pt ℤ) (s : Link ℤ) : linkSites.shift (-u) (linkSites.shift u s) = s := by
  show (s.1 + u + -u, s.2) = s
  rw [add_neg_cancel_right]

theorem shP_neg (u : Pt ℤ) (s : Pt ℤ) : ptSites.shift (-u) (ptSites.shift u s) = s := by
  show s + u + -u = s
  rw [add_neg_cancel_right]

theorem bijL (u : Pt ℤ) : Function.Bijective (linkSites.shift u) :=
  ⟨Function.LeftInverse.injective (shL_neg u), fun s => ⟨linkSites.shift (-u) s, by
    show (s.1 + -u + u, s.2) = s; rw [neg_add_cancel_right]⟩⟩

theorem bijP (u : Pt ℤ) : Function.Bijective (ptSites.shift u) :=
  ⟨Function.LeftInverse.injective (shP_neg u), fun s => ⟨ptSites.shift (-u) s, by
    show s + -u + u = s; rw [neg_add_cancel_right]⟩⟩

/-- The exchange of the second and third colour. -/
def sw23E (I : Type) : I × I × I × I ≃ I × I × I × I where
  toFun x := (x.1, x.2.2.1, x.2.1, x.2.2.2)
  invFun x := (x.1, x.2.2.1, x.2.1, x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The colours of the ghost graph: from `(c, φ, j, k, φ', l)` to `(c, k, φ', j, φ, l)`. -/
def gh1E (I : Type) : I × I × I × I × I × I ≃ I × I × I × I × I × I where
  toFun x := (x.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.1, x.2.1, x.2.2.2.2.2)
  invFun y := (y.1, y.2.2.2.2.1, y.2.2.2.1, y.2.1, y.2.2.1, y.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The colours of the ghost graph: from `(c, φ', j, φ, k, l)` to `(c, k, φ', j, φ, l)`. -/
def gh2E (I : Type) : I × I × I × I × I × I ≃ I × I × I × I × I × I where
  toFun x := (x.1, x.2.2.2.2.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2)
  invFun y := (y.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.1, y.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl


section

variable {v : Lib.Ward.VD (FLab N) (GLab N)} (hv : Lib.Ward.CvOk X linkSites ptSites v)
include hv

/-- **The quartic vertex: the cell from the first to the third label.** -/
theorem x_quart {g dg : FLab N → FLab N → Lib.Ward.T3} (hg : Lib.Ward.C2 X linkSites linkSites g) (hd : Lib.Ward.C2 X linkSites linkSites dg)
    (s1 : ∀ p, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N) => v.V4 p x.2.1 x.1 x.2.2 * g p x.2.1 * dg x.1 x.2.2)
    (s2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N) => v.V4 x.1 x.2.1 q x.2.2 * g x.1 x.2.1 * dg q x.2.2) :
    ∑ c, ∑' x : FLab N × (FLab N × FLab N), v.V4 (cellF c) x.2.1 x.1 x.2.2 * g (cellF c) x.2.1 * dg x.1 x.2.2 =
      ∑ c, ∑' x : FLab N × (FLab N × FLab N), v.V4 x.1 x.2.1 (cellF c) x.2.2 * g x.1 x.2.1 * dg (cellF c) x.2.2 :=
  xch Lib.Ward.cell_one Lib.Ward.cell_one shL_neg shL_neg (lab2E _ _ _) (fun u s => (linkSites.shift u s.1, linkSites.shift u s.2))
    (fun u => bij_prod2 (bijL u) (bijL u)) (fun p q r => v.V4 p r.1 q r.2 * g p r.1 * dg q r.2) s1 s2
    fun u s s' σ => (Fintype.sum_equiv (sw23E _) _ _ fun _ => rfl).trans
      ((inv_dumbP X u hv.V4 hg hd s σ.1 s' σ.2).trans (Fintype.sum_equiv (sw23E _) _ _ fun _ => rfl).symm)

/-- **`𝒟_{ij}` with a line and a ghost line: the cell from the field label to the gauge label.** -/
theorem x_dv2 {g : FLab N → FLab N → Lib.Ward.T3} {dn : GLab N → FLab N → Lib.Ward.T3} (hg : Lib.Ward.C2 X linkSites linkSites g)
    (hd : Lib.Ward.C2 X ptSites linkSites dn)
    (s1 : ∀ p, Lib.Ward.Sm fun x : GLab N × (FLab N × FLab N) => dn x.1 x.2.2 * v.D2 p x.2.1 x.2.2 x.1 * g p x.2.1)
    (s2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N) => dn q x.2.2 * v.D2 x.1 x.2.1 x.2.2 q * g x.1 x.2.1) :
    ∑ c, ∑' x : GLab N × (FLab N × FLab N), dn x.1 x.2.2 * v.D2 (cellF c) x.2.1 x.2.2 x.1 * g (cellF c) x.2.1 =
      ∑ d : LieIdx N, ∑' x : FLab N × (FLab N × FLab N), dn (0, d) x.2.2 * v.D2 x.1 x.2.1 x.2.2 (0, d) *
        g x.1 x.2.1 :=
  xch Lib.Ward.cell_one Lib.Ward.gcell_one shL_neg shP_neg (lab2E _ _ _) (fun u s => (linkSites.shift u s.1, linkSites.shift u s.2))
    (fun u => bij_prod2 (bijL u) (bijL u)) (fun p q r => dn q r.2 * v.D2 p r.1 r.2 q * g p r.1) s1 s2
    fun u s s' σ => (Fintype.sum_equiv (sw23E _) _ _ fun _ => by simp only [lab2E_symm, sw23E, Equiv.coe_fn_mk]; ring).trans
      ((inv_dumbP X u hv.D2.sw34 hg hd s σ.1 s' σ.2).trans (Fintype.sum_equiv (sw23E _) _ _ fun _ => by simp only [lab2E_symm, sw23E, Equiv.coe_fn_mk]; ring).symm)

/-- **The cubic graph: the cell from the first to the second label of the first vertex.** -/
theorem x_cub {g dg : FLab N → FLab N → Lib.Ward.T3} (hg : Lib.Ward.C2 X linkSites linkSites g) (hd : Lib.Ward.C2 X linkSites linkSites dg)
    (s1 : ∀ p, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N × FLab N × FLab N) => v.S p x.1 x.2.1 *
      v.S x.2.2.1 x.2.2.2.1 x.2.2.2.2 * g p x.2.2.1 * dg x.1 x.2.2.2.1 * g x.2.1 x.2.2.2.2)
    (s2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N × FLab N × FLab N) => v.S x.1 q x.2.1 *
      v.S x.2.2.1 x.2.2.2.1 x.2.2.2.2 * g x.1 x.2.2.1 * dg q x.2.2.2.1 * g x.2.1 x.2.2.2.2) :
    ∑ c, ∑' x : FLab N × (FLab N × FLab N × FLab N × FLab N), v.S (cellF c) x.1 x.2.1 *
        v.S x.2.2.1 x.2.2.2.1 x.2.2.2.2 * g (cellF c) x.2.2.1 * dg x.1 x.2.2.2.1 * g x.2.1 x.2.2.2.2 =
      ∑ c, ∑' x : FLab N × (FLab N × FLab N × FLab N × FLab N), v.S x.1 (cellF c) x.2.1 *
        v.S x.2.2.1 x.2.2.2.1 x.2.2.2.2 * g x.1 x.2.2.1 * dg (cellF c) x.2.2.2.1 * g x.2.1 x.2.2.2.2 :=
  xch Lib.Ward.cell_one Lib.Ward.cell_one shL_neg shL_neg (lab4E _ _ _ _ _)
    (fun u s => (linkSites.shift u s.1, linkSites.shift u s.2.1, linkSites.shift u s.2.2.1, linkSites.shift u s.2.2.2))
    (fun u => bij_prod4 (bijL u) (bijL u) (bijL u) (bijL u))
    (fun p q r => v.S p q r.1 * v.S r.2.1 r.2.2.1 r.2.2.2 * g p r.2.1 * dg q r.2.2.1 * g r.1 r.2.2.2) s1 s2
    fun u s s' σ => inv_thetaP X u hv.S hv.S hg hd hg s s' σ.1 σ.2.1 σ.2.2.1 σ.2.2.2

/-- **The ghost graph: the cell from the field label to the gauge label of the first ghost line.** -/
theorem x_gh1 {g : FLab N → FLab N → Lib.Ward.T3} {n1 n2 : GLab N → FLab N → Lib.Ward.T3} (hg : Lib.Ward.C2 X linkSites linkSites g)
    (h1 : Lib.Ward.C2 X ptSites linkSites n1) (h2 : Lib.Ward.C2 X ptSites linkSites n2)
    (s1 : ∀ p, Lib.Ward.Sm fun x : GLab N × (FLab N × FLab N × GLab N × FLab N) => n1 x.1 x.2.2.1 *
      v.D1 p x.2.2.1 x.2.2.2.1 * n2 x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.1 * g p x.2.1)
    (s2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N × GLab N × FLab N) => n1 q x.2.2.1 *
      v.D1 x.1 x.2.2.1 x.2.2.2.1 * n2 x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 q * g x.1 x.2.1) :
    ∑ c, ∑' x : GLab N × (FLab N × FLab N × GLab N × FLab N), n1 x.1 x.2.2.1 *
        v.D1 (cellF c) x.2.2.1 x.2.2.2.1 * n2 x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.1 * g (cellF c) x.2.1 =
      ∑ d : LieIdx N, ∑' x : FLab N × (FLab N × FLab N × GLab N × FLab N), n1 (0, d) x.2.2.1 *
        v.D1 x.1 x.2.2.1 x.2.2.2.1 * n2 x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 (0, d) * g x.1 x.2.1 :=
  xch Lib.Ward.cell_one Lib.Ward.gcell_one shL_neg shP_neg (lab4E _ _ _ _ _)
    (fun u s => (linkSites.shift u s.1, linkSites.shift u s.2.1, ptSites.shift u s.2.2.1, linkSites.shift u s.2.2.2))
    (fun u => bij_prod4 (bijL u) (bijL u) (bijP u) (bijL u))
    (fun p q r => n1 q r.2.1 * v.D1 p r.2.1 r.2.2.1 * n2 r.2.2.1 r.2.2.2 * v.D1 r.1 r.2.2.2 q * g p r.1) s1 s2
    fun u s s' σ => (Fintype.sum_equiv (gh1E _) _ _ fun _ => by simp only [lab4E_symm, gh1E, Equiv.coe_fn_mk]; ring).trans
      ((inv_thetaP X u hv.D1 hv.D1.sw23 hg (C2.swap h1) h2 s σ.2.1 σ.2.2.1 σ.1 s' σ.2.2.2).trans
        (Fintype.sum_equiv (gh1E _) _ _ fun _ => by simp only [lab4E_symm, gh1E, Equiv.coe_fn_mk]; ring).symm)

/-- **The ghost graph: the cell from the field label to the gauge label of the second ghost line.** -/
theorem x_gh2 {g : FLab N → FLab N → Lib.Ward.T3} {n1 n2 : GLab N → FLab N → Lib.Ward.T3} (hg : Lib.Ward.C2 X linkSites linkSites g)
    (h1 : Lib.Ward.C2 X ptSites linkSites n1) (h2 : Lib.Ward.C2 X ptSites linkSites n2)
    (s1 : ∀ p, Lib.Ward.Sm fun x : GLab N × (FLab N × GLab N × FLab N × FLab N) => n1 x.2.2.1 x.2.2.2.1 *
      v.D1 p x.2.2.2.1 x.1 * n2 x.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.2.2.1 * g p x.2.1)
    (s2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × GLab N × FLab N × FLab N) => n1 x.2.2.1 x.2.2.2.1 *
      v.D1 x.1 x.2.2.2.1 q * n2 q x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.2.2.1 * g x.1 x.2.1) :
    ∑ c, ∑' x : GLab N × (FLab N × GLab N × FLab N × FLab N), n1 x.2.2.1 x.2.2.2.1 *
        v.D1 (cellF c) x.2.2.2.1 x.1 * n2 x.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.2.2.1 * g (cellF c) x.2.1 =
      ∑ d : LieIdx N, ∑' x : FLab N × (FLab N × GLab N × FLab N × FLab N), n1 x.2.2.1 x.2.2.2.1 *
        v.D1 x.1 x.2.2.2.1 (0, d) * n2 (0, d) x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.2.2.1 * g x.1 x.2.1 :=
  xch Lib.Ward.cell_one Lib.Ward.gcell_one shL_neg shP_neg (lab4E _ _ _ _ _)
    (fun u s => (linkSites.shift u s.1, ptSites.shift u s.2.1, linkSites.shift u s.2.2.1, linkSites.shift u s.2.2.2))
    (fun u => bij_prod4 (bijL u) (bijP u) (bijL u) (bijL u))
    (fun p q r => n1 r.2.1 r.2.2.1 * v.D1 p r.2.2.1 q * n2 q r.2.2.2 * v.D1 r.1 r.2.2.2 r.2.1 * g p r.1) s1 s2
    fun u s s' σ => (Fintype.sum_equiv (gh2E _) _ _ fun _ => by simp only [lab4E_symm, gh2E, Equiv.coe_fn_mk]; ring).trans
      ((inv_thetaP X u hv.D1 hv.D1.sw23 hg (C2.swap h1) h2 s σ.2.2.1 s' σ.1 σ.2.1 σ.2.2.2).trans
        (Fintype.sum_equiv (gh2E _) _ _ fun _ => by simp only [lab4E_symm, gh2E, Equiv.coe_fn_mk]; ring).symm)

end

end YMFlow.M3.Proofs.Reduction
