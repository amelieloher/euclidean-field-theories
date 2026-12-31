module

public import YMFlow.M3.Proofs.Reduction.XchO
public import YMFlow.M3.Proofs.Reduction.Eng

/-!
# l.reduction, helper: the sums of (e.var) and of the variation of the functional, over `T3`

For a bundle of vertices `v` and lines `g`, `n` (the pair) and `dg`, `dn` (the variation): the first line of the
functional varied (`dL`), the second line varied with the weight one (`dPsi`) and (e.var) (`FV`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

theorem Sm.of_slices {C T : Type} [Finite C] {f : C × T → Lib.Ward.T3} (h : ∀ c, Lib.Ward.Sm fun t => f (c, t)) : Lib.Ward.Sm f :=
  (summable_prod_of_nonneg (fun _ => Lib.Ward.n3_nonneg _)).2 ⟨h, Summable.of_finite⟩

theorem tsum_cell {C T : Type} [Fintype C] {f : C × T → Lib.Ward.T3} (h : Lib.Ward.Sm f) : ∑' p, f p = ∑ c, ∑' t, f (c, t) := by
  rw [h.tsum_prod, tsum_fintype]

theorem Sm.congr' {ι : Type} {f g : ι → Lib.Ward.T3} (h : Lib.Ward.Sm f) (e : ∀ i, f i = g i) : Lib.Ward.Sm g := by
  rwa [show f = g from funext e] at h

/-- `Sm` through an equivalence. -/
theorem Sm.equiv {ι κ : Type} (e : κ ≃ ι) {f : ι → Lib.Ward.T3} {g : κ → Lib.Ward.T3} (h : Lib.Ward.Sm f) (he : ∀ k, g k = f (e k)) : Lib.Ward.Sm g :=
  (Sm.congr' (h.comp_inj e.injective)) fun k => (he k).symm

namespace VI

variable (v : Lib.Ward.VD (FLab N) (GLab N)) (g dg : FLab N → FLab N → Lib.Ward.T3) (n dn : GLab N → FLab N → Lib.Ward.T3)

/-- `Σ Tr(𝒲''δ𝒢)`. -/
def L1 : Lib.Ward.T3 := ∑' p : Lib.Misc.Ix N × FLab N, v.W2 (cellF p.1) p.2 * dg p.2 (cellF p.1)

/-- `Σ Φ''''_{ijkl}𝒢₁_{ij}𝒢₂_{kl}`, `i` in the cell. -/
def L2 (G1 G2 : FLab N → FLab N → Lib.Ward.T3) : Lib.Ward.T3 :=
  ∑' p : Lib.Misc.Ix N × (Fin 3 → FLab N), v.V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) * G1 (cellF p.1) (p.2 0) * G2 (p.2 1) (p.2 2)

/-- `Σ 𝒩₁(φ,k)𝒟_{ij}(k,φ)𝒢₁_{ij}`, `i` in the cell. -/
def L3 (N1 : GLab N → FLab N → Lib.Ward.T3) (G1 : FLab N → FLab N → Lib.Ward.T3) : Lib.Ward.T3 :=
  ∑' p : Lib.Misc.Ix N × FLab N × GLab N × FLab N, N1 p.2.2.1 p.2.2.2 * v.D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 *
    G1 (cellF p.1) p.2.1

/-- The cubic graph with the weight one. -/
def Cub (G1 G2 G3 : FLab N → FLab N → Lib.Ward.T3) : Lib.Ward.T3 :=
  ∑' p : Lib.Misc.Ix N × (Fin 5 → FLab N), v.S (cellF p.1) (p.2 0) (p.2 1) * v.S (p.2 2) (p.2 3) (p.2 4) *
    G1 (cellF p.1) (p.2 2) * G2 (p.2 0) (p.2 3) * G3 (p.2 1) (p.2 4)

/-- The ghost graph with the weight one. -/
def Gh (N1 N2 : GLab N → FLab N → Lib.Ward.T3) (G : FLab N → FLab N → Lib.Ward.T3) : Lib.Ward.T3 :=
  ∑' p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N, N1 p.2.2.1 p.2.2.2.1 *
    v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * N2 p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 *
    G (cellF p.1) p.2.1

/-- `Σ_{ij}` over `T3`. -/
def Sig (i j : FLab N) : Lib.Ward.T3 :=
  v.W2 i j + (1 / 2 : ℝ) • ∑' p : FLab N × FLab N, v.V4 i j p.1 p.2 * g p.1 p.2 -
    (1 / 2 : ℝ) • ∑' p : Fin 4 → FLab N, g (p 0) (p 1) * v.S i (p 1) (p 2) * g (p 2) (p 3) * v.S j (p 3) (p 0) -
    ∑' p : GLab N × FLab N, n p.1 p.2 * v.D2 i j p.2 p.1 +
    ∑' p : GLab N × FLab N × GLab N × FLab N, n p.1 p.2.1 * v.D1 i p.2.1 p.2.2.1 * n p.2.2.1 p.2.2.2 *
      v.D1 j p.2.2.2 p.1

/-- `𝒴` over `T3`. -/
def Y (k : FLab N) (φ : GLab N) : Lib.Ward.T3 :=
  ∑' p : FLab N × FLab N, ((∑' q : GLab N × FLab N, v.D1 p.1 k q.1 * n q.1 q.2 * v.D1 p.2 q.2 φ * g p.1 p.2) -
    (1 / 2 : ℝ) • (v.D2 p.1 p.2 k φ * g p.1 p.2))

/-- (e.var) over `T3`. -/
def FV : Lib.Ward.T3 :=
  (1 / 2 : ℝ) • ∑' p : Lib.Misc.Ix N × FLab N, Sig v g n (cellF p.1) p.2 * dg p.2 (cellF p.1) +
    ∑' p : LieIdx N × FLab N, dn (0, p.1) p.2 * Y v g n p.2 (0, p.1)

/-- The variation of the first line of the functional. -/
def dL : Lib.Ward.T3 :=
  (1 / 2 : ℝ) • L1 v dg + (1 / 8 : ℝ) • (L2 v dg g + L2 v g dg) - (1 / 2 : ℝ) • (L3 v dn g + L3 v n dg)

/-- The variation of the second line of the functional with the weight one. -/
def dPsi : Lib.Ward.T3 :=
  (-(1 / 12 : ℝ)) • (Cub v dg g g + Cub v g dg g + Cub v g g dg) +
    (1 / 2 : ℝ) • (Gh v dn n g + Gh v n dn g + Gh v n n dg)

/-- The hypotheses of (V): symmetries, covariance and absolute convergence. -/
structure Hyp (X : Lie N) : Prop where
  cv : Lib.Ward.CvOk X linkSites ptSites v
  S1 : ∀ i a b, v.S i a b = v.S a i b
  S2 : ∀ i a b, v.S i a b = v.S i b a
  Vsw : ∀ i j a b, v.V4 i j a b = v.V4 a b i j
  gs : ∀ i j, g i j = g j i
  dgs : ∀ i j, dg i j = dg j i
  hg : Lib.Ward.C2 X linkSites linkSites g
  hdg : Lib.Ward.C2 X linkSites linkSites dg
  hn : Lib.Ward.C2 X ptSites linkSites n
  hdn : Lib.Ward.C2 X ptSites linkSites dn
  i1 : ∀ i j, Lib.Ward.Sm fun p : FLab N × FLab N => v.V4 i j p.1 p.2 * g p.1 p.2
  i2 : ∀ i j, Lib.Ward.Sm fun p : Fin 4 → FLab N => g (p 0) (p 1) * v.S i (p 1) (p 2) * g (p 2) (p 3) * v.S j (p 3) (p 0)
  i3 : ∀ i j, Lib.Ward.Sm fun p : GLab N × FLab N => n p.1 p.2 * v.D2 i j p.2 p.1
  i4 : ∀ i j, Lib.Ward.Sm fun p : GLab N × FLab N × GLab N × FLab N => n p.1 p.2.1 * v.D1 i p.2.1 p.2.2.1 *
    n p.2.2.1 p.2.2.2 * v.D1 j p.2.2.2 p.1
  i5 : ∀ k φ, Lib.Ward.Sm fun pq : (FLab N × FLab N) × (GLab N × FLab N) => v.D1 pq.1.1 k pq.2.1 * n pq.2.1 pq.2.2 *
    v.D1 pq.1.2 pq.2.2 φ * g pq.1.1 pq.1.2
  i6 : ∀ k φ, Lib.Ward.Sm fun p : FLab N × FLab N => v.D2 p.1 p.2 k φ * g p.1 p.2
  hW : ∀ c : Lib.Misc.Ix N, Lib.Ward.Sm fun j : FLab N => v.W2 (cellF c) j * dg j (cellF c)
  hq1 : ∀ p, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N) => v.V4 p x.2.1 x.1 x.2.2 * g p x.2.1 * dg x.1 x.2.2
  hq2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N) => v.V4 x.1 x.2.1 q x.2.2 * g x.1 x.2.1 * dg q x.2.2
  hq3 : ∀ p, Lib.Ward.Sm fun t : Fin 3 → FLab N => v.V4 p (t 0) (t 1) (t 2) * dg p (t 0) * g (t 1) (t 2)
  hd1 : ∀ p, Lib.Ward.Sm fun x : GLab N × (FLab N × FLab N) => dn x.1 x.2.2 * v.D2 p x.2.1 x.2.2 x.1 * g p x.2.1
  hd2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N) => dn q x.2.2 * v.D2 x.1 x.2.1 x.2.2 q * g x.1 x.2.1
  hd3 : ∀ p, Lib.Ward.Sm fun x : FLab N × GLab N × FLab N => n x.2.1 x.2.2 * v.D2 p x.1 x.2.2 x.2.1 * dg p x.1
  hc1 : ∀ p, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N × FLab N × FLab N) => v.S p x.1 x.2.1 *
    v.S x.2.2.1 x.2.2.2.1 x.2.2.2.2 * g p x.2.2.1 * dg x.1 x.2.2.2.1 * g x.2.1 x.2.2.2.2
  hc2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N × FLab N × FLab N) => v.S x.1 q x.2.1 *
    v.S x.2.2.1 x.2.2.2.1 x.2.2.2.2 * g x.1 x.2.2.1 * dg q x.2.2.2.1 * g x.2.1 x.2.2.2.2
  hc3 : ∀ p, Lib.Ward.Sm fun l : Fin 5 → FLab N => v.S p (l 0) (l 1) * v.S (l 2) (l 3) (l 4) * dg p (l 2) * g (l 0) (l 3) *
    g (l 1) (l 4)
  hg1 : ∀ p, Lib.Ward.Sm fun x : GLab N × (FLab N × FLab N × GLab N × FLab N) => dn x.1 x.2.2.1 *
    v.D1 p x.2.2.1 x.2.2.2.1 * n x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.1 * g p x.2.1
  hg2 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × FLab N × GLab N × FLab N) => dn q x.2.2.1 *
    v.D1 x.1 x.2.2.1 x.2.2.2.1 * n x.2.2.2.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 q * g x.1 x.2.1
  hg3 : ∀ p, Lib.Ward.Sm fun x : GLab N × (FLab N × GLab N × FLab N × FLab N) => n x.2.2.1 x.2.2.2.1 *
    v.D1 p x.2.2.2.1 x.1 * dn x.1 x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.2.2.1 * g p x.2.1
  hg4 : ∀ q, Lib.Ward.Sm fun x : FLab N × (FLab N × GLab N × FLab N × FLab N) => n x.2.2.1 x.2.2.2.1 *
    v.D1 x.1 x.2.2.2.1 q * dn q x.2.2.2.2 * v.D1 x.2.1 x.2.2.2.2 x.2.2.1 * g x.1 x.2.1
  hg5 : ∀ p, Lib.Ward.Sm fun x : FLab N × GLab N × FLab N × GLab N × FLab N => n x.2.1 x.2.2.1 *
    v.D1 p x.2.2.1 x.2.2.2.1 * n x.2.2.2.1 x.2.2.2.2 * v.D1 x.1 x.2.2.2.2 x.2.1 * dg p x.1

end VI

end YMFlow.M3.Proofs.Reduction
