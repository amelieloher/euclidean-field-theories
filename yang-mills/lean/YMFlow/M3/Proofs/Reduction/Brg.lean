module

public import YMFlow.M3.Proofs.Reduction.VId2
public import YMFlow.M3.Proofs.Reduction.Base

/-!
# l.reduction, helper: the functionals on one lattice as sums over `T3`

The summands of the cubic and ghost graphs (with a weight), of the first line of the functional and of (e.var) on one
lattice are the coefficients of the `T3`-valued summands of `VI` for the vertices `vOne`; with absolute convergence the
`tsum`s are the coefficients of the `T3` sums.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

namespace VI

/-- The difference of the centres of the two vertices of the cubic graph. -/
def cpos (i : FLab N) (l : Fin 5 → FLab N) : Dir → ℝ :=
  (1 / 3 : ℝ) • (midpt i.1 + midpt (l 0).1 + midpt (l 1).1) - (1 / 3 : ℝ) • (midpt (l 2).1 + midpt (l 3).1 + midpt (l 4).1)

/-- The summand of the cubic graph with the weight `ψ`. -/
def cubT (v : Lib.Ward.VD (FLab N) (GLab N)) (ψ : (Dir → ℝ) → ℝ) (G1 G2 G3 : FLab N → FLab N → Lib.Ward.T3)
    (p : Lib.Misc.Ix N × (Fin 5 → FLab N)) : Lib.Ward.T3 :=
  ψ (cpos (cellF p.1) p.2) • (v.S (cellF p.1) (p.2 0) (p.2 1) * v.S (p.2 2) (p.2 3) (p.2 4) *
    G1 (cellF p.1) (p.2 2) * G2 (p.2 0) (p.2 3) * G3 (p.2 1) (p.2 4))

/-- The summand of the ghost graph with the weight `ψ`. -/
def ghT (v : Lib.Ward.VD (FLab N) (GLab N)) (ψ : (Dir → ℝ) → ℝ) (N1 N2 : GLab N → FLab N → Lib.Ward.T3) (G : FLab N → FLab N → Lib.Ward.T3)
    (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N) : Lib.Ward.T3 :=
  ψ (midpt (cellF p.1).1 - midpt p.2.1.1) • (N1 p.2.2.1 p.2.2.2.1 * v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 *
    N2 p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 * G (cellF p.1) p.2.1)

/-- `ℱ^ψ` over `T3`. -/
def PsiT (v : Lib.Ward.VD (FLab N) (GLab N)) (ψ : (Dir → ℝ) → ℝ) (g : FLab N → FLab N → Lib.Ward.T3) (n : GLab N → FLab N → Lib.Ward.T3) : Lib.Ward.T3 :=
  (-(1 / 12 : ℝ)) • ∑' p, cubT v ψ g g g p + (1 / 2 : ℝ) • ∑' p, ghT v ψ n n g p

/-- `∂ℱ^ψ` over `T3`. -/
def PsiVT (v : Lib.Ward.VD (FLab N) (GLab N)) (ψ : (Dir → ℝ) → ℝ) (g dg : FLab N → FLab N → Lib.Ward.T3)
    (n dn : GLab N → FLab N → Lib.Ward.T3) : Lib.Ward.T3 :=
  (-(1 / 12 : ℝ)) • (∑' p, cubT v ψ dg g g p + ∑' p, cubT v ψ g dg g p + ∑' p, cubT v ψ g g dg p) +
    (1 / 2 : ℝ) • (∑' p, ghT v ψ dn n g p + ∑' p, ghT v ψ n dn g p + ∑' p, ghT v ψ n n dg p)

/-- The first line of the functional over `T3`. -/
def LT (v : Lib.Ward.VD (FLab N) (GLab N)) (g : FLab N → FLab N → Lib.Ward.T3) (n : GLab N → FLab N → Lib.Ward.T3) : Lib.Ward.T3 :=
  (1 / 2 : ℝ) • L1 v g + (1 / 8 : ℝ) • L2 v g g - (1 / 2 : ℝ) • L3 v n g

theorem cubT_one (v : Lib.Ward.VD (FLab N) (GLab N)) (G1 G2 G3 : FLab N → FLab N → Lib.Ward.T3) :
    ∑' p, cubT v (fun _ => 1) G1 G2 G3 p = Cub v G1 G2 G3 := by
  unfold Cub; exact tsum_congr fun p => one_smul _ _

theorem ghT_one (v : Lib.Ward.VD (FLab N) (GLab N)) (N1 N2 : GLab N → FLab N → Lib.Ward.T3) (G : FLab N → FLab N → Lib.Ward.T3) :
    ∑' p, ghT v (fun _ => 1) N1 N2 G p = Gh v N1 N2 G := by
  unfold Gh; exact tsum_congr fun p => one_smul _ _

theorem psiVT_one (v : Lib.Ward.VD (FLab N) (GLab N)) (g dg : FLab N → FLab N → Lib.Ward.T3) (n dn : GLab N → FLab N → Lib.Ward.T3) :
    PsiVT v (fun _ => 1) g dg n dn = dPsi v g dg n dn := by
  unfold PsiVT dPsi
  simp only [cubT_one, ghT_one]

variable (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N)

theorem cub_coef (ψ : (Dir → ℝ) → ℝ) (G1 G2 G3 : Fin 3 → FLab N → FLab N → ℝ) (m : Fin 3)
    (p : Lib.Misc.Ix N × (Fin 5 → FLab N)) :
    (oneLatticePhi W0 X).cubicSummand ψ G1 G2 G3 m p = cubT (vOne W0 W1 H X) ψ (Lib.Ward.tl G1) (Lib.Ward.tl G2) (Lib.Ward.tl G3) p m := by
  rw [cubT, Lib.Ward.T3.smul_apply]
  exact congrArg (_ * ·) (Lib.Ward.T3.coefProd_five _ _ _ _ _ m)

theorem gh_coef (ψ : (Dir → ℝ) → ℝ) (N1 N2 : Fin 3 → GLab N → FLab N → ℝ) (G : Fin 3 → FLab N → FLab N → ℝ)
    (m : Fin 3) (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N) :
    (oneLatticeG X).ghostSummand ψ N1 N2 G m p = ghT (vOne W0 W1 H X) ψ (Lib.Ward.tl N1) (Lib.Ward.tl N2) (Lib.Ward.tl G) p m := by
  rw [ghT, Lib.Ward.T3.smul_apply]
  exact congrArg (_ * ·) (Lib.Ward.T3.coefProd_five _ _ _ _ _ m)

/-- `ℱ^ψ` on one lattice. -/
theorem psi_eq (ψ : (Dir → ℝ) → ℝ) (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ))
    (h1 : Lib.Ward.Sm (cubT (vOne W0 W1 H X) ψ (Lib.Ward.tl G.labFF) (Lib.Ward.tl G.labFF) (Lib.Ward.tl G.labFF)))
    (h2 : Lib.Ward.Sm (ghT (vOne W0 W1 H X) ψ (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl G.labFF))) (m : Fin 3) :
    functionalPsi W0 X ψ G Nk m = PsiT (vOne W0 W1 H X) ψ (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) m := by
  simp only [functionalPsi, LoopPhi.functionalPsi, LoopPhi.cubicGraph, LoopGauge.ghostGraph, PsiT, Lib.Ward.T3.add_apply,
    Lib.Ward.T3.smul_apply, cub_coef W0 W1 H X, h1.coef]
  rw [show (oneLatticePhi W0 X).toLoopGauge = oneLatticeG X from rfl]
  simp only [gh_coef W0 W1 H X, h2.coef]

/-- `∂ℱ^ψ` on one lattice. -/
theorem psiVar_eq (ψ : (Dir → ℝ) → ℝ) (G dG : TKer N (Link ℤ) (Link ℤ)) (Nk dN : TKer N (Pt ℤ) (Link ℤ))
    (h1 : Lib.Ward.Sm (cubT (vOne W0 W1 H X) ψ (Lib.Ward.tl dG.labFF) (Lib.Ward.tl G.labFF) (Lib.Ward.tl G.labFF)))
    (h2 : Lib.Ward.Sm (cubT (vOne W0 W1 H X) ψ (Lib.Ward.tl G.labFF) (Lib.Ward.tl dG.labFF) (Lib.Ward.tl G.labFF)))
    (h3 : Lib.Ward.Sm (cubT (vOne W0 W1 H X) ψ (Lib.Ward.tl G.labFF) (Lib.Ward.tl G.labFF) (Lib.Ward.tl dG.labFF)))
    (h4 : Lib.Ward.Sm (ghT (vOne W0 W1 H X) ψ (Lib.Ward.tl dN.labGF) (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl G.labFF)))
    (h5 : Lib.Ward.Sm (ghT (vOne W0 W1 H X) ψ (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl dN.labGF) (Lib.Ward.tl G.labFF)))
    (h6 : Lib.Ward.Sm (ghT (vOne W0 W1 H X) ψ (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl dG.labFF))) (m : Fin 3) :
    functionalPsiVar W0 X ψ G Nk dG dN m =
      PsiVT (vOne W0 W1 H X) ψ (Lib.Ward.tl G.labFF) (Lib.Ward.tl dG.labFF) (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl dN.labGF) m := by
  simp only [functionalPsiVar, LoopPhi.functionalPsiVar, LoopPhi.cubicGraph, LoopGauge.ghostGraph, PsiVT,
    Lib.Ward.T3.add_apply, Lib.Ward.T3.smul_apply, cub_coef W0 W1 H X, h1.coef, h2.coef, h3.coef]
  rw [show (oneLatticePhi W0 X).toLoopGauge = oneLatticeG X from rfl]
  simp only [gh_coef W0 W1 H X, h4.coef, h5.coef, h6.coef]

/-- The first line of the functional on one lattice. -/
theorem local_eq (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ))
    (h1 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N => (vOne W0 W1 H X).W2 (cellF p.1) p.2 * Lib.Ward.tl G.labFF p.2 (cellF p.1))
    (h2 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 3 → FLab N) => (vOne W0 W1 H X).V4 (cellF p.1) (p.2 0) (p.2 1) (p.2 2) *
      Lib.Ward.tl G.labFF (cellF p.1) (p.2 0) * Lib.Ward.tl G.labFF (p.2 1) (p.2 2))
    (h3 : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N => Lib.Ward.tl Nk.labGF p.2.2.1 p.2.2.2 *
      (vOne W0 W1 H X).D2 (cellF p.1) p.2.1 p.2.2.2 p.2.2.1 * Lib.Ward.tl G.labFF (cellF p.1) p.2.1) (m : Fin 3) :
    functionalLocal W0 W1 H X G Nk m = LT (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) m := by
  simp only [functionalLocal, LoopSpace.functionalLocal, LT, L1, L2, L3, Lib.Ward.T3.sub_apply, Lib.Ward.T3.add_apply, Lib.Ward.T3.smul_apply]
  rw [← h1.coef, ← h2.coef, ← h3.coef]
  simp only [Lib.Ward.T3.coefProd_two, Lib.Ward.T3.coefProd_three]
  rfl

section Var

variable (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ))

/-- The inner sums of `Σ` and `𝒴` converge absolutely (the clauses `i1`-`i6` of `Hyp`). -/
structure Inner : Prop where
  i1 : ∀ i j, Lib.Ward.Sm fun p : FLab N × FLab N => (vOne W0 W1 H X).V4 i j p.1 p.2 * Lib.Ward.tl G.labFF p.1 p.2
  i2 : ∀ i j, Lib.Ward.Sm fun p : Fin 4 → FLab N => Lib.Ward.tl G.labFF (p 0) (p 1) * (vOne W0 W1 H X).S i (p 1) (p 2) *
    Lib.Ward.tl G.labFF (p 2) (p 3) * (vOne W0 W1 H X).S j (p 3) (p 0)
  i3 : ∀ i j, Lib.Ward.Sm fun p : GLab N × FLab N => Lib.Ward.tl Nk.labGF p.1 p.2 * (vOne W0 W1 H X).D2 i j p.2 p.1
  i4 : ∀ i j, Lib.Ward.Sm fun p : GLab N × FLab N × GLab N × FLab N => Lib.Ward.tl Nk.labGF p.1 p.2.1 *
    (vOne W0 W1 H X).D1 i p.2.1 p.2.2.1 * Lib.Ward.tl Nk.labGF p.2.2.1 p.2.2.2 * (vOne W0 W1 H X).D1 j p.2.2.2 p.1
  i5 : ∀ k φ, Lib.Ward.Sm fun pq : (FLab N × FLab N) × (GLab N × FLab N) => (vOne W0 W1 H X).D1 pq.1.1 k pq.2.1 *
    Lib.Ward.tl Nk.labGF pq.2.1 pq.2.2 * (vOne W0 W1 H X).D1 pq.1.2 pq.2.2 φ * Lib.Ward.tl G.labFF pq.1.1 pq.1.2
  i6 : ∀ k φ, Lib.Ward.Sm fun p : FLab N × FLab N => (vOne W0 W1 H X).D2 p.1 p.2 k φ * Lib.Ward.tl G.labFF p.1 p.2

/-- The inner sums from `WardAbsConv`. -/
theorem inner_of (h : WardAbsConv (oneLattice W0 W1 H X) G.labFF Nk.labGF) : Inner W0 W1 H X G Nk where
  i1 i j := Lib.Ward.Sm.of_abs fun m => ((h m).2.1 i j).1.congr fun p => by rw [Lib.Ward.T3.coefProd_two]; rfl
  i2 i j := Lib.Ward.Sm.of_abs fun m => ((h m).2.1 i j).2.1.congr fun p => by rw [Lib.Ward.T3.coefProd_four]; rfl
  i3 i j := Lib.Ward.Sm.of_abs fun m => ((h m).2.1 i j).2.2.1.congr fun p => by rw [Lib.Ward.T3.coefProd_two]; rfl
  i4 i j := Lib.Ward.Sm.of_abs fun m => ((h m).2.1 i j).2.2.2.congr fun p => by rw [Lib.Ward.T3.coefProd_four]; rfl
  i5 k φ := Lib.Ward.Sm.of_abs fun m => ((h m).2.2.1 k φ).1.congr fun p => by rw [Lib.Ward.T3.coefProd_four]; rfl
  i6 k φ := Lib.Ward.Sm.of_abs fun m => ((h m).2.2.1 k φ).2.congr fun p => by rw [Lib.Ward.T3.coefProd_two]; rfl

variable {W0 W1 H X G Nk}

theorem cutSigma_eq (h : Inner W0 W1 H X G Nk) (i j : FLab N) (m : Fin 3) :
    (oneLattice W0 W1 H X).cutSigma G.labFF Nk.labGF i j m = Sig (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) i j m := by
  simp only [LoopSpace.cutSigma, Sig, Lib.Ward.T3.sub_apply, Lib.Ward.T3.add_apply, Lib.Ward.T3.smul_apply]
  rw [← (h.i1 i j).coef, ← (h.i2 i j).coef, ← (h.i3 i j).coef, ← (h.i4 i j).coef]
  simp only [Lib.Ward.T3.coefProd_two, Lib.Ward.T3.coefProd_four]
  rfl

theorem cutY_eq (h : Inner W0 W1 H X G Nk) (k : FLab N) (φ : GLab N) (m : Fin 3) :
    (oneLattice W0 W1 H X).cutY G.labFF Nk.labGF k φ m = Y (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) k φ m := by
  have hs : Lib.Ward.Sm fun p : FLab N × FLab N => (∑' q : GLab N × FLab N, (vOne W0 W1 H X).D1 p.1 k q.1 *
      Lib.Ward.tl Nk.labGF q.1 q.2 * (vOne W0 W1 H X).D1 p.2 q.2 φ * Lib.Ward.tl G.labFF p.1 p.2) -
      (1 / 2 : ℝ) • ((vOne W0 W1 H X).D2 p.1 p.2 k φ * Lib.Ward.tl G.labFF p.1 p.2) :=
    (h.i5 k φ).iter.sub ((h.i6 k φ).smul _)
  rw [Y, ← hs.coef]
  refine tsum_congr fun p => ?_
  rw [Lib.Ward.T3.sub_apply, ← ((h.i5 k φ).fst p).coef, Lib.Ward.T3.smul_apply, Lib.Ward.T3.coefProd_two]
  simp only [Lib.Ward.T3.coefProd_four]
  rfl

/-- (e.var) on one lattice. -/
theorem var_eq (h : Inner W0 W1 H X G Nk) (dG : TKer N (Link ℤ) (Link ℤ)) (dN : TKer N (Pt ℤ) (Link ℤ))
    (hA : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N => Sig (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) (cellF p.1) p.2 *
      Lib.Ward.tl dG.labFF p.2 (cellF p.1))
    (hB : Lib.Ward.Sm fun p : LieIdx N × FLab N => Lib.Ward.tl dN.labGF (0, p.1) p.2 * Y (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) p.2 (0, p.1))
    (m : Fin 3) :
    functionalVar W0 W1 H X G Nk dG dN m =
      FV (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl dG.labFF) (Lib.Ward.tl Nk.labGF) (Lib.Ward.tl dN.labGF) m := by
  simp only [functionalVar, LoopSpace.functionalVar, FV, Lib.Ward.T3.add_apply, Lib.Ward.T3.smul_apply]
  rw [← hA.coef, ← hB.coef]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) (tsum_congr fun p => ?_)) (tsum_congr fun p => ?_)
  · rw [Lib.Ward.T3.coefProd_two]
    exact congrArg (fun x : Lib.Ward.T3 => (x * _) m) (Lib.Ward.T3.ext fun m' => cutSigma_eq h _ _ m')
  · rw [Lib.Ward.T3.coefProd_two]
    exact congrArg (fun x : Lib.Ward.T3 => (_ * x) m) (Lib.Ward.T3.ext fun m' => cutY_eq h _ _ m')

/-- The traces of (e.var) converge absolutely over `T3`. -/
theorem sm_of_varAbs (h : Inner W0 W1 H X G Nk) {dG : TKer N (Link ℤ) (Link ℤ)} {dN : TKer N (Pt ℤ) (Link ℤ)}
    (hv : FunctionalVarAbsConv (oneLattice W0 W1 H X) G.labFF Nk.labGF dG.labFF dN.labGF) :
    (Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N => Sig (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) (cellF p.1) p.2 *
      Lib.Ward.tl dG.labFF p.2 (cellF p.1)) ∧
    (Lib.Ward.Sm fun p : LieIdx N × FLab N => Lib.Ward.tl dN.labGF (0, p.1) p.2 * Y (vOne W0 W1 H X) (Lib.Ward.tl G.labFF) (Lib.Ward.tl Nk.labGF) p.2 (0, p.1)) := by
  refine ⟨Lib.Ward.Sm.of_abs fun m => (hv m).1.congr fun p => ?_, Lib.Ward.Sm.of_abs fun m => (hv m).2.congr fun p => ?_⟩
  · rw [Lib.Ward.T3.coefProd_two]
    exact congrArg abs (congrArg (fun x : Lib.Ward.T3 => (x * _) m) (Lib.Ward.T3.ext fun m' => cutSigma_eq h _ _ m'))
  · rw [Lib.Ward.T3.coefProd_two]
    exact congrArg abs (congrArg (fun x : Lib.Ward.T3 => (_ * x) m) (Lib.Ward.T3.ext fun m' => cutY_eq h _ _ m'))

end Var

end VI

end YMFlow.M3.Proofs.Reduction
