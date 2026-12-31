module

public import YMFlow.M3.Proofs.Planes.VSym
public import YMFlow.M3.Statements.Common

/-!
# l.planes, helper: `Σ^{[0]}` and `𝒴^{[0]}` are invariant under the permutations of the axes

At the order `0` a `coefProd` is the product of the coefficients of order `0` (`coefProd_zero`). Every sum of `Σ`
and `𝒴` (e.cut) is reindexed by the permutation (`tsum_reindex`), and every factor is invariant at the order `0`:
the vertices (helper `VSym`), `𝒢^{[0]}`, and `𝒩^{[0]} = 𝒮^{[0]}𝒟^{[0]*}` (`nOf_zero_perm`). `coefProd_two` follows `coefProd_two_explicit`
of M3 `Vertex/Trunc.lean`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Planes

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Products of truncated series -/

theorem coefProd_zero {m : ℕ} (f : Fin m → Fin 3 → ℝ) : coefProd f 0 = ∏ k, f k 0 := by
  unfold coefProd
  rw [Finset.sum_eq_single (fun _ => 0)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    funext k
    have := (Finset.sum_eq_zero_iff.1 h) k (Finset.mem_univ k)
    exact Fin.ext (by simpa using this)
  · simp

theorem cp2 (f g : Fin 3 → ℝ) : coefProd ![f, g] 0 = f 0 * g 0 := by
  rw [coefProd_zero, Fin.prod_univ_two]; rfl

theorem cp4 (f g h k : Fin 3 → ℝ) : coefProd ![f, g, h, k] 0 = f 0 * g 0 * h 0 * k 0 := by
  rw [coefProd_zero, Fin.prod_univ_four]; rfl

/-! ## Reindexing -/

theorem tsum_reindex {α : Type} (e : α ≃ α) {f g : α → ℝ} (h : ∀ p, f (e p) = g p) : ∑' p, f p = ∑' p, g p := by
  rw [← e.tsum_eq f]
  exact tsum_congr h

/-- The permutation of a gauge label. -/
def lG (π : Equiv.Perm Dir) : GLab N ≃ GLab N := (Lib.Torus.permPt π).prodCongr (Equiv.refl _)

theorem vec1_perm (π : Equiv.Perm Dir) (a : FLab N) : ![lF π a] = fun m => lF π (![a] m) := by
  funext m; fin_cases m; rfl

theorem vec2_perm (π : Equiv.Perm Dir) (a b : FLab N) : ![lF π a, lF π b] = fun m => lF π (![a, b] m) := by
  funext m; fin_cases m <;> rfl

theorem vec3_perm (π : Equiv.Perm Dir) (a b d : FLab N) :
    ![lF π a, lF π b, lF π d] = fun m => lF π (![a, b, d] m) := by
  funext m; fin_cases m <;> rfl

theorem vec4_perm (π : Equiv.Perm Dir) (a b d f : FLab N) :
    ![lF π a, lF π b, lF π d, lF π f] = fun m => lF π (![a, b, d, f] m) := by
  funext m; fin_cases m <;> rfl

/-! ## `𝒩^{[0]}` -/

theorem Dker0_zero_perm (X : Lie N) (π : Equiv.Perm Dir) (e : Link ℤ) (x : Pt ℤ) :
    Dker0 X 0 (lL π e) (Lib.Torus.permPt π x) = Dker0 X 0 e x := by
  ext α β
  have h := Dker_perm X π (l := 0) ![] e x α β
  have e1 : (fun m => lF π ((![] : Fin 0 → FLab N) m)) = ![] := funext fun m => m.elim0
  rw [e1] at h
  exact h

theorem nOf_zero (X : Lie N) (S : TKer N (Pt ℤ) (Pt ℤ)) (x : Pt ℤ) (e : Link ℤ) :
    M3.nOf X S 0 x e = ∑' x', S 0 x x' * (Dker0 X 0 e x').transpose := by
  simp only [M3.nOf, TKer.mul, TKer.adj, Fin.sum_univ_three]
  simp

theorem nOf_zero_perm (X : Lie N) (S : TKer N (Pt ℤ) (Pt ℤ))
    (hS : ∀ (π : Equiv.Perm Dir) x x', S 0 (Lib.Torus.permPt π x) (Lib.Torus.permPt π x') = S 0 x x') (π : Equiv.Perm Dir) (x : Pt ℤ)
    (e : Link ℤ) : M3.nOf X S 0 (Lib.Torus.permPt π x) (lL π e) = M3.nOf X S 0 x e := by
  rw [nOf_zero, nOf_zero, ← (Lib.Torus.permPt π).tsum_eq]
  refine tsum_congr fun x' => ?_
  rw [hS, Dker0_zero_perm]

/-! ## The invariance of `Σ^{[0]}` and `𝒴^{[0]}` -/

section Inv

variable (W0 W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N) (G : TKer N (Link ℤ) (Link ℤ))
  (S : TKer N (Pt ℤ) (Pt ℤ))

theorem phiV_perm (π : Equiv.Perm Dir) {l : ℕ} [NeZero l] (hl : l ≤ 4) (is : Fin l → FLab N) :
    (oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV l (fun m => lF π (is m)) 0 = (oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV l is 0 :=
  phiVert_perm W0 X π hl is

theorem dV_perm (π : Equiv.Perm Dir) {l : ℕ} (is : Fin l → FLab N) (k : FLab N) (φ : GLab N) :
    (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV l (fun m => lF π (is m)) (lF π k) (lG π φ) 0 = (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV l is k φ 0 :=
  Dker_perm X π is k.1 φ.1 k.2 φ.2

theorem G_perm (hG : ∀ (π : Equiv.Perm Dir) e e', G 0 (lL π e) (lL π e') = G 0 e e') (π : Equiv.Perm Dir)
    (k l : FLab N) : G.labFF 0 (lF π k) (lF π l) = G.labFF 0 k l := by
  show G 0 (lL π k.1) (lL π l.1) k.2 l.2 = G 0 k.1 l.1 k.2 l.2
  rw [hG]

theorem N_perm (hS : ∀ (π : Equiv.Perm Dir) x x', S 0 (Lib.Torus.permPt π x) (Lib.Torus.permPt π x') = S 0 x x') (π : Equiv.Perm Dir)
    (φ : GLab N) (k : FLab N) : (M3.nOf X S).labGF 0 (lG π φ) (lF π k) = (M3.nOf X S).labGF 0 φ k := by
  show M3.nOf X S 0 (Lib.Torus.permPt π φ.1) (lL π k.1) φ.2 k.2 = M3.nOf X S 0 φ.1 k.1 φ.2 k.2
  rw [nOf_zero_perm X S hS]

theorem cutSigma_perm (hG : ∀ (π : Equiv.Perm Dir) e e', G 0 (lL π e) (lL π e') = G 0 e e')
    (hS : ∀ (π : Equiv.Perm Dir) x x', S 0 (Lib.Torus.permPt π x) (Lib.Torus.permPt π x') = S 0 x x') (π : Equiv.Perm Dir) (i j : FLab N) :
    (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutSigma G.labFF (M3.nOf X S).labGF (lF π i) (lF π j) 0 =
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutSigma G.labFF (M3.nOf X S).labGF i j 0 := by
  unfold LoopSpace.cutSigma
  simp only [Fin.val_zero]
  have hw : (oneLattice W0.toLocalTerms W1.toLocalTerms H X).wV 2 ![lF π i, lF π j] 0 = (oneLattice W0.toLocalTerms W1.toLocalTerms H X).wV 2 ![i, j] 0 := by
    rw [vec2_perm]; exact calWVert_perm W1 H X π ![i, j]
  have t2 : ∑' p : FLab N × FLab N, coefProd ![(oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV 4 ![lF π i, lF π j, p.1, p.2],
      fun m => G.labFF m p.1 p.2] 0 =
      ∑' p : FLab N × FLab N, coefProd ![(oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV 4 ![i, j, p.1, p.2], fun m => G.labFF m p.1 p.2] 0 := by
    refine tsum_reindex ((lF π).prodCongr (lF π)) fun p => ?_
    simp only [cp2, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    rw [vec4_perm, phiV_perm W0 W1 H X π (by norm_num), G_perm G hG]
  have t3 : ∑' p : Fin 4 → FLab N, coefProd ![fun m => G.labFF m (p 0) (p 1),
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV 3 ![lF π i, p 1, p 2], fun m => G.labFF m (p 2) (p 3), (oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV 3 ![lF π j, p 3, p 0]] 0 =
      ∑' p : Fin 4 → FLab N, coefProd ![fun m => G.labFF m (p 0) (p 1),
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV 3 ![i, p 1, p 2], fun m => G.labFF m (p 2) (p 3), (oneLattice W0.toLocalTerms W1.toLocalTerms H X).phiV 3 ![j, p 3, p 0]] 0 := by
    refine tsum_reindex (Equiv.piCongrRight fun _ => lF π) fun p => ?_
    simp only [cp4, Equiv.piCongrRight_apply, Pi.map_apply]
    rw [vec3_perm, vec3_perm, phiV_perm W0 W1 H X π (by norm_num), phiV_perm W0 W1 H X π (by norm_num),
      G_perm G hG, G_perm G hG]
  have t4 : ∑' p : GLab N × FLab N, coefProd ![fun m => (M3.nOf X S).labGF m p.1 p.2,
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV 2 ![lF π i, lF π j] p.2 p.1] 0 =
      ∑' p : GLab N × FLab N, coefProd ![fun m => (M3.nOf X S).labGF m p.1 p.2, (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV 2 ![i, j] p.2 p.1] 0 := by
    refine tsum_reindex ((lG π).prodCongr (lF π)) fun p => ?_
    simp only [cp2, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    rw [vec2_perm, dV_perm W0 W1 H X π, N_perm X S hS]
  have t5 : ∑' p : GLab N × FLab N × GLab N × FLab N, coefProd ![fun m => (M3.nOf X S).labGF m p.1 p.2.1,
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV 1 ![lF π i] p.2.1 p.2.2.1, fun m => (M3.nOf X S).labGF m p.2.2.1 p.2.2.2,
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV 1 ![lF π j] p.2.2.2 p.1] 0 =
      ∑' p : GLab N × FLab N × GLab N × FLab N, coefProd ![fun m => (M3.nOf X S).labGF m p.1 p.2.1,
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV 1 ![i] p.2.1 p.2.2.1, fun m => (M3.nOf X S).labGF m p.2.2.1 p.2.2.2, (oneLattice W0.toLocalTerms W1.toLocalTerms H X).dV 1 ![j] p.2.2.2 p.1] 0 := by
    refine tsum_reindex ((lG π).prodCongr ((lF π).prodCongr ((lG π).prodCongr (lF π)))) fun p => ?_
    simp only [cp4, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    rw [vec1_perm, vec1_perm, dV_perm W0 W1 H X π, dV_perm W0 W1 H X π, N_perm X S hS, N_perm X S hS]
  rw [hw, t2, t3, t4, t5]

theorem cutY_perm (hG : ∀ (π : Equiv.Perm Dir) e e', G 0 (lL π e) (lL π e') = G 0 e e')
    (hS : ∀ (π : Equiv.Perm Dir) x x', S 0 (Lib.Torus.permPt π x) (Lib.Torus.permPt π x') = S 0 x x') (π : Equiv.Perm Dir) (k : FLab N)
    (φ : GLab N) :
    (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutY G.labFF (M3.nOf X S).labGF (lF π k) (lG π φ) 0 = (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutY G.labFF (M3.nOf X S).labGF k φ 0 := by
  unfold LoopSpace.cutY
  simp only [Fin.val_zero]
  refine tsum_reindex ((lF π).prodCongr (lF π)) fun p => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  refine congrArg₂ HSub.hSub ?_ (congrArg (HMul.hMul (1 / 2 : ℝ)) ?_)
  · refine tsum_reindex ((lG π).prodCongr (lF π)) fun q => ?_
    simp only [cp4, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    rw [vec1_perm, vec1_perm, dV_perm W0 W1 H X π, dV_perm W0 W1 H X π, N_perm X S hS, G_perm G hG]
  · simp only [cp2]
    rw [vec2_perm, dV_perm W0 W1 H X π, G_perm G hG]

end Inv

end YMFlow.M3.Proofs.Planes
