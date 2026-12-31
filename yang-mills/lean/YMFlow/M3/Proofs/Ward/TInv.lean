module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Ward.Ward05

/-!
# l.ward, helper: the tadpole is odd under the inversion

With `ι(e,α) = (ιe,α)`, `ι(x,α) = (-x,α)`: `𝒢(ιi,ιj) = 𝒢(i,j)`, `𝒩(ιφ,ιj) = -𝒩(φ,j)` (`CommInversion`, signs `-1` at
links and `1` at points), `Φ'''_{ιi,ιj,ιk} = -Φ'''_{ijk}` (`phiVert_linkInv`), `𝒟_{ιi}(ιk,ιφ) = 𝒟_i(k,φ)` (`Dker_linkInv`).
Reindexing the two traces by `ι` (a bijection; no summability needed): `𝔭_{ιi} - ∂_{ιi}𝒲 = -(𝔭_i - ∂_i𝒲)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Ward

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem coefProd_two_neg_right (f g : Fin 3 → ℝ) (n : ℕ) :
    coefProd ![f, fun m => -g m] n = -coefProd ![f, g] n := by
  unfold coefProd
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp [Fin.prod_univ_two]

theorem coefProd_two_neg_left (f g : Fin 3 → ℝ) (n : ℕ) :
    coefProd ![fun m => -f m, g] n = -coefProd ![f, g] n := by
  unfold coefProd
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp [Fin.prod_univ_two]

/-- The inversion of the field labels. -/
def invF (i : FLab N) : FLab N := (Lib.Torus.flipLink i.1, i.2)

theorem invF_invF (i : FLab N) : invF (invF i) = i := by
  simp only [invF, Lib.Resolvent.linkInv_linkInv]

def invFE : FLab N ≃ FLab N := ⟨invF, invF, invF_invF, invF_invF⟩

/-- The inversion of the gauge labels. -/
def invGE : GLab N ≃ GLab N := ⟨fun φ => (-φ.1, φ.2), fun φ => (-φ.1, φ.2), fun φ => by simp, fun φ => by simp⟩

theorem labFF_invF (G : TKer N (Link ℤ) (Link ℤ)) (hG : G.CommInversion linkSites linkSites) (n : Fin 3)
    (i j : FLab N) : G.labFF n (invF i) (invF j) = G.labFF n i j := by
  have h := congrFun (congrFun (hG n i.1 j.1) i.2) j.2
  simp only [linkSites] at h
  norm_num at h
  exact h

theorem labGF_invF (Nk : TKer N (Pt ℤ) (Link ℤ)) (hN : Nk.CommInversion ptSites linkSites) (n : Fin 3)
    (φ : GLab N) (j : FLab N) : Nk.labGF n (invGE φ) (invF j) = -Nk.labGF n φ j := by
  have h := congrFun (congrFun (hN n φ.1 j.1) φ.2) j.2
  simp only [ptSites, linkSites] at h
  norm_num at h
  show Nk n (-φ.1) (Lib.Torus.flipLink j.1) φ.2 j.2 = -Nk n φ.1 j.1 φ.2 j.2
  rw [← h, neg_neg]
  rfl

theorem phiVert_invF (W : LocalAction N c Cj) (X : Lie N) (i j k : FLab N) (n : Fin 3) :
    phiVert W.toLocalTerms X ![invF i, invF j, invF k] n = -phiVert W.toLocalTerms X ![i, j, k] n := by
  rw [← Lib.Taylor.phiVert_linkInv W X ![i, j, k] n]
  congr 1
  funext m
  fin_cases m <;> rfl

theorem tadG_invF (W : LocalAction N c Cj) (X : Lie N) (G : TKer N (Link ℤ) (Link ℤ))
    (hG : G.CommInversion linkSites linkSites) (i : FLab N) (n : Fin 3) :
    ∑' p : FLab N × FLab N, coefProd ![fun m => G.labFF m p.1 p.2, phiVert W.toLocalTerms X ![invF i, p.2, p.1]] n =
      -∑' p : FLab N × FLab N, coefProd ![fun m => G.labFF m p.1 p.2, phiVert W.toLocalTerms X ![i, p.2, p.1]] n := by
  rw [← (invFE.prodCongr invFE).tsum_eq, ← tsum_neg]
  refine tsum_congr fun p => ?_
  have e1 : (fun m => G.labFF m (invFE p.1) (invFE p.2)) = fun m => G.labFF m p.1 p.2 :=
    funext fun m => labFF_invF G hG m p.1 p.2
  have e2 : phiVert W.toLocalTerms X ![invF i, invFE p.2, invFE p.1] =
      fun m => -phiVert W.toLocalTerms X ![i, p.2, p.1] m :=
    funext fun m => phiVert_invF W X i p.2 p.1 m
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  rw [e1, e2, coefProd_two_neg_right]

theorem entFG_Dker_invF (X : Lie N) (i k : FLab N) (φ : GLab N) (n : Fin 3) :
    (Dker X ![invF i]).entFG (invF k) (invGE φ) n = (Dker X ![i]).entFG k φ n :=
  Lib.Ward.Dker_linkInv X i.1 i.2 n k.1 φ.1 k.2 φ.2

theorem tadN_invF (X : Lie N) (Nk : TKer N (Pt ℤ) (Link ℤ)) (hN : Nk.CommInversion ptSites linkSites)
    (i : FLab N) (n : Fin 3) :
    ∑' p : GLab N × FLab N, coefProd ![fun m => Nk.labGF m p.1 p.2, (Dker X ![invF i]).entFG p.2 p.1] n =
      -∑' p : GLab N × FLab N, coefProd ![fun m => Nk.labGF m p.1 p.2, (Dker X ![i]).entFG p.2 p.1] n := by
  rw [← (invGE.prodCongr invFE).tsum_eq, ← tsum_neg]
  refine tsum_congr fun p => ?_
  have e1 : (fun m => Nk.labGF m (invGE p.1) (invFE p.2)) = fun m => -Nk.labGF m p.1 p.2 :=
    funext fun m => labGF_invF Nk hN m p.1 p.2
  have e2 : (Dker X ![invF i]).entFG (invFE p.2) (invGE p.1) = (Dker X ![i]).entFG p.2 p.1 :=
    funext fun m => entFG_Dker_invF X i p.2 p.1 m
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  rw [e1, e2, coefProd_two_neg_left]

/-- **`𝔭_{ιi} = -𝔭_i`** on one lattice, given `∂𝒲 = 0`. -/
theorem tadpole_invF (W0 : LocalAction N c Cj) {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N)
    (X : Lie N) (G : TKer N (Link ℤ) (Link ℤ)) (Nk : TKer N (Pt ℤ) (Link ℤ))
    (hG : G.CommInversion linkSites linkSites) (hN : Nk.CommInversion ptSites linkSites)
    (hW : ∀ (i : FLab N) (n : Fin 3), calWVert W1 H X ![i] n = 0) (i : FLab N) (n : Fin 3) :
    tadpole W0.toLocalTerms W1 H X G Nk (invF i) n = -tadpole W0.toLocalTerms W1 H X G Nk i n := by
  have e : ∀ j, tadpole W0.toLocalTerms W1 H X G Nk j n = calWVert W1 H X ![j] n +
      (1 / 2) * ∑' p : FLab N × FLab N,
        coefProd ![fun m => G.labFF m p.1 p.2, phiVert W0.toLocalTerms X ![j, p.2, p.1]] n -
      ∑' p : GLab N × FLab N, coefProd ![fun m => Nk.labGF m p.1 p.2, (Dker X ![j]).entFG p.2 p.1] n := fun j => rfl
  rw [e, e, tadG_invF W0 X G hG, tadN_invF X Nk hN, hW, hW]
  ring

end YMFlow.M3.Proofs.Ward
