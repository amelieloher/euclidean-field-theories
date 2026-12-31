module

public import YMFlow.M3.Proofs.Reduction.Fl
public import YMFlow.M3.Proofs.Reduction.Sym

/-!
# l.reduction, helper: the parts without the Haar chart

The variation of the first line by a line which vanishes on pairs of labels of one link does not see the Haar part
of `𝒲''` (`dL_vZ`); the summands of the graphs are those of `vZ` (`cub_coefZ`, `gh_coefZ`), so absolute
convergence over `T3` gives `PsiAbsConv` and `PsiVarAbsConv` (`psiAbs_of`, `psiVarAbs_of`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

variable (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N)

/-- **The variation of the first line without the Haar chart.** -/
theorem dL_vZ (H : HaarChart N) (g E : FLab N → FLab N → Lib.Ward.T3) (n F : GLab N → FLab N → Lib.Ward.T3)
    (hE : ∀ i j : FLab N, i.1 = j.1 → E i j = 0) :
    VI.dL (vOne W0 W1 H X) g E n F = VI.dL (Lib.Ward.vZ W0 W1 X) g E n F := by
  rw [vOne_eq]
  have h1 : VI.L1 { Lib.Ward.vZ W0 W1 X with W2 := fun i j => Lib.Ward.tT fun t => Lib.Ward.PhL W1 X [i, j] t + Lib.Ward.vH2 (Lib.Ward.hL H X) i j t } E =
      VI.L1 (Lib.Ward.vZ W0 W1 X) E := by
    unfold VI.L1
    refine tsum_congr fun p => ?_
    by_cases h : p.2.1 = (cellF p.1).1
    · rw [hE _ _ h, mul_zero, mul_zero]
    · show Lib.Ward.tT (fun t => Lib.Ward.PhL W1 X [cellF p.1, p.2] t + Lib.Ward.vH2 (Lib.Ward.hL H X) (cellF p.1) p.2 t) * _ =
        (Lib.Ward.vZ W0 W1 X).W2 (cellF p.1) p.2 * _
      rw [vZ_W2]
      congr 2
      funext t
      simp only [Lib.Ward.vH2, if_neg (Ne.symm h), add_zero]
  unfold VI.dL
  rw [h1]
  rfl

theorem vZ_S (i a b : FLab N) : (Lib.Ward.vZ W0 W1 X).S i a b = Lib.Ward.tT (Lib.Ward.PhL W0 X [i, a, b]) := rfl

theorem vZ_S1 (i a b : FLab N) : (Lib.Ward.vZ W0 W1 X).S i a b = (Lib.Ward.vZ W0 W1 X).S a i b := by
  rw [vZ_S, vZ_S]; exact congrArg Lib.Ward.tT (funext (Lib.Ward.PhL_perm W0 X (List.Perm.swap a i [b])))

theorem vZ_S2 (i a b : FLab N) : (Lib.Ward.vZ W0 W1 X).S i a b = (Lib.Ward.vZ W0 W1 X).S i b a := by
  rw [vZ_S, vZ_S]; exact congrArg Lib.Ward.tT (funext (Lib.Ward.PhL_perm W0 X ((List.Perm.swap b a []).cons i)))

theorem cub_coefZ (ψ : (Dir → ℝ) → ℝ) (G1 G2 G3 : Fin 3 → FLab N → FLab N → ℝ) (m : Fin 3)
    (p : Lib.Misc.Ix N × (Fin 5 → FLab N)) :
    (oneLatticePhi W0 X).cubicSummand ψ G1 G2 G3 m p = VI.cubT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl G1) (Lib.Ward.tl G2) (Lib.Ward.tl G3) p m := by
  rw [VI.cubT, Lib.Ward.T3.smul_apply]
  exact congrArg (_ * ·) (Lib.Ward.T3.coefProd_five _ _ _ _ _ m)

theorem vZ_D1 (i k : FLab N) (φ : GLab N) : (Lib.Ward.vZ W0 W1 X).D1 i k φ = Lib.Ward.T3.mk ((Dker X ![i]).entFG k φ) := by
  rw [Lib.Ward.dV_one X ![i] k φ]
  show Lib.Ward.tT (Lib.Ward.vD1 (Lib.Ward.vL X) i k φ) = Lib.Ward.tT (Lib.Ward.vDl (Lib.Ward.vL X) [i] k φ)
  congr 1
  funext t
  exact ((Lib.Ward.gaugeV_zero X).dD1 i k φ t).symm

theorem gh_coefZ (ψ : (Dir → ℝ) → ℝ) (N1 N2 : Fin 3 → GLab N → FLab N → ℝ) (G : Fin 3 → FLab N → FLab N → ℝ)
    (m : Fin 3) (p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N) :
    (oneLatticeG X).ghostSummand ψ N1 N2 G m p = VI.ghT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl N1) (Lib.Ward.tl N2) (Lib.Ward.tl G) p m := by
  rw [VI.ghT, Lib.Ward.T3.smul_apply, vZ_D1, vZ_D1]
  exact congrArg (_ * ·) (Lib.Ward.T3.coefProd_five _ _ _ _ _ m)

variable {W0 W1 X}

theorem psiAbs_of {ψ : (Dir → ℝ) → ℝ} {G : Fin 3 → FLab N → FLab N → ℝ} {Nk : Fin 3 → GLab N → FLab N → ℝ}
    (h1 : Lib.Ward.Sm (VI.cubT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl G) (Lib.Ward.tl G) (Lib.Ward.tl G))) (h2 : Lib.Ward.Sm (VI.ghT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl Nk) (Lib.Ward.tl Nk) (Lib.Ward.tl G))) :
    (oneLatticePhi W0 X).PsiAbsConv ψ G Nk := fun m =>
  ⟨(h1.abs m).congr fun p => by rw [cub_coefZ W0 W1 X],
    (h2.abs m).congr fun p => by rw [show (oneLatticePhi W0 X).toLoopGauge = oneLatticeG X from rfl, gh_coefZ W0 W1 X]⟩

theorem psiVarAbs_of {ψ : (Dir → ℝ) → ℝ} {G dG : Fin 3 → FLab N → FLab N → ℝ} {Nk dN : Fin 3 → GLab N → FLab N → ℝ}
    (h1 : Lib.Ward.Sm (VI.cubT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl dG) (Lib.Ward.tl G) (Lib.Ward.tl G))) (h2 : Lib.Ward.Sm (VI.cubT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl G) (Lib.Ward.tl dG) (Lib.Ward.tl G)))
    (h3 : Lib.Ward.Sm (VI.cubT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl G) (Lib.Ward.tl G) (Lib.Ward.tl dG)))
    (h4 : Lib.Ward.Sm (VI.ghT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl dN) (Lib.Ward.tl Nk) (Lib.Ward.tl G))) (h5 : Lib.Ward.Sm (VI.ghT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl Nk) (Lib.Ward.tl dN) (Lib.Ward.tl G)))
    (h6 : Lib.Ward.Sm (VI.ghT (Lib.Ward.vZ W0 W1 X) ψ (Lib.Ward.tl Nk) (Lib.Ward.tl Nk) (Lib.Ward.tl dG))) :
    (oneLatticePhi W0 X).PsiVarAbsConv ψ G Nk dG dN := fun m => by
  rw [show (oneLatticePhi W0 X).toLoopGauge = oneLatticeG X from rfl]
  exact ⟨(h1.abs m).congr fun p => by rw [cub_coefZ W0 W1 X], (h2.abs m).congr fun p => by rw [cub_coefZ W0 W1 X],
    (h3.abs m).congr fun p => by rw [cub_coefZ W0 W1 X], (h4.abs m).congr fun p => by rw [gh_coefZ W0 W1 X],
    (h5.abs m).congr fun p => by rw [gh_coefZ W0 W1 X], (h6.abs m).congr fun p => by rw [gh_coefZ W0 W1 X]⟩

end YMFlow.M3.Proofs.Reduction
