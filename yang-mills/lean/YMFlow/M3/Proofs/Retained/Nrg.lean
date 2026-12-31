module

public import YMFlow.M3.Proofs.Retained.Sum4
public import YMFlow.M3.Proofs.Retained.Reduce

/-!
# x.retained, stage G: the identities from an on-shell system

`Nrg`: a pair `(T, M)` of `(𝒦, 𝒟)` and on-shell vectors `y_a` with the coarse parts of the columns of `Ξ_c` whose energies are the vertices of
`W_{∞,0}` and `W_{∞,1}`. `Dat.ids`: the energies of the columns of `Ξ_c` with the pair `(𝒢∘, 𝒟∘⁺)` are the same (`V3_same`, `Q4_same`,
`E1_same`, `T2_same` and the independence of the pair), which is the statement.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N} {J : JointData N}

/-- An on-shell system with the energies of `W_{∞,0}` and `W_{∞,1}`. -/
structure Nrg (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (J : JointData N)
    (a₁ : ℝ) (T : FLab N → FLab N → T3) (M : {ψ : GLab N // inn K.b ψ} → FLab N → T3) (y : FLab N → JLab N → T3) : Prop where
  lp : LP (vJS K W0 W1 H X) fl (inn K.b) T M
  on : ∀ a, On (vJS K W0 W1 H X) fl (y a)
  co : ∀ a, SameC fl (xc K X J a) (y a)
  e3 : ∀ a : Fin 3 → FLab N, V3 (vJS K W0 W1 H X) (y (a 0)) (y (a 1)) (y (a 2)) = T3.mk (phiVert W0.toLocalTerms X a)
  e4 : ∀ a : Fin 4 → FLab N, QQ (vJS K W0 W1 H X) fl T (y (a 0)) (y (a 1)) (y (a 2)) (y (a 3)) = T3.mk (phiVert W0.toLocalTerms X a)
  w1 : ∀ e, (1 / 2 : ℝ) • E1 (vJS K W0 W1 H X) fl (inn K.b) T M (y e) = T3.mk (calWVert W1.toLocalTerms H X ![e])
  w2 : ∀ a : Fin 2 → FLab N, (1 / 2 : ℝ) • T2 (vJS K W0 W1 H X) fl (inn K.b) T M (y (a 0)) (y (a 1))
      (zG (vJS K W0 W1 H X) fl T (y (a 0)) (y (a 1))) =
    T3.mk (calWVert W1.toLocalTerms H X a) + a₁ • T3.mk (phiVert W0.toLocalTerms X a)

/-- **The four identities.** -/
theorem Dat.ids {a₁ : ℝ} {T : FLab N → FLab N → T3} {M : {ψ : GLab N // inn K.b ψ} → FLab N → T3} {y : FLab N → JLab N → T3}
    (D : Dat K W0 W1 H X J) (n : Nrg K W0 W1 H X J a₁ T M y) : Ids K W0 W1 H X J a₁ := by
  have h := D.j.loc
  refine ⟨fun a => ?_, fun a => ?_, fun e => ?_, fun a => ?_⟩
  · rw [sum_cubic D, ← n.e3 a]
    exact (h.V3_same D.lp (D.on _) (n.on _) (n.co _) (D.on _) (n.on _) (n.co _) (D.on _) (n.on _) (n.co _)).symm
  · rw [sum_quartic D, ← n.e4 a]
    exact (h.Q4_same D.lp (D.on _) (D.on _) (D.on _) (D.on _) (n.on _) (n.on _) (n.on _) (n.on _) (n.co _) (n.co _) (n.co _) (n.co _)
      (h.ex2 n.lp (n.on _) (n.on _)) (h.ex2 n.lp (n.on _) (n.on _)) (h.ex2 n.lp (n.on _) (n.on _))).symm
  · rw [sum_one D, ← n.w1 e]
    exact congrArg _ ((h.E1_same D.lp (D.on e).vd (n.on e).vd (n.co e) (D.on e).sh (n.on e).sh).symm.trans
      (h.E1_indep D.lp n.lp (n.on e).vd (n.on e).sh))
  · rw [sum_two D, ← n.w2 a]
    have z := h.ex2 n.lp (n.on (a 0)) (n.on (a 1))
    exact congrArg _ ((h.T2_same D.lp (D.on _) (D.on _) (h.ex2 D.lp (D.on _) (D.on _)) (n.on _) (n.on _) (n.co _) (n.co _) z).symm.trans
      (h.T2_indep D.lp (n.on _) (n.on _) z n.lp))

end YMFlow.M3.Proofs.Retained
