module

public import YMFlow.M2.Proofs.HSEquation.AvgLin
public import YMFlow.M2.Proofs.HSEquation.Bounds

/-!
# HSEquation, helper: the average of the identity

For `V` with the averages of `g₁ = G(f - E)`, `𝓜_G f` and `g₃ = G𝓜_P f` integrable and those of the two
integrands of (e.byparts) for `h_{e,a}`, `e` in a set `𝒩` of links (the near links), integrable:
`⟨g₁⟩ - ⟨𝓜_G f⟩ + ⟨g₃⟩ = Σ_{e ∈ 𝒩} Σ_a ⟨t_a, ⟨h_{e,a}(A-JB)_e⟩ - Σ_{e'}Γ(e,e')⟨∂_{e'}h_{e,a} - h_{e,a}∂_{e'}P⟩⟩
+ ⟨Σ_{e ∉ 𝒩} w_e⟩`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

variable (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
  (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ)
  (f G P : FF N (F.side m) (F.side (m + 1)) ℝ)

/-- The first integrand of (e.byparts) for `h_{e,a}`. -/
def g1p (e : Link (Torus (F.side m))) (a : LieIdx N) : FF N (F.side m) (F.side (m + 1)) (Lie N) :=
  fun A B => hfun K.b Γ J f G e a A B • (A e - applyJT J B e)

/-- The second integrand of (e.byparts) for `h_{e,a}`. -/
def g2p (e : Link (Torus (F.side m))) (a : LieIdx N) (e' : FreeT K.b (F.side m)) :
    FF N (F.side m) (F.side (m + 1)) (Lie N) :=
  fun A B => coordGrad (fun A' => hfun K.b Γ J f G e a A' B) A e'.1 -
    hfun K.b Γ J f G e a A B • coordGrad (fun A' => P A' B) A e'.1

theorem vfun_eq (e : Link (Torus (F.side m))) (a : LieIdx N) :
    vfun K.b Γ J f G P e a = fun A B => g1p Γ J f G e a A B -
      ∑ e' : FreeT K.b (F.side m), Γ e e'.1 • g2p Γ J f G P e a e' A B := rfl

variable {Γ J f G P}

theorem avgInt_wfun (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Link (Torus (F.side m)))
    (h1 : ∀ a, M2.AvgIntegrable S (g1p Γ J f G e a) V)
    (h2 : ∀ a e', M2.AvgIntegrable S (g2p Γ J f G P e a e') V) :
    M2.AvgIntegrable S (wfun K.b Γ J f G P e) V ∧
      S.avg (wfun K.b Γ J f G P e) V = ∑ a, inner ℝ (lieBasis N a)
        (S.avg (g1p Γ J f G e a) V - ∑ e' : FreeT K.b (F.side m), Γ e e'.1 • S.avg (g2p Γ J f G P e a e') V) := by
  have hv : ∀ a, M2.AvgIntegrable S (vfun K.b Γ J f G P e a) V ∧
      S.avg (vfun K.b Γ J f G P e a) V = S.avg (g1p Γ J f G e a) V -
        ∑ e' : FreeT K.b (F.side m), Γ e e'.1 • S.avg (g2p Γ J f G P e a e') V := fun a => by
    rw [vfun_eq]
    have hs : M2.AvgIntegrable S (fun A B => ∑ e' : FreeT K.b (F.side m), Γ e e'.1 • g2p Γ J f G P e a e' A B) V :=
      avgInt_sum S V _ fun e' _ => avgInt_smul S V _ (h2 a e')
    refine ⟨avgInt_sub S V (h1 a) hs, ?_⟩
    rw [avg_sub S V (h1 a) hs, avg_sum S V _ fun e' _ => avgInt_smul S V _ (h2 a e')]
    simp only [avg_smul]
  have hw : wfun K.b Γ J f G P e = fun A B => ∑ a, inner ℝ (lieBasis N a) (vfun K.b Γ J f G P e a A B) := rfl
  rw [hw]
  refine ⟨avgInt_sum S V _ fun a _ => avgInt_inner S V _ (hv a).1, ?_⟩
  rw [avg_sum S V _ fun a _ => avgInt_inner S V _ (hv a).1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [avg_inner S V _ (hv a).1, (hv a).2]

/-- **The decomposition of `Φ(V)`.** -/
theorem avg_decomp (hN : 0 < N) (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (hΓ : ∀ e e', inTreeT K.b e → Γ e e' = 0) (hΓ' : ∀ e e', inTreeT K.b e' → Γ e e' = 0)
    (Ef : Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hG : ∀ B, ContDiff ℝ 1 fun A => G (zeroTree K.b A) B)
    (hf : ∀ (e : FreeT K.b (F.side m)) B, ContDiff ℝ 1 fun A => fBracket Γ J f e.1 (zeroTree K.b A) B)
    (hId : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) → f A B - Ef B =
      (∑ e : FreeT K.b (F.side m), inner ℝ ((A - applyJT J B) e.1) (fBracket Γ J f e.1 A B)) -
        ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 *
          ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a)))
    (V : Field (Torus (F.side (m + 1))) (SU N)) (p : FreeT K.b (F.side m) → Prop) [DecidablePred p]
    (hI1 : M2.AvgIntegrable S (fun A B => G A B * (f A B - Ef B)) V)
    (hI2 : M2.AvgIntegrable S (MG Γ J G f) V)
    (hI3 : M2.AvgIntegrable S (fun A B => G A B * MG Γ J (fun A' _ => P A' B) f A B) V)
    (hn1 : ∀ e : FreeT K.b (F.side m), p e → ∀ a, M2.AvgIntegrable S (g1p Γ J f G e.1 a) V)
    (hn2 : ∀ e : FreeT K.b (F.side m), p e → ∀ a e', M2.AvgIntegrable S (g2p Γ J f G P e.1 a e') V) :
    S.avg (fun A B => G A B * (f A B - Ef B)) V - S.avg (MG Γ J G f) V +
        S.avg (fun A B => G A B * MG Γ J (fun A' _ => P A' B) f A B) V =
      (∑ e ∈ Finset.univ.filter p, ∑ a, inner ℝ (lieBasis N a)
        (S.avg (g1p Γ J f G e.1 a) V -
          ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 • S.avg (g2p Γ J f G P e.1 a e') V)) +
      S.avg (fun A B => ∑ e ∈ Finset.univ.filter (fun e => ¬ p e), wfun K.b Γ J f G P e.1 A B) V := by
  set T : FF N (F.side m) (F.side (m + 1)) ℝ := fun A B =>
    G A B * (f A B - Ef B) - MG Γ J G f A B + G A B * MG Γ J (fun A' _ => P A' B) f A B with hT
  have hTi : M2.AvgIntegrable S T V := avgInt_add S V (avgInt_sub S V hI1 hI2) hI3
  have hTa : S.avg T V = S.avg (fun A B => G A B * (f A B - Ef B)) V - S.avg (MG Γ J G f) V +
      S.avg (fun A B => G A B * MG Γ J (fun A' _ => P A' B) f A B) V := by
    rw [hT, avg_add S V (avgInt_sub S V hI1 hI2) hI3, avg_sub S V hI1 hI2]
  have hTw : ∀ A B, (∀ e, inTreeT K.b e → A e = 0) → T A B =
      (∑ e ∈ Finset.univ.filter p, wfun K.b Γ J f G P e.1 A B) +
        ∑ e ∈ Finset.univ.filter (fun e => ¬ p e), wfun K.b Γ J f G P e.1 A B := fun A B hA => by
    rw [Finset.sum_filter_add_sum_filter_not, hT]
    exact sum_wfun hΓ hΓ' B hA (hG B) (fun e => hf e B) (Ef B) (hId A B hA)
  have hnear := fun (e : FreeT K.b (F.side m)) (he : e ∈ Finset.univ.filter p) =>
    avgInt_wfun (P := P) S V e.1 (hn1 e (Finset.mem_filter.1 he).2) (hn2 e (Finset.mem_filter.1 he).2)
  have hNi : M2.AvgIntegrable S (fun A B => ∑ e ∈ Finset.univ.filter p, wfun K.b Γ J f G P e.1 A B) V :=
    avgInt_sum S V _ fun e he => (hnear e he).1
  have hFi : M2.AvgIntegrable S
      (fun A B => ∑ e ∈ Finset.univ.filter (fun e => ¬ p e), wfun K.b Γ J f G P e.1 A B) V := by
    have h1 := avgInt_sub S V hTi hNi
    refine (avgIntegrable_congr hN hc S _ _ (fun A B hA => ?_) V).1 h1
    change T A B - _ = _
    rw [hTw A B hA]
    ring
  rw [← hTa, avg_congr hN hc S T _ hTw V, avg_add S V hNi hFi, avg_sum S V _ fun e he => (hnear e he).1]
  congr 1
  exact Finset.sum_congr rfl fun e he => (hnear e he).2

end YMFlow.M2.Proofs.HSEquation
