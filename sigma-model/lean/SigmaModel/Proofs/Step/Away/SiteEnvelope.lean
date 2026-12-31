module

public import SigmaModel.Proofs.Step.Away.Boost
public import SigmaModel.Statements.Exp.AssemblyWeights

/-! The weighted site sum for the long-label multiplier (LowAway, L2008–L2010). -/

public section

namespace SigmaModel.Away

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem label_parts (K : ℝ) (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (l : StepLabel G G') :
    labelBound K X.p w N l =
      (∑ i : TermKind × Fin 3, termPart (labelBound K X.p w N) i.1 i.2 l) +
      termOld (labelBound K X.p w N) l + termSingle (Real.exp (-X.p^2/K)) l := by
  cases l with
  | term κ o P r =>
    have he (i : TermKind × Fin 3) :
        termPart (labelBound K X.p w N) i.1 i.2 (.term κ o P r) =
          if i = (κ,r) then labelBound K X.p w N (.term κ o P r) else 0 := by
      rcases i with ⟨j,s⟩
      simp [termPart,Prod.ext_iff,eq_comm]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [termOld,termSingle,StepLabel.IsSingle]
  | _ => simp [termPart,termOld,termSingle,StepLabel.IsSingle,labelBound]

/-- The weighted site sum is bounded by 29 times the common per-kind budget after
the factor prefactor. The full label list also includes older weights and profiles. -/
theorem weighted_label_site {t K ρ : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ)
    (hw : ∀ κ o P, 0 ≤ w κ o P)
    (hkind : ∀ κ, SiteLe X.T' X.M' t
      (fun p : G' × Finset G' => X.supp (.term κ p.1 p.2 0))
      (fun p => w κ p.1 p.2) ρ)
    (ho : SiteLe X.T' X.M' t (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
      (fun α : Finset G × Finset (EdgeOf G) => N α.1 α.2) ρ)
    (hSingle : SiteLe X.T' X.M' t X.supp (termSingle (Real.exp (-X.p^2/K))) (K*ρ)) :
    SiteLe X.T' X.M' t X.supp (labelBound K X.p w N) (29*(K*ρ)) := by
  let a := labelBound K X.p w N
  have hpart (i : TermKind × Fin 3) : SiteLe X.T' X.M' t X.supp
      (termPart a i.1 i.2) (K*ρ) := by
    have h := siteLe_term (N := N) (p := X.p) (hkind i.1) ht (hw i.1) hK i.2
    refine h.mono le_rfl (fun _ => le_rfl) (fun l => ?_) ?_
    · split_ifs with hl
      · obtain ⟨o,P,rfl⟩ := hl
        exact mul_nonneg hK (pow_nonneg (hw _ _ _) _)
      · exact le_rfl
    · exact mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hρ hρ₁ (Nat.succ_ne_zero _)) hK
  have hs := SiteLe.sum Finset.univ (fun i _ => hpart i)
  have hOld : SiteLe X.T' X.M' t X.supp (termOld a) (K*ρ) :=
    siteLe_old (w := w) (p := X.p) ho hK
  have h := (hs.add hOld).add hSingle
  have he : (∑ _i : TermKind × Fin 3, K*ρ) + K*ρ + K*ρ = 29*(K*ρ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show Fintype.card (TermKind × Fin 3) = 27 by decide]
    push_cast
    ring
  rw [he] at h
  convert h using 1
  funext l
  exact label_parts X K w N l

end SigmaModel.Away
