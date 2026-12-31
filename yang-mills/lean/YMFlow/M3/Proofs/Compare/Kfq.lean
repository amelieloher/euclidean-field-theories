module

public import YMFlow.M3.Proofs.Compare.Bnds
public import YMFlow.Lib.Resolvent.RX2

/-!
# l.compare: `(𝒦_f + Q'*Q')𝒟∘ = 0`

`𝒦_f𝒟_f = 0` (`kd_fine`) and x.joint (2) `Q'𝒟_f = 𝒟_c(·|_{ℤ⁴})`, which vanishes at the internal points: the columns of
`𝒟∘` are those of `𝒟_f` at the internal points and zero at `bℤ⁴`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent

variable {N : ℕ}

theorem colFin_fineD (b : ℕ) (X : Lie N) : ColFin (fineD (N := N) b X) := by
  classical
  intro x
  obtain ⟨V, hV⟩ := colFin_D (fineX (N := N) b X) x
  refine ⟨V, fun c e he => ?_⟩
  show (if InCoarseZ b x then 0 else Dker0 (fineX b X) c e x) = 0
  rw [hV c e he, ite_self]

open scoped Classical in
theorem fineD_zero_of {S : Type} {F : TKer N S (Link ℤ)} {b : ℕ} {X : Lie N} (G : TKer N S (Pt ℤ))
    (hF : F.mul (Dker0 (fineX b X)) = G) (hG : ∀ n s x, ¬InCoarseZ b x → G n s x = 0) : F.mul (fineD b X) = 0 := by
  funext n s x
  rw [YMFlow.Lib.Resolvent.mul_fineD, hF]
  split_ifs with h
  · rfl
  · exact hG n s x h

theorem restrZ_zero (b : ℕ) (X : Lie N) (n : Fin 3) (f : Link ℤ) {x : Pt ℤ} (hx : ¬InCoarseZ b x) :
    (Dker0 X).mul (Joint.restrZ (N := N) b) n f x = 0 :=
  YMFlow.Lib.Ward.mul_zero_col _ _ x (fun c y => by
    have : ¬(x = coarseZ b y) := fun h => hx fun i => by rw [h]; exact ⟨y i, rfl⟩
    simp [Joint.restrZ, this]) n f

/-- **`(𝒦_f + Q'*Q')𝒟∘ = 0`**. -/
theorem kfq_fineD {ε : ℝ} {K : Construction N ε} {c₀ : ℝ} {Cj₀ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {X : Lie N}
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0.toLocalTerms X G S)
    (hQQ : (QprimeKer K X).adj.MulSummable (QprimeKer K X))
    (hQD : (QprimeKer K X).mul (Dker0 (fineX K.b X)) = (Dker0 X).mul (Joint.restrZ K.b)) :
    (KfQ K W0 X).mul (fineD K.b X) = 0 := by
  have h1 : (Kker W0.toLocalTerms (fineX K.b X)).mul (fineD K.b X) = 0 :=
    fineD_zero_of 0 (kd_fine hF K.b) fun _ _ _ _ => rfl
  have h2 : (QprimeKer K X).mul (fineD K.b X) = 0 :=
    fineD_zero_of _ hQD fun n f x hx => restrZ_zero K.b X n f hx
  have hc := colFin_fineD (N := N) K.b X
  unfold KfQ
  rw [YMFlow.Lib.Resolvent.add_mul_of _ _ _ (summable_of_col hc) (summable_of_col hc), h1, assoc_col hc hQQ, h2, mul_zero', add_zero]

end YMFlow.M3.Proofs.Compare
