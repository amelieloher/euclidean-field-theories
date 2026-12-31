module

public import SigmaModel.Proofs.Spin.Covariance.ActualTransfer

/-! L3673 and L3708. Repackage the explicitly selected divergence field
at a fixed level, including its weak identity and norm envelope. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinContraction
open scoped ENNReal Matrix

open Classical in
theorem step_transfer_of_fields {L n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hX : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (Cd c M : ℝ) (hCd : 0 ≤ Cd)
    (J : ℕ) (σ : ℝ) (hσ : D.σ = σ)
    (H : ∀ (o : Lattice),
      let S := spinWindow o (spinRadius 1 (b i))
      let S' := spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))
      let T := X.per i
      let T' := X.per (i+1)
      ∀ (f : (S → Amb n) → ℝ) (A : ℝ) (m : S → ℝ),
        0 ≤ A → SpinCOne f →
        (∀ q, |f (ambientConfig q)| ≤ A) →
        (∀ q y, 0 ≤ m y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) →
      let f₀ := fun q => f (ambientConfig (spinRestrict T S q))
      let f₁ := fun q : Config ((spinAux L (spinRadius 1 (b i))).Grp 0) n =>
        f (fun x => q (((spinAux L (spinRadius 1 (b i))).per 0).proj
          (x.1-(g i).mat *ᵥ (g i).index o)))
      let Q := fun V : Config (X.Grp (i+1)) n =>
        if spinGood (b (i+1)) 3 (spinRestrict T' S' V) then
          D.predict (g i) f₁ (SpinAuxiliary.pullOutput (L := L) (r := spinRadius 1 (b i))
            T' ((g i).index o) V) else 0
      StronglyMeasurable Q ∧
      let u := fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
        spinTransferredField D (g i) T T' o S' (b (i+1)) f₁ J q.1 q.2
      ∃ err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ,
        StronglyMeasurable u ∧
        SpinLpLe (X.spinJoint g b β i) 1 err
          (Cd*(b i)^(-M)*(A+sSup (insert 0 (Set.range m)))) ∧
        (∀ V, SpinWeakDivergence (X.locBelow g b β i V) (fun q => u (q,V))
          (fun q => f₀ q-Q V-err (q,V))) ∧
        ∀ q V y, ‖u (q,V) y‖ ≤ Cd*spinNoise (b i)^2*∑ z : S,
            Real.exp (-c*T.dist y (T.proj z.1)/σ^6)*spinDecay (T.dist y (T.proj z.1))*m z) :
    StepCovarianceTransfer X g b β D Cd c M := by
  apply actual_step_transfer hn hX hr D Cd c M hCd
  intro o S T f A m hA hf hB hm
  let S' := spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))
  let f₁ := fun q : Config ((spinAux L (spinRadius 1 (b i))).Grp 0) n =>
    f (fun x => q (inputLabel (g i) o x.1))
  let u := fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
    spinTransferredField D (g i) T (X.per (i+1)) o S' (b (i+1)) f₁ J q.1 q.2
  obtain ⟨hQ,err,_,he,hw,hU⟩ := H o f A m hA hf hB hm
  refine ⟨hQ,u,err,he,hw,?_⟩
  intro q V y
  unfold transferEnvelope
  rw [hσ]
  exact hU q V y

end SigmaModel.SpinCovarianceProof

