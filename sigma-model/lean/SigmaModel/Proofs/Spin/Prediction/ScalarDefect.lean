module

public import SigmaModel.Proofs.Spin.Prediction.StepDefect

/-!
# Scalar divergence applied to the harmonic coordinates
L3317 and L3537–L3539. The scalar transfer is used with the uniform
bound on the tensor and its single-site derivatives.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory
open scoped ENNReal NNReal Matrix

@[expose] def ScalarTransferAt {n L r i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (S S' : Finset Lattice) (o : Lattice) (D : SpinAuxiliary L r n)
    (p : ℝ≥0) (Cd M : ℝ) : Prop :=
  open Classical in
  ∀ (f : (S → Amb n) → ℝ) (Mf : ℝ) (m : S → ℝ),
    0 ≤ Mf → SpinCOne f →
    (∀ q : Config S n, |f (ambientConfig q)| ≤ Mf) →
    (∀ q : Config S n, ∀ y, 0 ≤ m y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) →
    let f₁ := fun q : Config ((spinAux L r).Grp 0) n =>
      f (fun y => q (SpinContraction.inputLabel (g i) o y.1))
    let Q := fun V : Config (X.Grp (i+1)) n =>
      if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) then
        D.predict (g i) f₁ (SpinAuxiliary.pullOutput (L := L) (r := r)
          (X.per (i+1)) ((g i).index o) V) else 0
    StronglyMeasurable Q ∧
    ∃ err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ,
      SpinLpLe (X.spinJoint g b β i) p err
        (Cd * (b i)^(-M) * (Mf+sSup (insert 0 (Set.range m)))) ∧
      ∀ V, ∃ u : Config (X.Grp i) n → X.Grp i → Amb n,
        SpinWeakDivergence (X.locBelow g b β i V) u
          (fun v => f (ambientConfig (spinRestrict (X.per i) S v)) - Q V - err (v,V))

theorem scalar_defect {n l k L m j : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {K : ℕ}
    (hn : 3 ≤ n) (hl : 1 ≤ l) (D : SpinPredictionData n l g b k)
    (aux : ∀ m, SpinAuxiliary L (spinRadius 1 (b (k+m))) n)
    (x : Lattice) (p : ℝ≥0) (hp : 1 ≤ p) (A Cd M T : ℝ)
    (hA : 0 ≤ A) (hCd : 0 ≤ Cd) (hT : 0 ≤ T)
    (ht : SpinPredictionTests C B j A K D) (hm : m < j-k)
    (hnxt : SpinNextTest C D aux m)
    (hcomp : X.IsCompatible g (k+m+1))
    (hr : ∀ i < k+m+1, (g i).IsRegular Ag ∧ 0 < b i)
    (hb : 1 < b (k+m+1))
    (hnoise : 0 ≤ spinNoise (aux m).b) (hσ : 0 < (aux m).σ)
    (hsmall : spinNoise (aux m).b * (2*(aux m).σ^20) < 1)
    (hS : ∀ y : (spinAux L (spinRadius 1 (b (k+m)))).Grp 1,
      ancestor g k x (m+1) + ((spinAux L (spinRadius 1 (b (k+m)))).per 1).lift y ∈
        spinPredWindow g b k (m+1) x)
    (htail : (X.locMarginal (n := n) g b β (k+m+1))
      {V | ¬ spinGood (b (k+m+1)) 1
        (spinRestrict (X.per (k+m+1)) (spinPredWindow g b k (m+1) x) V)} ^
        (p:ℝ)⁻¹ ≤ ENNReal.ofReal T)
    (hs : ScalarTransferAt X g b β (i := k+m)
      (spinPredWindow g b k m x) (spinPredWindow g b k (m+1) x)
      (ancestor g k x m) (aux m) p Cd M) :
    SpinLpLe (X.locMarginal g b β (k+m+1)) p
      (fun V => ∫ q, D.defect X m x q V ∂X.locBelow g b β (k+m) V)
      ((Fintype.card (Fin l → Fin n) : ℝ)*(2*Cd*A*(b (k+m))^(-M))+(A+A*A)*T) := by
  have hF := (ht m hm.le x).2.2.2.1
  have hF' := (ht (m+1) (by omega) x).2.2.2.1
  have hbound (q : Config (spinPredWindow g b k m x) n) :=
    ((ht m hm.le x).2.2.2.2.2.2.2 q).1
  have hbound' (q : Config (spinPredWindow g b k (m+1) x) n) :=
    ((ht (m+1) (by omega) x).2.2.2.2.2.2.2 q).1
  have hfac := ((ht m hm.le x).2.2.2.2.1 hm).1
  have hbi : 0 < b (k+m) := (hr (k+m) (by omega)).2
  apply step_defect hn D aux x p hp A (2*Cd*A*(b (k+m))^(-M)) T hA
    (by positivity) hT hnxt hfac (factor_bound hn hl D aux hnxt x A hA hbound)
    hF hF' hbound hbound' hcomp hr hb hnoise hσ hsmall hS htail
  intro I
  let f := fun q : spinPredWindow g b k m x → Amb n => D.test m x q I
  have hcTest := coordinate_test (D.test m x) hF I
  have hderiv (q : Config (spinPredWindow g b k m x) n) (y : spinPredWindow g b k m x) :
      0 ≤ A ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal A := by
    refine ⟨hA,?_⟩
    refine ((hcTest.2 q y).trans (((ht m hm.le x).2.2.2.2.2.2.2 q).2 y).1).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_right hA
    unfold spinDecay
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    unfold euclNorm
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  obtain ⟨hQ,err,herr,hweak⟩ := hs f A (fun _ => A) hA hcTest.1
    (fun q => (PiLp.norm_apply_le _ I).trans (hbound q)) hderiv
  refine ⟨hQ,err,⟨herr.1,herr.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩,hweak⟩
  have hsup : sSup (insert 0 (Set.range (fun _ : spinPredWindow g b k m x => A))) ≤ A := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro y (hy | hy)
    · simpa [hy] using hA
    · obtain ⟨_,rfl⟩ := hy
      exact le_rfl
  calc
    _ ≤ Cd * (b (k+m))^(-M) * (A+A) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl A) hsup) (by positivity)
    _ = 2*Cd*A*(b (k+m))^(-M) := by ring

end SigmaModel.SpinPredictionBounds
