module

public import SigmaModel.Proofs.Spin.Prediction.Transfer
public import SigmaModel.Proofs.Spin.Prediction.PeriodTests
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# The one-step defect from scalar divergence transfer
L3317 and L3537–L3539. On the good output set the scalar predictor is
the coordinate of the tensor prediction. Its cutoff discrepancy is a
bounded function supported on the exceptional set.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

open Classical in
theorem step_defect {n l k L m : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ}
    (hn : 3 ≤ n) (D : SpinPredictionData n l g b k)
    (aux : ∀ m, SpinAuxiliary L (spinRadius 1 (b (k+m))) n)
    (x : Lattice) (p : ℝ≥0) (hp : 1 ≤ p) (A E T : ℝ)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hnxt : SpinNextTest C D aux m)
    (ha : 0 < D.factor m x) (ha₂ : |D.factor m x| ≤ A)
    (hF : SpinCOne (D.test m x)) (hF' : SpinCOne (D.test (m+1) x))
    (hbound : ∀ q, ‖D.test m x (ambientConfig q)‖ ≤ A)
    (hbound' : ∀ q, ‖D.test (m+1) x (ambientConfig q)‖ ≤ A)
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
    (h : ∀ I : Fin l → Fin n,
      let i := k+m
      let o := ancestor g k x m
      let f := fun q => D.test m x q I
      let f₁ := fun q : Config ((spinAux L (spinRadius 1 (b i))).Grp 0) n =>
        f (fun y => q (SpinContraction.inputLabel (g i) o y.1))
      let Q := fun V : Config (X.Grp (i+1)) n =>
        if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
          (spinPredWindow g b k (m+1) x) V) then
          (aux m).predict (g i) f₁ (SpinAuxiliary.pullOutput (L := L)
            (r := spinRadius 1 (b i)) (X.per (i+1)) (ancestor g k x (m+1)) V) else 0
      StronglyMeasurable Q ∧
      ∃ err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ,
        SpinLpLe (X.spinJoint g b β i) p err E ∧
        ∀ V, ∃ u : Config (X.Grp i) n → X.Grp i → Amb n,
          SpinWeakDivergence (X.locBelow g b β i V) u
            (fun v => D.eval (X.per i) m x v I - Q V - err (v,V))) :
    SpinLpLe (X.locMarginal g b β (k+m+1)) p
      (fun V => ∫ q, D.defect X m x q V ∂X.locBelow g b β (k+m) V)
      ((Fintype.card (Fin l → Fin n) : ℝ)*E+(A+A*A)*T) := by
  classical
  let i := k+m
  let o := ancestor g k x m
  let S' := spinPredWindow g b k (m+1) x
  let Y := centre (g := g) (b := b) k (m+1) x
  let lift := spinRestrict (n := n) (X.per (i+1)) S'
  let f := D.eval (X.per i) m x
  let F' := D.eval (X.per (i+1)) (m+1) x
  let Q := fun V : Config (X.Grp (i+1)) n =>
    if spinGood (b (i+1)) 3 (lift V) then
      (aux m).predictOn (g i) o Y (D.test m x) (lift V) else 0
  have hS' : ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      (g i).index o + ((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈ S' := hS
  have hQ (I : Fin l → Fin n) (V : Config (X.Grp (i+1)) n) :
      Q V I = if spinGood (b (i+1)) 3 (lift V) then
        (aux m).predict (g i) (fun q => D.test m x
          (fun y => q (SpinContraction.inputLabel (g i) o y.1)) I)
          (SpinAuxiliary.pullOutput (L := L) (r := spinRadius 1 (b i))
            (X.per (i+1)) (ancestor g k x (m+1)) V) else 0 := by
    dsimp only [Q]
    split_ifs with hv
    · rw [SpinContraction.predictOn_eq_lifted _ _ _ _ hS']
      exact (predict_coordinate (aux m) (g i) o (D.test m x)
        hF hnoise hσ hsmall I _).symm
    · rfl
  have hf := eval_measurable (X.per i) D x hF
  have hf' := eval_measurable (X.per (i+1)) D x hF'
  have hQb (V : Config (X.Grp (i+1)) n) : ‖Q V‖ ≤ A := by
    dsimp only [Q]
    split_ifs
    · exact predictOn_bound _ _ _ _ _ _ hA hbound _
    · simpa using hA
  have hfb (q : Config (X.Grp i) n) : ‖f q‖ ≤ A :=
    hbound (spinRestrict (X.per i) (spinPredWindow g b k m x) q)
  have hfb' (V : Config (X.Grp (i+1)) n) : ‖F' V‖ ≤ A := hbound' (lift V)
  obtain ⟨hQm,herr⟩ := transfer_tensor hn hcomp hr p hp f hf ⟨A,hfb⟩ Q E hE (fun I => by
    have hh := h I
    simp only [hQ]
    exact hh)
  let μ := X.locMarginal (n := n) g b β (i+1)
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsMarkovKernel B := LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag
    (by omega) hr i (by omega)
  have hB (V : Config (X.Grp (i+1)) n) : B V = X.locBelow g b β i V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr i (by omega) V
  have hfi (V : Config (X.Grp (i+1)) n) : Integrable f (B V) :=
    (integrable_const A).mono' hf.aestronglyMeasurable (ae_of_all _ hfb)
  let bad := {V : Config (X.Grp (i+1)) n | ¬ spinGood (b (i+1)) 1 (lift V)}
  have hbad : MeasurableSet bad := (spinGood_measurable (b (i+1)) 1).compl.preimage
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hgood (V : Config (X.Grp (i+1)) n) (hV : V ∉ bad) : Q V = D.factor m x • F' V := by
    have hv : spinGood (b (i+1)) 1 (lift V) := by simpa [bad] using hV
    have hg : spinGood (b (i+1)) 3 (lift V) := by
      intro e he
      have hg₀ : 0 ≤ spinNoise (b (i+1)) := (noise_pos (zero_lt_one.trans hb)).le
      exact (hv e he).trans (by nlinarith [mul_nonneg hg₀ (sq_nonneg (Real.log (b (i+1))))])
    dsimp only [Q]
    rw [ite_eq_left hg]
    exact (next_on_good D aux hnxt x ha hb _ hv).symm
  have hh := conditional_cutoff_error μ B p hp f Q F' hf hQm hf' hfi
    (D.factor m x) A ((Fintype.card (Fin l → Fin n) : ℝ)*E) T hA (by positivity)
    hT ha₂ hQb hfb' bad hbad hgood htail
    (by simpa only [hB] using herr)
  change SpinLpLe μ p (fun V => ∫ q, f q-D.factor m x • F' V ∂X.locBelow g b β i V) _
  simpa only [hB] using hh

end SigmaModel.SpinPredictionBounds
