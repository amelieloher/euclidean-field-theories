module

public import SigmaModel.Proofs.Mob.Radial.ParentError
public import SigmaModel.Proofs.Mob.Radial.JointLaw

/-!
# One averaged prediction in the history
L5222–L5235 and L5253–L5255. The weak energy bound on the adjacent law
and the parent cutoff error are transported to the same terminal history.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal

/-- The cell average of a translated ambient output test. -/
@[expose] noncomputable def historyCell {n k : ℕ} (X : TorusChain)
    (i : Fin (k+1)) (d : ℕ) (a : Lattice) (r : ℕ)
    (F : (spinWindow 0 r → Amb n) → Tensor n 1) (q : X.LocHistory k n) :
    Tensor n 1 :=
  spinCellMean d a none (fun z => F (fun y => q i ((X.per i).proj (y.1+z))))

/-- The cutoff version of the same history cell average. -/
@[expose] noncomputable def historyCut {n k : ℕ} (X : TorusChain) (i : Fin (k+1))
    (d : ℕ) (a : Lattice) (b : ℝ)
    (R : (spinWindow 0 (spinRadius 1 b) → Amb n) → Tensor n 1)
    (q : X.LocHistory k n) : Tensor n 1 :=
  historyCell X i d a (spinRadius 1 b)
    (fun u => spinChordCutoff (descendingCutoff 1 2) b u • R u) q

/-- Average one transfer and subtract the next reference and centered remainder. -/
theorem history_step (n : ℕ) (hn : 3 ≤ n) (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {L k i : ℕ} [NeZero L] {X : TorusChain} {φ : ℝ → ℝ}
      {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ},
    ∀ hik : i < k, X.IsCompatible g k → (∀ j < k, (g j).IsRegular Ag ∧ 0 < b j) →
    g = (fun _ => ordinaryGrid φ L) →
    ∀ (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
      (R : (spinWindow 0 (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
      (V R' : (spinWindow 0 (spinRadius 1 (b (i+1))) → Amb n) → Tensor n 1),
    ∀ (coef Cd c' M Mf B MV MR T : ℝ), 0 ≤ Cd → 0 ≤ c' →
      0 ≤ Mf → 0 ≤ B → 0 ≤ MV → 0 ≤ MR → 0 ≤ T →
      1 ≤ b i → 1 < b (i+1) → 0 ≤ spinNoise D.b → 0 < D.σ →
      spinNoise D.b*(2*D.σ^20) < 1 →
    ∀ (F : ∀ o : Lattice, (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1),
    (∀ o, SpinCOne (F o)) →
    (∀ o q, ‖F o (ambientConfig q)‖ ≤ Mf) →
    (∀ o q y, spinSiteDeriv (F o) q y ≤ ENNReal.ofReal B) →
    (∀ o q, F o (fun y => q y.1) = cutoffRead (b i) R q o) →
    (∀ o, ScalarTransferAtFull X g b β (spinWindow o (spinRadius 1 (b i)))
      (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) o D p Cd c' M) →
    (∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      ((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈ spinWindow 0 (spinRadius 1 (b (i+1)))) →
    SpinCOne V →
    SpinCOne (fun q => spinChordCutoff (descendingCutoff 1 2) (b (i+1)) q • R' q) →
    (∀ q : Config (spinWindow 0 (spinRadius 1 (b (i+1)))) n,
      ‖V (ambientConfig q)‖ ≤ MV) →
    (∀ q : Config (spinWindow 0 (spinRadius 1 (b (i+1)))) n,
      ‖spinChordCutoff (descendingCutoff 1 2) (b (i+1)) (ambientConfig q) •
        R' (ambientConfig q)‖ ≤ MR) →
    (∀ q : Config (spinWindow 0 (spinRadius 1 (b (i+1)))) n,
      spinGood (b (i+1)) 3 q →
        spinCellMean L 0 none (fun x => childPrediction D (g i) R x q) =
          coef • V (ambientConfig q) + R' (ambientConfig q)) →
    (∀ z : Lattice, (X.locMarginal (n := n) g b β (i+1)) {q | ¬ spinGood (b (i+1)) 1
      (fun y : spinWindow 0 (spinRadius 1 (b (i+1))) =>
        q ((X.per (i+1)).proj (z+y.1)))} ≤ ENNReal.ofReal (T^(p:ℝ))) →
    ∀ a : Lattice,
    let I : Fin (k+1) := ⟨i,by omega⟩
    let I' : Fin (k+1) := ⟨i+1,by omega⟩
    let N := ((2*spinRadius 1 (b i)+1)^2 : ℕ)
    let P := ((2*(6*spinRadius 1 (b i))+1)^2 : ℕ)
    SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCut X I (L^(k-i)) a (b i) R -
        coef • historyCell X I' (L^(k-(i+1))) a (spinRadius 1 (b (i+1))) V -
        historyCut X I' (L^(k-(i+1))) a (b (i+1)) R')
      (C * (Real.sqrt (Cd*N*B*(N*B)) * P / (L:ℝ)^(k-i) +
        Cd*(b i)^(-M)*(Mf+B)) + (Mf + |coef| * MV + MR)*T) := by
  classical
  obtain ⟨C,hC,h⟩ := average_transfer_tensor n 1 p hp
  refine ⟨C,hC,?_⟩
  intro L k i _ X φ g b β Ag hik hcomp hr hg D R V R' coef Cd c' M Mf B MV MR T
    hCd hc' hMf hB hMV hMR hT hb hb' hnoise hσ hsmall F hF hF₀ hF₁ htranslate htrans
    hroom hV hR' hVm hRm hstep htail a I I' N P
  have hcomp' : X.IsCompatible g (i+1) := fun j hj => hcomp j (by omega)
  have hr' : ∀ j < i+1, (g j).IsRegular Ag ∧ 0 < b j := fun j hj => hr j (by omega)
  have hreg := hr i hik
  have hp' : 1 ≤ p := (by norm_num : (1:ℝ≥0) ≤ 2).trans hp
  let Q := fun o => transferQ X g b (spinWindow o (spinRadius 1 (b i)))
    (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) o D (F o)
  have hout (t : ℝ) : spinOutputRadius 1 t = spinRadius 1 t := by
    unfold spinOutputRadius
    have he : ⌈(1:ℝ)/2⌉₊ = 1 := le_antisymm
      (Nat.ceil_le.mpr (by norm_num)) (Nat.one_le_ceil_iff.mpr (by norm_num))
    rw [he,one_mul]
  have htrans' (o : Lattice) := htrans o
  -- The unit-radius transfer has exactly the output window of the contraction.
  have htrans'' (o : Lattice) :
      ScalarTransferAtFull X g b β (spinWindow o (spinRadius 1 (b i)))
        (spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))) o D p Cd c' M := by
    rw [hout]
    exact htrans o
  let S := spinDescendants (L^(k-i)) a none
  have hSinj : Set.InjOn (X.per i).proj (↑S : Set Lattice) := by
    rw [hg] at hcomp
    exact proj_inj_descendants (NeZero.pos L) hcomp (by omega : i + (k-i) ≤ k) a none
  have hS := SpinMeanProof.descendants_nonempty (pow_pos (NeZero.pos L) (k-i)) a none
  have hScard : S.card = (L^(k-i))^2 := by simp [S, SpinMeanProof.descendants_card]
  have hh := h (X := X) (g := g) (b := b) (β := β) hn hcomp' hr' D S hS hSinj Cd c' M Mf B
    hCd hc' hMf hB hb hnoise hσ hsmall F hF hF₀ hF₁ htrans''
  simp only [hout] at hh
  let E := fun q : X.LocHistory k n =>
    spinCellMean (L^(k-i)) a none (fun z => Q z (q I'))
  let U := historyCut X I (L^(k-i)) a (b i) R
  let Vmean := historyCell X I' (L^(k-(i+1))) a (spinRadius 1 (b (i+1))) V
  let Rmean := historyCut X I' (L^(k-(i+1))) a (b (i+1)) R'
  have hread : MeasurePreserving (fun q : X.LocHistory k n => (q I,q I'))
      (X.locHistoryLaw g b β k) (X.spinJoint g b β i) :=
    (joint_swap (β := β) hn hcomp' hr').comp
      (Tools.history_adjacent_measurePreserving (β := β) hn hcomp hr ⟨i,hik⟩)
  have hh' := lp_comp hh hread
  have hsum : SpinLpLe (X.locHistoryLaw g b β k) p (U-E)
      (C*(Real.sqrt (Cd*N*B*(N*B))*P/(L:ℝ)^(k-i)+Cd*(b i)^(-M)*(Mf+B))) := by
    have hsqrt : Real.sqrt (S.card : ℝ) = (L:ℝ)^(k-i) := by
      rw [hScard,Nat.cast_pow,Nat.cast_pow,Real.sqrt_sq (by positivity)]
    simp only [hsqrt] at hh'
    convert hh' using 1
    funext q
    change ((S.card : ℝ)⁻¹ • ∑ z ∈ S,
        cutoffRead (b i) R (fun y => q I ((X.per i).proj y)) z) -
      ((S.card : ℝ)⁻¹ • ∑ z ∈ S, Q z (q I')) = _
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    rw [show F z (ambientConfig (spinRestrict (X.per i) _ (q I))) =
      cutoffRead (b i) R (fun y => q I ((X.per i).proj y)) z from
        htranslate z (fun y => q I ((X.per i).proj y))]
  have hQm (o : Lattice) : StronglyMeasurable (Q o) :=
    transferTensor_measurable o _ D Cd c' M Mf B hMf hB (htrans o)
      (F o) (hF o) (hF₀ o) (hF₁ o) hnoise hσ hsmall
  let ν := X.locMarginal (n := n) g b β (i+1)
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β k X hcomp hr).2 I' |>.2.2.1
  have hpar z := parent_error D hreg.1.lawful hg R F htranslate hroom ν p hp' V R' coef
    hV hR' hb' hstep hMf hMV hMR hT hF₀ hVm hRm hQm z (htail z)
  have hmean := cellMean_lp hp' (pow_pos (NeZero.pos L) (k-(i+1))) a _
    (show 0 ≤ (Mf+|coef| * MV+MR)*T by positivity) (fun z _ => hpar z)
  have heval := Tools.history_level_measurePreserving (β := β) hn hcomp hr I'
  have hparent := lp_comp hmean heval
  have hsum' : SpinLpLe (X.locHistoryLaw g b β k) p (E - coef • Vmean - Rmean)
      ((Mf+|coef| * MV+MR)*T) := by
    convert hparent using 1
    funext q
    have heq := average_transfer_parent D hreg.1.lawful hg R F htranslate hroom hik a (q I')
    change E q - coef • Vmean q - Rmean q = _
    unfold E Vmean Rmean historyCut historyCell
    rw [heq]
    unfold spinCellMean
    dsimp only
    rw [smul_comm coef, ← smul_sub, ← smul_sub, Finset.smul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    simp [I', cutoffRead, add_comm]
  have heq : U - coef • Vmean - Rmean = (U-E) + (E-coef • Vmean-Rmean) := by abel
  rw [show (historyCut X I (L^(k-i)) a (b i) R -
      coef • historyCell X I' (L^(k-(i+1))) a (spinRadius 1 (b (i+1))) V -
      historyCut X I' (L^(k-(i+1))) a (b (i+1)) R') =
        (U-E)+(E-coef • Vmean-Rmean) from heq]
  exact lp_sub_triangle hp' (by positivity) (by positivity) hsum hsum'

end SigmaModel.MobRadialBounds
