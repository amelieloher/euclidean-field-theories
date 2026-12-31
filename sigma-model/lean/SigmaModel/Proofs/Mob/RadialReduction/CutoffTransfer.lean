module

public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Spin.Prediction.Defect
public import SigmaModel.Proofs.Spin.Prediction.Coordinates
public import SigmaModel.Proofs.Spin.Prediction.Tail

/-!
# Cutoff correction for a weak divergence
L5212–L5218 and L5224. Changing the output by a bounded test supported on a
small exceptional set changes only the residual in the input divergence.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- The Lp cost of a bounded discrepancy supported on a measurable event. -/
theorem cutoff_lp {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {f : Ω → E}
    (hf : StronglyMeasurable f) {s : Set Ω} (hs : MeasurableSet s)
    {A T : ℝ} (hA : 0 ≤ A) (hb : ∀ q, ‖f q‖ ≤ A) (hz : ∀ q ∉ s, f q = 0)
    (htail : μ s ^ (p : ℝ)⁻¹ ≤ ENNReal.ofReal T) :
    SpinLpLe μ p f (A*T) := by
  refine ⟨hf, (eLpNorm_mono_real hf.aestronglyMeasurable (g := s.indicator (fun _ => A))
    (fun q => ?_)).trans ?_⟩
  · by_cases hq : q ∈ s
    · rw [Set.indicator_of_mem hq]
      exact hb q
    · simp [hz q hq, Set.indicator_of_notMem hq]
  · rw [eLpNorm_indicator_const hs.nullMeasurableSet
      (by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hp) : p ≠ 0)) ENNReal.coe_ne_top,
      Real.enorm_of_nonneg hA, ENNReal.coe_toReal, one_div,
      ENNReal.ofReal_mul hA]
    exact mul_le_mul_right htail _

/-- The same field is valid if the output is changed, with the change included
in the new residual. This is the conditional identity used for the output cutoff. -/
theorem change_output {G V : Type} [Fintype G] [MeasurableSpace V] {n : ℕ}
    {μ : Measure (Config G n × V)} {π : V → Measure (Config G n)} {p : ℝ≥0}
    (hp : 1 ≤ p) {f : Config G n → ℝ} {Q Q' : V → ℝ}
    {U : Config G n × V → G → Amb n} {err : Config G n × V → ℝ}
    (hweak : ∀ v, SpinWeakDivergence (π v) (fun q => U (q,v))
      (fun q => f q-Q v-err (q,v)))
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (herr : SpinLpLe μ p err E)
    (hchange : SpinLpLe μ p (fun q => Q q.2-Q' q.2) A) :
    ∃ err' : Config G n × V → ℝ,
      SpinLpLe μ p err' (E+A) ∧
      ∀ v, SpinWeakDivergence (π v) (fun q => U (q,v))
        (fun q => f q-Q' v-err' (q,v)) := by
  refine ⟨fun q => err q + (Q q.2-Q' q.2), ?_, ?_⟩
  · exact SpinPredictionBounds.lp_sub_triangle hp hE hA herr hchange
  · intro v
    convert hweak v using 1
    funext q
    ring

/-- The unit plateau of the chord cutoff used in the merging procedure. -/
theorem merge_cutoff_one {S : Finset Lattice} {n : ℕ} {b : ℝ}
    (hb : 1 < b) (V : Config S n) (hv : spinGood b 1 V) :
    spinChordCutoff (Bg.descendingCutoff 1 2) b (Bg.ambientConfig V) = 1 := by
  unfold spinChordCutoff
  apply Finset.prod_eq_one
  intro e he
  have hpos : 0 < spinNoise b * Real.log b^2 :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) (pow_pos (Real.log_pos hb) _)
  have hh : ‖(V e.2 : Amb n)-V e.1‖ / (spinNoise b * Real.log b^2) ≤ 1 :=
    (div_le_iff₀ hpos).2 (by simpa using hv e he)
  change 1 - Real.smoothTransition ((‖(V e.2 : Amb n)-V e.1‖ /
    (spinNoise b * Real.log b^2) - 1)/(2-1)) = 1
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num; linarith),sub_zero]

open Classical in
/-- The raw scalar prediction and the coordinate of the cutoff tensor prediction
can differ only on the output chord exception. -/
theorem tensor_cutoff_error {n l L r : ℕ} [NeZero L]
    {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
    (D : SpinAuxiliary L r n) (g : StepGrid) (o : Lattice)
    {S S' : Finset Lattice} (Y : S')
    (hS : ∀ y : (spinAux L r).Grp 1,
      g.index o + ((spinAux L r).per 1).lift y ∈ S')
    (F : (S → Amb n) → Tensor n l) (out : (S' → Amb n) → Tensor n l)
    (hF : SpinCOne F) (hout : SpinCOne out) (b A : ℝ) (hb : 1 < b) (hA : 0 ≤ A)
    (hnoise : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ) (hsmall : spinNoise D.b * (2*D.σ^20) < 1)
    (hbound : ∀ q : Config S n, ‖F (Bg.ambientConfig q)‖ ≤ A)
    (hbound' : ∀ q : Config S' n, ‖out (Bg.ambientConfig q)‖ ≤ A)
    (hformula : ∀ q : Config S' n, out (Bg.ambientConfig q) =
      (if spinGood b 3 q then
        spinChordCutoff (Bg.descendingCutoff 1 2) b (Bg.ambientConfig q) •
          D.predictOn g o Y F q else 0)) (I : Fin l → Fin n) :
    let Q := fun V : Config G n =>
      if spinGood b 3 (spinRestrict T S' V) then
        D.predict g (fun q => F (fun y => q (SpinContraction.inputLabel g o y.1)) I)
          (SpinAuxiliary.pullOutput (L := L) (r := r) T (g.index o) V) else 0
    let f := fun V : Config G n => out (Bg.ambientConfig (spinRestrict T S' V)) I
    ∀ (_Qm : StronglyMeasurable Q) (ν : Measure (Config G n)) (p : ℝ≥0) (_hp : 1 ≤ p)
      (E : ℝ),
      ν {V | ¬spinGood b 1 (spinRestrict T S' V)} ^ (p:ℝ)⁻¹ ≤ ENNReal.ofReal E →
      SpinLpLe ν p (Q-f) (2*A*E) := by
  classical
  intro Q f hQ ν p hp E htail
  let lift := spinRestrict (n := n) T S'
  let P := fun V : Config G n =>
    if spinGood b 3 (lift V) then D.predictOn g o Y F (lift V) else 0
  have hq (V : Config G n) : Q V = P V I := by
    dsimp only [P,Q]
    split_ifs with hv
    · rw [SpinContraction.predictOn_eq_lifted _ _ _ _ hS]
      exact SpinPredictionBounds.predict_coordinate D g o F hF hnoise hσ hsmall I _
    · rfl
  have hP (V : Config G n) : ‖P V‖ ≤ A := by
    dsimp only [P]
    split_ifs
    · exact SpinPredictionBounds.predictOn_bound _ _ _ _ _ _ hA hbound _
    · simpa using hA
  have hf : StronglyMeasurable f := by
    let π := EuclideanSpace.proj (𝕜 := ℝ) I
    have hm := (π.continuous.comp (SpinPredictionBounds.continuous_config hout)).stronglyMeasurable
    exact hm.comp_measurable (Measurable.of_eval fun _ => measurable_pi_apply _)
  let bad := {V : Config G n | ¬spinGood b 1 (lift V)}
  have hbad : MeasurableSet bad :=
    (SpinPredictionBounds.spinGood_measurable b 1).compl.preimage
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hzero (V : Config G n) (hV : V ∉ bad) : (Q-f) V = 0 := by
    have hv : spinGood b 1 (lift V) := by simpa [bad] using hV
    have hg : spinGood b 3 (lift V) := by
      intro e he
      refine (hv e he).trans ?_
      have hn : 0 ≤ spinNoise b := by unfold spinNoise; positivity
      nlinarith [mul_nonneg hn (sq_nonneg (Real.log b))]
    rw [Pi.sub_apply,hq]
    dsimp only [P,f]
    rw [ite_eq_left hg, hformula, ite_eq_left hg, merge_cutoff_one hb _ hv, one_smul, sub_self]
  refine cutoff_lp hp (hQ.sub hf) hbad (by positivity) (fun V => ?_) hzero htail
  rw [Pi.sub_apply, hq]
  exact (norm_sub_le _ _).trans
    (by linarith [(PiLp.norm_apply_le (P V) I).trans (hP V),
      (PiLp.norm_apply_le (out (Bg.ambientConfig (lift V))) I).trans (hbound' (lift V))])

open Classical in
/-- Transfer the weak identity from a raw scalar auxiliary prediction to the
smooth cutoff tensor coordinate, preserving the field and its spatial bounds. -/
theorem tensor_weak_cutoff {n l L r : ℕ} [NeZero L]
    {G G' : Type} [Fintype G] [Fintype G'] [AddCommGroup G']
    (T' : Periods G') (D : SpinAuxiliary L r n) (g : StepGrid) (o : Lattice)
    {S S' : Finset Lattice} (Y : S')
    (hS : ∀ y : (spinAux L r).Grp 1,
      g.index o + ((spinAux L r).per 1).lift y ∈ S')
    (F : (S → Amb n) → Tensor n l) (out : (S' → Amb n) → Tensor n l)
    (hF : SpinCOne F) (hout : SpinCOne out) (b A : ℝ) (hb : 1 < b) (hA : 0 ≤ A)
    (hnoise : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ) (hsmall : spinNoise D.b * (2*D.σ^20) < 1)
    (hbound : ∀ q : Config S n, ‖F (Bg.ambientConfig q)‖ ≤ A)
    (hbound' : ∀ q : Config S' n, ‖out (Bg.ambientConfig q)‖ ≤ A)
    (hformula : ∀ q : Config S' n, out (Bg.ambientConfig q) =
      (if spinGood b 3 q then
        spinChordCutoff (Bg.descendingCutoff 1 2) b (Bg.ambientConfig q) •
          D.predictOn g o Y F q else 0)) (I : Fin l → Fin n) :
    let Q := fun V : Config G' n =>
      if spinGood b 3 (spinRestrict T' S' V) then
        D.predict g (fun q => F (fun y => q (SpinContraction.inputLabel g o y.1)) I)
          (SpinAuxiliary.pullOutput (L := L) (r := r) T' (g.index o) V) else 0
    let Q' := fun V : Config G' n => out (Bg.ambientConfig (spinRestrict T' S' V)) I
    ∀ (μ : Measure (Config G n × Config G' n)) (π : Config G' n → Measure (Config G n))
      (p : ℝ≥0) (_hp : 1 ≤ p) (f : Config G n → ℝ)
      (U : Config G n × Config G' n → G → Amb n)
      (err : Config G n × Config G' n → ℝ) (E T : ℝ),
      0 ≤ E → 0 ≤ T → StronglyMeasurable Q →
      (μ.map Prod.snd) {V | ¬spinGood b 1 (spinRestrict T' S' V)} ^ (p:ℝ)⁻¹ ≤
        ENNReal.ofReal T →
      SpinLpLe μ p err E →
      (∀ V, SpinWeakDivergence (π V) (fun q => U (q,V))
        (fun q => f q-Q V-err (q,V))) →
      ∃ err', SpinLpLe μ p err' (E+2*A*T) ∧
        ∀ V, SpinWeakDivergence (π V) (fun q => U (q,V))
          (fun q => f q-Q' V-err' (q,V)) := by
  classical
  intro Q Q' μ π p hp f U err E T hE hT hQ htail herr hweak
  have hc := tensor_cutoff_error T' D g o Y hS F out hF hout b A hb hA hnoise hσ hsmall
    hbound hbound' hformula I hQ (μ.map Prod.snd) p hp T htail
  have hcomp : MeasurePreserving Prod.snd μ (μ.map Prod.snd) := ⟨measurable_snd,rfl⟩
  have hc' : SpinLpLe μ p (fun q => Q q.2-Q' q.2) (2*A*T) := by
    refine ⟨hc.1.comp_measurable measurable_snd,?_⟩
    change eLpNorm ((Q-Q') ∘ Prod.snd) _ μ ≤ _
    rw [eLpNorm_comp_measurePreserving hc.1.aestronglyMeasurable hcomp]
    exact hc.2
  exact change_output hp hweak (by positivity) hE herr hc'

end SigmaModel.MobRadialReduction
