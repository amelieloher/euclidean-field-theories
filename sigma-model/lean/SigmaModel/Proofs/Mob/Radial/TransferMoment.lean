module

public import SigmaModel.Proofs.Mob.Radial.FullTransfer
public import SigmaModel.Proofs.Mob.Radial.Support
public import SigmaModel.Proofs.Mob.Radial.JointLaw
public import SigmaModel.Proofs.Spin.Prediction.Coordinates

/-!
# Moments of averaged transfer defects
L5222–L5235. The local inverse field and the derivative of the pulled
test are bounded on the same translated support.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal Matrix

/-- The scalar or tensor prediction on the actual output, with the good-window indicator. -/
@[expose] noncomputable def transferQ {n L i : ℕ} [NeZero L]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (S S' : Finset Lattice) (o : Lattice)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (f : (S → Amb n) → E) (V : Config (X.Grp (i+1)) n) : E :=
  open Classical in
  if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) then
    D.predict (g i) (fun q => f (fun y => q (SpinContraction.inputLabel (g i) o y.1)))
      (SpinAuxiliary.pullOutput (X.per (i+1)) ((g i).index o) V)
  else 0

/-- The auxiliary expectation preserves the bound of the input test. -/
theorem transferQ_bound {n L i : ℕ} [NeZero L]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (S S' : Finset Lattice) (o : Lattice)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (f : (S → Amb n) → E) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ q : Config S n, ‖f (ambientConfig q)‖ ≤ M) (V : Config (X.Grp (i+1)) n) :
    ‖transferQ X g b S S' o D f V‖ ≤ M := by
  classical
  unfold transferQ
  split_ifs
  · let V' := SpinAuxiliary.pullOutput (L := L) (r := spinRadius 1 (b i))
      (X.per (i+1)) ((g i).index o) V
    let T := spinAux L (spinRadius 1 (b i))
    let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean V') (D.potential (g i) V')
    let q : ((T.Grp 0 × Fin n) → ℝ) → Config S n := fun z x =>
      spinChartReadAmbient (SpinAuxiliary.pole (L := L) (r := spinRadius 1 (b i)) V')
        (spinNoise D.b) D.σ z (SpinContraction.inputLabel (g i) o x.1)
    have : IsZeroOrProbabilityMeasure μ := by dsimp [μ, spinChartLaw]; infer_instance
    change ‖∫ z, f (ambientConfig (q z)) ∂μ‖ ≤ M
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := M)
      (ae_of_all μ fun z => hf (q z))
    have hmass : μ.real Set.univ ≤ 1 := by
      rcases eq_zero_or_isProbabilityMeasure μ with hμ | hμ <;> simp [hμ]
    exact h.trans (mul_le_of_le_one_right hM hmass)
  · simpa using hM

open Classical in
/-- Specialize the retained transfer field to uniform derivative and supremum bounds. -/
theorem scalar_transfer_data {n L i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {p : ℝ≥0}
    (hp : 1 ≤ p) [IsProbabilityMeasure (X.spinJoint (n := n) g b β i)]
    (o : Lattice) (S' : Finset Lattice)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    {Cd c' M Mf B : ℝ} (hCd : 0 ≤ Cd) (hc' : 0 ≤ c') (hMf : 0 ≤ Mf) (hB : 0 ≤ B)
    (hb : 1 ≤ b i)
    (htrans : ScalarTransferAtFull X g b β (spinWindow o (spinRadius 1 (b i))) S'
      o D p Cd c' M)
    (f : (spinWindow o (spinRadius 1 (b i)) → Amb n) → ℝ)
    (hf : SpinCOne f) (hf₀ : ∀ q : Config (spinWindow o (spinRadius 1 (b i))) n,
      |f (ambientConfig q)| ≤ Mf)
    (hf₁ : ∀ q : Config (spinWindow o (spinRadius 1 (b i))) n, ∀ y,
      spinSiteDeriv f q y ≤ ENNReal.ofReal B) :
    let S := spinWindow o (spinRadius 1 (b i))
    let P := (spinWindow o (6*spinRadius 1 (b i))).image (X.per i).proj
    let N := ((2*spinRadius 1 (b i)+1)^2 : ℕ)
    let Q := transferQ X g b S S' o D f
    StronglyMeasurable Q ∧
      ∃ H : ScalarStepData (X.spinJoint g b β i) (X.locBelow g b β i)
        p P (Cd*N*B) (N*B) (Cd*(b i)^(-M)*(Mf+B)),
        H.D = fun q v => f (readMap (X.per i) q) - Q v := by
  classical
  intro S P N Q
  have hN : S.card = N := window_card _ _
  obtain ⟨hQ,U,err,hU,herr,hweak,hfield⟩ :=
    htrans f Mf (fun _ => B) hMf hf hf₀ (fun q y => ⟨hB,hf₁ q y⟩)
  change StronglyMeasurable Q at hQ
  refine ⟨hQ,?_⟩
  have hsup : sSup (insert 0 (Set.range (fun _ : S => B))) ≤ B := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro y (hy | hy)
    · simpa [hy] using hB
    · obtain ⟨_,rfl⟩ := hy
      exact le_rfl
  have he : SpinLpLe (X.spinJoint g b β i) p err (Cd*(b i)^(-M)*(Mf+B)) :=
    ⟨herr.1,herr.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add_right hsup _) (by positivity)))⟩
  have hsub : S.image (X.per i).proj ⊆ P :=
    Finset.image_subset_image (window_mono_radius o (by omega))
  have hnoise : spinNoise (b i) ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hg : 0 ≤ spinNoise (b i) := by unfold spinNoise; positivity
  have h₁ (x z : X.Grp i) : spinDecay ((X.per i).dist x z) ≤ 1 := by
    unfold spinDecay
    exact inv_le_one_of_one_le₀ (one_le_pow₀
      (by linarith [Tools.dist_nonneg (X.per i) x z]))
  have h₂ (x z : X.Grp i) :
      Real.exp (-c'*(X.per i).dist x z / D.σ^6) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc') (Tools.dist_nonneg _ _ _))
      (by positivity)
  have hUa (q : Config (X.Grp i) n × Config (X.Grp (i+1)) n) (y : X.Grp i) :
      ‖U q y‖ ≤ if y ∈ P then Cd*N*B else 0 := by
    obtain ⟨q,V⟩ := q
    by_cases hy : y ∈ P
    · rw [ite_eq_left hy]
      refine (hfield q V y).2.trans ?_
      have hs : ∑ z : S, Real.exp (-c'*(X.per i).dist y ((X.per i).proj z.1) / D.σ^6) *
          spinDecay ((X.per i).dist y ((X.per i).proj z.1)) * B ≤ N*B := by
        calc
          _ ≤ ∑ _z : S, B := by
            apply Finset.sum_le_sum
            intro z _
            refine mul_le_of_le_one_left hB ?_
            exact (mul_le_of_le_one_right (Real.exp_nonneg _) (h₁ y _)).trans (h₂ y _)
          _ = _ := by simp [hN]
      calc
        _ ≤ (Cd*1) * (N*B) := mul_le_mul
          (mul_le_mul_of_nonneg_left (by nlinarith only [hg,hnoise] : spinNoise (b i)^2 ≤ 1) hCd)
          hs (Finset.sum_nonneg fun z _ => by unfold spinDecay; positivity) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hy, (hfield q V y).1 hy, norm_zero]
  exact scalar_step_data (X.per i) P hsub (X.spinJoint g b β i) (X.locBelow g b β i)
    p hp f hf Q hQ hMf hB (by positivity) hf₀ (fun V => by
      simpa [Real.norm_eq_abs] using transferQ_bound X g b S S' o D f Mf hMf
        (fun q => by simpa [Real.norm_eq_abs] using hf₀ q) V) hf₁
    (by rw [hN]) U err hU he hweak hUa

/-- Componentwise application of the transfer, followed by the overlap estimate. -/
theorem average_transfer_tensor (n l : ℕ) (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {L i : ℕ} [NeZero L] {X : TorusChain} {g : ℕ → StepGrid}
      {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ},
    3 ≤ n → X.IsCompatible g (i+1) → (∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k) →
    ∀ (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (s : Finset Lattice),
    s.Nonempty → Set.InjOn (X.per i).proj (↑s : Set Lattice) →
    ∀ (Cd c' M Mf B : ℝ), 0 ≤ Cd → 0 ≤ c' → 0 ≤ Mf → 0 ≤ B → 1 ≤ b i →
    0 ≤ spinNoise D.b → 0 < D.σ → spinNoise D.b*(2*D.σ^20) < 1 →
    ∀ (F : ∀ o : Lattice, (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n l),
      (∀ o, SpinCOne (F o)) →
      (∀ o q, ‖F o (ambientConfig q)‖ ≤ Mf) →
      (∀ o q y, spinSiteDeriv (F o) q y ≤ ENNReal.ofReal B) →
      (∀ o, ScalarTransferAtFull X g b β (spinWindow o (spinRadius 1 (b i)))
        (spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))) o D p Cd c' M) →
      let N := ((2*spinRadius 1 (b i)+1)^2 : ℕ)
      let P := ((2*(6*spinRadius 1 (b i))+1)^2 : ℕ)
      let Q := fun o => transferQ X g b (spinWindow o (spinRadius 1 (b i)))
        (spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))) o D (F o)
      SpinLpLe (X.spinJoint g b β i) p
        (fun q => (s.card : ℝ)⁻¹ • ∑ o ∈ s,
          (F o (ambientConfig (spinRestrict (X.per i) _ q.1)) - Q o q.2))
        (C * (Real.sqrt (Cd*N*B*(N*B)) * P / Real.sqrt s.card +
          Cd*(b i)^(-M)*(Mf+B))) := by
  classical
  obtain ⟨C,hC,h⟩ := tensor_average_energy n l p hp
  refine ⟨C,hC,?_⟩
  intro L i _ X g b β Ag hn hcomp hr D s hs hs' Cd c' M Mf B hCd hc' hMf hB hb
    hg hσ hsmall F hF hF₀ hF₁ htr N P Q
  let μ := X.spinJoint (n := n) g b β i
  let : IsProbabilityMeasure μ := spinJoint_probability hn hcomp hr
  let π := X.locBelow (n := n) g b β i
  let S := fun o => (spinWindow o (6*spinRadius 1 (b i))).image (X.per i).proj
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  have hcoord (o : Lattice) (j : Fin l → Fin n) :
      ∃ H : ScalarStepData μ π p (S o) (Cd*N*B) (N*B) (Cd*(b i)^(-M)*(Mf+B)),
        StronglyMeasurable (fun V => Q o V j) ∧
        H.D = fun q v => F o (readMap (X.per i) q) j - Q o v j := by
    let f := fun u => F o u j
    obtain ⟨hQ,H,hH⟩ := scalar_transfer_data hp' o _ D hCd hc' hMf hB hb (htr o)
      f (coordinate_test _ (hF o) j).1
      (fun q => (PiLp.norm_apply_le _ j).trans (hF₀ o q))
      (fun q y => ((coordinate_test _ (hF o) j).2 q y).trans (hF₁ o q y))
    have heq : transferQ X g b (spinWindow o (spinRadius 1 (b i)))
        (spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))) o D f =
          fun V => Q o V j := by
      funext V
      unfold Q transferQ
      split_ifs
      · exact predict_coordinate D (g i) o (F o) (hF o) hg hσ hsmall j _
      · rfl
    rw [heq] at hQ hH
    exact ⟨H,hQ,hH⟩
  have hQm (o : Lattice) : StronglyMeasurable (Q o) := by
    have hm : Measurable (fun V => fun j : Fin l → Fin n => Q o V j) :=
      Measurable.of_eval fun j => (hcoord o j).choose_spec.1.measurable
    exact ((PiLp.continuous_toLp 2 _).measurable.comp hm).stronglyMeasurable
  obtain ⟨hcard,hmult⟩ := support_counts (X.per i) s hs' _
  apply h μ π (spinJoint_fubini hn hcomp hr) s S P _ _ _ (by positivity)
    (by positivity) (by positivity) hs hcard hmult
  · intro o _
    exact ((continuous_config (scalar_read_cOne (X.per i) _ (hF o))).stronglyMeasurable
      |>.comp_measurable measurable_fst).sub ((hQm o).comp_measurable measurable_snd)
  · intro j
    choose H hH using fun o => hcoord o j
    refine ⟨H,fun o _ q => ?_,fun o _ => ?_⟩
    · rw [(hH o).2]
      rfl
    · rw [(hH o).2]
      exact defect_derivative (fun u => F o (readMap (X.per i) u) j)
        (scalar_read_cOne (X.per i) _ (coordinate_test _ (hF o) j).1)
        (fun v : Config (X.Grp (i+1)) n => Q o v j)

/-- The tensor predictor is measurable because the scalar transfer supplies all coordinates. -/
theorem transferTensor_measurable {n l L i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {p : ℝ≥0}
    (o : Lattice) (S' : Finset Lattice) (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (Cd c' M Mf B : ℝ) (hMf : 0 ≤ Mf) (hB : 0 ≤ B)
    (htrans : ScalarTransferAtFull X g b β (spinWindow o (spinRadius 1 (b i))) S'
      o D p Cd c' M)
    (F : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n l)
    (hF : SpinCOne F) (hF₀ : ∀ q : Config (spinWindow o (spinRadius 1 (b i))) n,
      ‖F (ambientConfig q)‖ ≤ Mf)
    (hF₁ : ∀ q : Config (spinWindow o (spinRadius 1 (b i))) n, ∀ y,
      spinSiteDeriv F q y ≤ ENNReal.ofReal B)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ) (hsmall : spinNoise D.b*(2*D.σ^20) < 1) :
    StronglyMeasurable (transferQ X g b (spinWindow o (spinRadius 1 (b i))) S' o D F) := by
  classical
  let S := spinWindow o (spinRadius 1 (b i))
  let Q := transferQ X g b S S' o D F
  have hc (j : Fin l → Fin n) : StronglyMeasurable (fun V => Q V j) := by
    let f := fun u => F u j
    have h := (htrans f Mf (fun _ => B) hMf (coordinate_test F hF j).1
      (fun q => (PiLp.norm_apply_le _ j).trans (hF₀ q))
      (fun q y => ⟨hB,((coordinate_test F hF j).2 q y).trans (hF₁ q y)⟩)).1
    change StronglyMeasurable (transferQ X g b S S' o D f) at h
    have he : transferQ X g b S S' o D f = fun V => Q V j := by
      funext V
      unfold Q transferQ
      split_ifs
      · exact predict_coordinate D (g i) o F hF hg hσ hsmall j _
      · rfl
    rwa [he] at h
  have hm : Measurable (fun V => fun j : Fin l → Fin n => Q V j) :=
    Measurable.of_eval fun j => (hc j).measurable
  exact ((PiLp.continuous_toLp 2 _).measurable.comp hm).stronglyMeasurable

end SigmaModel.MobRadialBounds
