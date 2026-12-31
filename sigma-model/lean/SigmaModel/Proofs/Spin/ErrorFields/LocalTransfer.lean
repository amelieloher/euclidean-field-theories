module

public import SigmaModel.Proofs.Spin.ErrorFields.Assembly
public import SigmaModel.Proofs.Spin.ErrorFields.ChartGeometry
public import SigmaModel.Proofs.Spin.ErrorFields.GradientLp

/-! Component transfer and the joint error estimate, L3557–L3591. -/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds Bg SpinGrouped
open scoped ENNReal NNReal RealInnerProductSpace

open Classical in
/-- The scalar transfer for the actual source, with the radial convolution already bounded. -/
theorem local_transfer {L n l k : ℕ} [NeZero L] {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (_D : SpinPredictionData n l g b k) (β : ℝ) (X : TorusChain) (m : ℕ) (x : Lattice)
    (p : ℝ≥0) (M Cd Cv A : ℝ) (hCd : 0 ≤ Cd) (_hCv : 0 ≤ Cv) (hA : 0 ≤ A)
    (J : ℕ) (aux : SpinAuxiliary L (spinRadius 1 (b (k+m))) n)
    (_haux : aux.b = b (k+m)) (hb : 0 ≤ b (k+m)) :
    let i := k+m
    let o := ancestor g k x m
    let T := X.per i
    let T' := X.per (i+1)
    let S := spinPredWindow g b k m x
    let S' := spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))
    let μ := X.spinJoint (n := n) g b β i
    ∀ (src : SourceData S n l (spinNoise aux.b)),
      src.valueBound = A →
      (∀ y, src.weight y ≤ spinDecay (euclNorm (y.1-o))) →
      Set.InjOn T.proj S →
      (∀ x o, ∑ y, spinDecay (T.dist x y)*spinDecay (T.dist y o) ≤ Cv*spinDecay (T.dist x o)) →
      ∀ c' : ℝ, 0 ≤ c' → (∀ (f : (S → Amb n) → ℝ) (Mf : ℝ) (w : S → ℝ),
        0 ≤ Mf → SpinCOne f →
        (∀ q : Config S n, |f (ambientConfig q)| ≤ Mf) →
        (∀ q : Config S n, ∀ y, 0 ≤ w y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (w y)) →
        let f₀ := fun q => f (ambientConfig (spinRestrict T S q))
        let f₁ := fun q : Config ((spinAux L (spinRadius 1 (b i))).Grp 0) n =>
          f (fun y => q (SpinContraction.inputLabel (g i) o y.1))
        let Q := fun V : Config (X.Grp (i+1)) n =>
          if spinGood (b (i+1)) 3 (spinRestrict T' S' V) then
            aux.predict (g i) f₁ (SpinAuxiliary.pullOutput T' ((g i).index o) V) else 0
        let u := fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
          spinTransferredField aux (g i) T T' o S' (b (i+1)) f₁ J q.1 q.2
        ∃ err, StronglyMeasurable u ∧
          SpinLpLe μ p err (Cd*(b i)^(-M)*(Mf+sSup (insert 0 (Set.range w)))) ∧
          (∀ V, SpinWeakDivergence (X.locBelow g b β i V)
            (fun q => u (q,V)) (fun q => f₀ q-Q V-err (q,V))) ∧
          ∀ q V x, (x ∉ (spinWindow o (6*spinRadius 1 (b i))).image T.proj → u (q,V) x=0) ∧
            ‖u (q,V) x‖ ≤ Cd*spinNoise (b i)^2*
              ∑ y : S, Real.exp (-c'*T.dist x (T.proj y.1)/aux.σ^6) *
                spinDecay (T.dist x (T.proj y.1))*w y) →
      let chart : LocalChart (L := L) (r := spinRadius 1 (b i)) (n := n) (l := l)
        (G := X.Grp i) (G' := X.Grp (i+1)) S := ⟨aux,g i,T,T',o,S',b (i+1),J,src⟩
      ∃ (Q : Config (X.Grp (i+1)) n → Tensor n l)
        (err : (Fin l → Fin n) → Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
        StronglyMeasurable chart.field ∧
        (∀ j, SpinLpLe μ p (err j) ((2*Cd*A)*(b i)^(-M))) ∧
        (∀ V j, SpinWeakDivergence (X.locBelow g b β i V)
          (fun q y => chart.field (q,V) y j)
          (fun q => src.test (ambientConfig (spinRestrict T S q)) j-Q V j-err j (q,V))) ∧
        ∀ q V y j, (y ∉ (spinWindow o (6*spinRadius 1 (b i))).image T.proj →
          chart.field (q,V) y j=0) ∧
          ‖chart.field (q,V) y j‖ ≤
            (Cd*A*Cv)*spinNoise (b i)^2*spinDecay (T.dist y (T.proj o)) := by
  classical
  intro i o T T' S S' μ src hv hw hinj hconv c' hc' ht chart
  let w := fun y => A*src.weight y
  have hw₀ (y) : 0 ≤ w y := mul_nonneg hA (src.weight_nonneg y)
  have hw₁ (y) : w y ≤ A := mul_le_of_le_one_right hA (src.weight_le_one y)
  have hsSup : sSup (insert 0 (Set.range w)) ≤ A := by
    apply csSup_le (by simp)
    intro t ht
    rcases ht with ht | ⟨y,rfl⟩
    · rw [ht]
      exact hA
    · exact hw₁ y
  have hs (j : Fin l → Fin n) := ht (fun q => src.test q j) A w hA
    (coordinate_test src.test src.smooth j).1
    (fun q => (PiLp.norm_apply_le (src.test (ambientConfig q)) j).trans ((src.value q).trans_eq hv))
    (fun q y => ⟨hw₀ y,(coordinate_test src.test src.smooth j).2 q y |>.trans
      (by dsimp [w]; rw [← hv]; exact src.derivative q y)⟩)
  dsimp only at hs
  choose err hu he hweak hpoint using hs
  let Q := fun V => WithLp.toLp 2 (fun j : Fin l → Fin n =>
    if spinGood (b (i+1)) 3 (spinRestrict T' S' V) then
      aux.predict (g i) (fun q => chart.test q j) (chart.output V) else 0)
  refine ⟨Q,err,?_,?_,?_,?_⟩
  · apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro y
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply y).comp (hu j).measurable
  · intro j
    refine ⟨(he j).1,(he j).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    calc
      _ ≤ Cd*(b i)^(-M)*(A+A) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hsSup _)
          (mul_nonneg hCd (Real.rpow_nonneg hb _))
      _ = _ := by ring
  · intro V j
    exact hweak j V
  · intro q V y j
    obtain ⟨hz,hb⟩ := hpoint j q V y
    refine ⟨hz,hb.trans ?_⟩
    have H := decay_window_sum T hconv S o hinj y
    have hh : ∑ z : S, Real.exp (-c'*T.dist y (T.proj z.1)/aux.σ^6) *
        spinDecay (T.dist y (T.proj z.1))*w z ≤
        A*(∑ z : S, spinDecay (T.dist y (T.proj z.1))*spinDecay (euclNorm (z.1-o))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      have hd := decay_nonneg (Tools.dist_nonneg T y (T.proj z.1))
      have hexp : Real.exp (-c'*T.dist y (T.proj z.1)/aux.σ^6) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [Tools.dist_nonneg T y (T.proj z.1)]) (by positivity))
      calc
        _ ≤ 1*spinDecay (T.dist y (T.proj z.1))*w z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hd) (hw₀ z)
        _ ≤ _ := by
          dsimp [w]
          rw [one_mul, ← mul_assoc, mul_comm (spinDecay _) A, mul_assoc]
          gcongr
          exact hw z
    calc
      _ ≤ Cd*spinNoise (b i)^2*(A*(Cv*spinDecay (T.dist y (T.proj o)))) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left H hA)) (by positivity)
      _ = _ := by ring

end SigmaModel.SpinErrorFieldsBounds

