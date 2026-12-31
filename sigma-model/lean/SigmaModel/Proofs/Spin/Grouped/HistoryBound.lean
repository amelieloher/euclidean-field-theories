module

public import SigmaModel.Proofs.Spin.Grouped.GroupBound

/-! Grouped prediction bounds on the original history law, L3562–L3567. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

theorem grouped_history (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (p : ℝ≥0) (hp : 2 ≤ p) (A : ℝ) (hA : 0 ≤ A) (Jc : ℝ) (hJc : 1 ≤ Jc) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {k j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β M : ℝ}
      {Cfree : ℕ → Lattice → Lattice → ℝ} {d : ℕ} {Agrid : ℕ → ℝ}
      (X : TorusChain) (D : SpinPredictionData n l g b k) (m : ℕ) (hm : k+m < j),
      X.IsCompatible g j → (∀ i < j, (g i).IsRegular Agrid ∧ 0 < b i) →
      SpinPredictionTests Cfree B j A d D →
      (∀ x, SpinLocalErrors D β X m x p M A) →
      0 ≤ spinNoise (b j) → spinNoise (b (k+m)) ≤ Jc * spinNoise (b j) →
      let μ := X.locHistoryLaw (n := n) g b β j
      (∀ i : Fin j, ∀ x : X.Grp i,
        eLpNorm (CostFixedPrediction.chordVector g i (.inr x)) (p : ℝ≥0∞) μ ≤
          ENNReal.ofReal (Jc * spinNoise (b j))) →
      ∀ c : Lattice →₀ ℝ,
        let i := k+m
        let Γ := spinAncestorMass (X.per i) g k m c
        let a := spinNoise (b i) * Real.sqrt (∑ y, Γ y^2)
        let e := (b i)^(-M) * c.sum (fun _ t => |t|)
        let Δ := fun q : X.LocHistory j n =>
          c.sum fun x a => a • D.defect X m x (q ⟨i,by omega⟩) (q ⟨i+1,by omega⟩)
        SpinLpLe μ p Δ (C*(a+e)) ∧
        ∀ Y : X.Grp j,
          (∀ x ∈ c.support, (X.per j).proj (ancestor g k x (j-k)) = Y) →
          SpinLpLe μ p (fun q => inner ℝ (Δ q) (harmonic l (q ⟨j,by omega⟩ Y)))
            (C*((j-i : ℕ) * spinNoise (b j) * a + e)) := by
  classical
  obtain ⟨C,hC,hgroup⟩ := grouped_level n l hn hl p hp A hA
  obtain ⟨H,hH,hLip,_⟩ := SpinContraction.harmonic_bounds n l (by omega)
  let R := Jc*(1+H)
  have hR : 1 ≤ R := by dsimp [R]; nlinarith
  refine ⟨C*R, by positivity, ?_⟩
  intro k j g b B β M Cfree d Agrid X D m hm hcomp hr hTests hLocal hgj hgi μ hch c i Γ a e Δ
  let ii := stepIndex m hm
  let ν := futureLaw (n := n) X g b β ii
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Agrid b β j X hcomp hr).1
  have hPair := readPair_preserving (n := n) X g b β ii
  have hh := hgroup X D m hm hcomp hr hTests hLocal c
  have ha : 0 ≤ a := by dsimp [a,spinNoise]; positivity
  have he : 0 ≤ e := by
    dsimp [e]
    exact mul_nonneg (Real.rpow_nonneg (hr i hm).2.le _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hunproj := lp_comp hh.1 hPair
  refine ⟨⟨hunproj.1,hunproj.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩, ?_⟩
  · exact le_mul_of_one_le_right (mul_nonneg hC.le (add_nonneg ha he)) hR |>.trans_eq (by ring)
  · intro Y hY
    let atJ : {k : Fin (j+1) // ii.succ ≤ k} := ⟨⟨j,by omega⟩, by
      change k+m+1 ≤ j
      omega⟩
    let E : Future (n := n) X ii → Tensor n l := fun v => harmonic l (v atJ Y : Amb n)
    have hE : Continuous E := (harmonic_continuous_sphere (n := n) (l := l) (by omega)).comp
      ((continuous_apply Y).comp (continuous_apply atJ))
    have hunit (v) : ‖E v‖ ≤ 1 := (HarmonicNorm.proof n l (by omega) hl (v atJ Y)).2.le
    let h := R * ((j-i : ℕ) : ℝ) * spinNoise (b j)
    have hji : (1 : ℝ) ≤ ((j-i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
    have hgi' : spinNoise (b i) ≤ h := by
      refine hgi.trans ?_
      dsimp [h,R]
      nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hJc) hH.le) hgj,
        mul_nonneg (mul_nonneg (zero_le_one.trans hJc) (sub_nonneg.mpr hji)) hgj,
        mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hJc) hH.le) (sub_nonneg.mpr hji)) hgj]
    have hx (x : Lattice) (hx : x ∈ c.support) :
        SpinLpLe ν p (fun q => E q.2 -
          parentAxis (n := n) (l := l) (g := g) (k := k) X m hm x q.2) h := by
      have hZ : Continuous (parentAxis (n := n) (l := l) (g := g) (k := k) X m hm x) :=
        (harmonic_continuous_sphere (n := n) (l := l) (by omega)).comp
          ((continuous_apply _).comp (continuous_apply _))
      apply lp_of_pullback hPair
        ((hE.comp continuous_snd).sub (hZ.comp continuous_snd)).stronglyMeasurable
      have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
      have hp := ancestor_path (k := k) (l := l) hn hl p hp' hcomp (fun i hi => (hr i hi).1.lawful)
        (Jc*spinNoise (b j)) H (mul_nonneg (zero_le_one.trans hJc) hgj)
        hH.le hLip hch x (m+1) (by omega)
      have heq : (fun q : X.LocHistory j n => E (readPair X ii q).2 -
          parentAxis (n := n) (l := l) (g := g) (k := k) X m hm x (readPair X ii q).2) =
        -(fun q => harmonic l (q ⟨k+(m+1),by omega⟩
            ((X.per (k+(m+1))).proj (ancestor g k x (m+1))) : Amb n) -
          harmonic l (q ⟨j,by omega⟩ ((X.per j).proj (ancestor g k x (j-k))) : Amb n)) := by
        funext q
        rw [Pi.neg_apply, neg_sub, hY x hx]
        rfl
      change SpinLpLe μ p (fun q => E (readPair X ii q).2 -
        parentAxis (n := n) (l := l) (g := g) (k := k) X m hm x (readPair X ii q).2) h
      rw [heq]
      refine ⟨hp.1.neg, ?_⟩
      rw [eLpNorm_neg]
      refine hp.2.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [h,R]
      have hj' : ((j-(k+(m+1)) : ℕ) : ℝ) ≤ ((j-i : ℕ) : ℝ) := by
        exact_mod_cast (show j-(k+(m+1)) ≤ j-i by omega)
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hH.le (zero_le_one.trans hJc)) hgj)
          (sub_nonneg.mpr hj'),
        mul_nonneg (mul_nonneg (zero_le_one.trans hJc) hgj) (Nat.cast_nonneg (α := ℝ) (j-i))]
    have hproj := lp_comp (hh.2 E h hE hunit hgi' (by dsimp [h]; positivity) hx) hPair
    refine ⟨hproj.1,hproj.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    change C*(h*a+e) ≤ C*R*((j-i : ℕ)*spinNoise (b j)*a+e)
    dsimp [h]
    nlinarith [mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hR)) he]

end SigmaModel.SpinGrouped

