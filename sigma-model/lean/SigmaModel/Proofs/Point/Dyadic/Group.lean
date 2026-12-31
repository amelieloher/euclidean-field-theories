module

public import SigmaModel.Proofs.Point.Dyadic.LocalErrors
public import SigmaModel.Proofs.Point.Dyadic.History
public import SigmaModel.Proofs.Spin.Grouped.Weak
public import SigmaModel.Proofs.Spin.Grouped.Lp
public import SigmaModel.Proofs.Spin.Prediction.PeriodTests
public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Statements.Point.Return

/-! Grouping the real components of the local defects, L7638–L7643. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.PointDyadic

noncomputable section

variable {n l J i : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}

/-- The two tests at consecutive levels, with their alignment factor. -/
@[expose] def difference (D : SpinPredictionData n l g b 0) (i : ℕ) (x : Lattice)
    (a : Fin l → Fin n) (q : Config (X.Grp i) n × Config (X.Grp (i+1)) n) : ℝ :=
  (D.eval (X.per i) i x q.1 - D.factor i x • D.eval (X.per (i+1)) (i+1) x q.2) a

/-- Two adjacent bounded tests have an integrable, measurable difference. -/
theorem difference_continuous (D : SpinPredictionData n l g b 0) (i : ℕ) (x : Lattice)
    (a : Fin l → Fin n)
    (h₁ : SpinCOne (D.test i x)) (h₂ : SpinCOne (D.test (i+1) x)) :
    Continuous (difference (X := X) D i x a) := by
  have hc (m : ℕ) (hm : SpinCOne (D.test m x)) :
      Continuous (D.eval (X.per m) m x) :=
    (SpinPredictionBounds.continuous_config hm).comp
      (continuous_pi fun _ => continuous_apply _)
  unfold difference
  have hleft : Continuous (fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      D.eval (X.per i) i x q.1) := (hc i h₁).comp continuous_fst
  have hright : Continuous (fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      D.factor i x • D.eval (X.per (i+1)) (i+1) x q.2) :=
    by
      have hR : Continuous (fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
          D.eval (X.per (i+1)) (i+1) x q.2) := (hc (i+1) h₂).comp continuous_snd
      fun_prop
  exact (PiLp.continuous_apply 2 _ a).comp (hleft.sub hright)

/-- The grouped field and residual, pulled back from a pair of adjacent levels. -/
theorem group_defects {I : Type} [Fintype I] (D : SpinPredictionData n l g b 0)
    (a : Fin l → Fin n) (x : I → Lattice) (c w : I → ℝ) {p : ℝ≥0} {M C W : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hW : 0 ≤ W) (hw : ∀ z, |w z| ≤ W * |c z|)
    (hlocal : ∀ z, DefectField g b β D X i (x z) p M C)
    (hcont : ∀ z, Continuous (difference (X := X) D i (x z) a))
    {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hX : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k) (hi : i < J) :
    open Classical in
    let ν := X.locHistoryLaw (n := n) g b β J
    let r := fun q : X.LocHistory J n => (q ⟨i, by omega⟩, q ⟨i+1, by omega⟩)
    let u := fun y : X.Grp i => if ∃ z : I, ∃ v ∈
      spinWindow (ancestor g 0 (x z) i) (6 * spinRadius 1 (b i)), (X.per i).proj v = y
      then C * spinNoise (b i)^2 * W * ∑ z, |c z| *
        spinDecay ((X.per i).dist y ((X.per i).proj (ancestor g 0 (x z) i))) else 0
    ∃ (U : X.LocHistory J n → X.Grp i → Amb n) (f e : X.LocHistory J n → ℝ),
      X.IsLocFuture i U ∧ X.IsLocFuture i f ∧ MemLp f 2 ν ∧
      SpinLpLe ν p e (C * W * (b i)^(-M) * ∑ z, |c z|) ∧
      (∀ h y, ‖U h y‖ ≤ u y) ∧
      (∀ h, SpinWeakDivergence (pointInputLaw X g b β i h)
        (fun q => U (Function.update h ⟨i, by omega⟩ q))
        (fun q => f (Function.update h ⟨i, by omega⟩ q))) ∧
      ∀ h, f h + e h = ∑ z, w z * difference D i (x z) a (r h) := by
  classical
  intro ν r u
  unfold DefectField at hlocal
  choose U e hU he hweak hpoint using hlocal
  let δ (z : I) := difference (X := X) D i (x z) a
  let E (z : I) (h : X.LocHistory J n) := e z (r h) a
  let err (h : X.LocHistory J n) := ∑ z, w z * E z h
  let F (h : X.LocHistory J n) := ∑ z, w z * δ z (r h)
  let field (h : X.LocHistory J n) (y : X.Grp i) := ∑ z, w z • U z (r h) y a
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  have hCn : 0 ≤ C * (b i)^(-M) :=
    mul_nonneg hC (Real.rpow_nonneg (hr i hi).2.le _)
  have hpres := adjacent_preserving (n := n) (β := β) hn hX hr hi
  have hE (z : I) : SpinLpLe ν p (E z) (C * (b i)^(-M)) := by
    have hh := he z
    have hm : StronglyMeasurable (E z) :=
      ((PiLp.continuous_apply 2 _ a).stronglyMeasurable.comp_measurable
        (hh.1.measurable.comp hpres.measurable))
    refine ⟨hm, ?_⟩
    have hx := hh.pullback hpres
    exact (eLpNorm_mono hm.aestronglyMeasurable (fun h => by
      simpa [E, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p := 2) (e z (r h)) a)).trans hx.2
  have herr : SpinLpLe ν p err (C*W*(b i)^(-M)*∑ z, |c z|) := by
    have hh := SpinGrouped.lp_finsetSum (s := Finset.univ) hp'
      (C := fun z => |w z| * (C * (b i)^(-M))) (fun z _ => mul_nonneg (abs_nonneg _) hCn)
      (fun z _ => (hE z).smul (w z))
    apply hh.mono
    calc
      _ ≤ ∑ z, (W * |c z|) * (C * (b i)^(-M)) := by
        exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hw z) hCn
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β J X hX hr).1
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro z _
    exact continuous_const.mul ((hcont z).comp ((continuous_apply _).prodMk
      (continuous_apply _)))
  have hfm : Measurable F := hF.measurable
  have hfield : Measurable field := by
    apply measurable_pi_iff.mpr
    intro y
    apply Finset.measurable_sum
    intro z _
    have hm : Measurable (fun h : X.LocHistory J n => U z (r h) y a) :=
      (measurable_pi_apply a).comp
        ((measurable_pi_apply y).comp ((hU z).measurable.comp hpres.measurable))
    change Measurable (w z • (fun h : X.LocHistory J n => U z (r h) y a))
    exact hm.const_smul _
  have hdep : ∀ h h' : X.LocHistory J n,
      (∀ k : Fin (J+1), i ≤ k.val → h k = h' k) → r h = r h' :=
    fun h h' hh => Prod.ext (hh _ le_rfl) (hh _ (Nat.le_succ i))
  refine ⟨field, F - err, err, ⟨hfield, ?_⟩, ⟨hfm.sub herr.1.measurable, ?_⟩,
    ?_, herr, ?_, ?_, fun h => by simp [F, δ]⟩
  · intro h h' hh
    simp only [field, hdep h h' hh]
  · intro h h' hh
    simp only [Pi.sub_apply, F, err, E, hdep h h' hh]
  · apply MemLp.sub
    · exact hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (show MemLp err (p : ℝ≥0∞) ν from herr.2.trans_lt ENNReal.ofReal_lt_top)
        |>.mono_exponent (by exact_mod_cast hp)
  · intro h y
    unfold u
    split
    · calc
        _ ≤ ∑ z, |w z| * ‖U z (r h) y a‖ := by
          simpa [field, norm_smul, Real.norm_eq_abs] using
            norm_sum_le Finset.univ (fun z => w z • U z (r h) y a)
        _ ≤ ∑ z, (W * |c z|) * (C * spinNoise (b i)^2 *
            spinDecay ((X.per i).dist y ((X.per i).proj (ancestor g 0 (x z) i)))) := by
          gcongr with z
          · exact hw z
          · exact (hpoint z y (r h).1 (r h).2 a).2
        _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    · rename_i hnots
      have hz (z : I) : U z (r h) y a = 0 :=
        (hpoint z y (r h).1 (r h).2 a).1 (fun hh => hnots ⟨z, hh⟩)
      simp [field, hz]
  · intro h
    have hnext : (⟨i+1, by omega⟩ : Fin (J+1)) ≠ ⟨i, by omega⟩ := by
      intro h'
      have he : i+1 = i := congrArg Fin.val h'
      omega
    have hread (q : Config (X.Grp i) n) :
        r (Function.update h ⟨i, by omega⟩ q) = (q, (r h).2) := by
      simp [r, hnext]
    have hh := SpinWeakDivergence.sum Finset.univ
      (fun z _ => (hweak z (r h).2 a).smul (w z))
    rw [pointInputLaw, dite_eq_left hi]
    convert hh using 1
    · funext q y
      simp [field, hread, Finset.sum_apply]
    · funext q
      simp [F, err, E, hread, δ, difference, Finset.sum_sub_distrib, mul_sub]

end

end SigmaModel.PointDyadic

