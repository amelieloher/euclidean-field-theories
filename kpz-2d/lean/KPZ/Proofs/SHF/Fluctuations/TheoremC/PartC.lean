module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.Parts
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Units
public import KPZ.Proofs.SHF.Fluctuations.Removal.Ends
public import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.Transfer.Box
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.SHF.KernelLimit.All
import KPZ.Proofs.Foundations.Additivity.Weight

/-!
# Theorem C(c) of the SHF paper: other smoothing times

Source: `paper-shf/sections/06-fluctuations.tex:31-35` (proof of Theorem C(c)); statement
`01-introduction.tex:203`.

"(c) By (e.reduce) we may take `θ = θ_*`, so that `R_* = 1`. For the equation in units of `R_*`
with `v ≤ 1`, the gains `G^b_{0,T}(0,0)` and `G_T` are the gains `G^I_{0,T}[δ_0 ⊗ δ_0]` with
`I = [b, T-b]` and `I = [1, T-1]`. By Lemma 6.1 at both ends,
`‖G^b_{0,T}(0,0) - G_T‖_p ≤ C(p)(1 + log_+(1/b) + b 1_{b>1})` (`T > 2 max(b,1)`). By Lemma 2.3(c)
the pair converges in law to `(G^{θ_*,b}_{0,T}(0,0), G^*_T)` as `v → 0`, and the norm in `L^p` of
the difference is lower semicontinuous for the convergence in law."

Lean form.
* `ends_small`, `ends_large`, `ends`: the removals at both ends, at strength `v` (the chains
  `KPZ.SHF.RemovalChain.left_small` etc. of Lemma 6.1); the two removed sets differ from the
  target set by two points, which does not change the gain (`gainOf_congr_ae`). The constant is
  `C(p) = 4 C₁(p)`, `C₁(p) = RemovalChain.oneConst η 1 p`.
* `partC_ref`: for a reference limit point, by the joint law of the two gains (Lemma 2.3(c),
  `kernelLimit_partFunctions`, evaluated at `(0,0)`) and Fatou's lemma in law
  (`Transfer.LawConv.lintegral_le`).
* `partC`: for a θ-limit point `dilate R_* Z₀`, by the change of units.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

open RemovalChain

/-- The reference cutoff lies in the window `𝔉(1)` for `0 < v ≤ 1` (a copy of
`KPZ.SHF.window_refCutoff`, which is not exported). -/
theorem window_one {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : Window 1 (refCutoff v) v where
  d_pos := Real.exp_pos _
  v_pos := hv
  v_le := hv1
  log_le := by
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [refCutoff, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith

/-- Two sets that differ by at most two points. -/
theorem ae_eq_of_diff_subset {A B : Set ℝ} {a c : ℝ} (h1 : A \ B ⊆ {a, c}) (h2 : B ⊆ A) :
    A =ᵐ[volume] B :=
  ae_eq_set.2 ⟨measure_mono_null h1 ((Set.toFinite _).measure_zero _),
    by rw [sdiff_eq_empty.2 h2]; exact measure_empty⟩

section Ends

variable {η : Mollifier} {V' d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- Sets of times that agree almost everywhere on `[s, t]` give the same gain. -/
theorem gainOf_congr_ae (hW : Window V' d v) {I I' : Set ℝ} (hI : MeasurableSet I)
    (hI' : MeasurableSet I') (s t : ℝ) (μ : Measure (Plane × Plane))
    (hae : I ∩ Icc s t =ᵐ[volume] I' ∩ Icc s t) :
    gainOf η d v ξ I s t μ = gainOf η d v ξ I' s t μ := by
  funext ω
  have hw : ∀ X, weight η d v ξ (I ∩ Icc s t) X ω = weight η d v ξ (I' ∩ Icc s t) X ω :=
    fun X => Foundations.Additivity.weight_eq_of_ae η hW.d_pos hW.v_pos.le (by simp)
      (hI.inter measurableSet_Icc) (hI'.inter measurableSet_Icc)
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top) hae X ω
  simp only [gainOf, mass, hw]

theorem smoothedGain_eq_gainOf (c T : ℝ) :
    smoothedGain η d v ξ c 0 T 0 0 =
      gainOf η d v ξ (Icc (0 + c) (T - c)) 0 T (Measure.dirac ((0 : Plane), (0 : Plane))) :=
  rfl

/-- **Both ends, `0 < b < 1`.** -/
theorem ends_small (hW : Window 1 d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {b T p : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hT : 2 < T) (hp : 1 ≤ p) :
    eLpNorm (fun ω => smoothedGain η d v ξ b 0 T 0 0 ω - smoothedGain η d v ξ 1 0 T 0 0 ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (2 * oneConst η 1 p * (1 + Real.log (1 / b))) := by
  set μ : Measure (Plane × Plane) := Measure.dirac ((0 : Plane), (0 : Plane))
  set I := Icc (0 + b) (T - b)
  set I₁ := I \ Ioo (0 + b) (0 + 1)
  have hI : MeasurableSet I := measurableSet_Icc
  have hIb : Bornology.IsBounded I := Metric.isBounded_Icc _ _
  have h1 := left_small (μ := μ) (η := η) (P := P) le_rfl hW hξ hI hIb (s := 0) (t := T)
    (by linarith) hb0 hb1 hp
  have h2 := right_small (μ := μ) (η := η) (P := P) (I := I₁) le_rfl hW hξ (hI.diff measurableSet_Ioo)
    (hIb.subset sdiff_subset) (s := 0) (t := T) (by linarith) hb0 hb1 hp
  have h3 : gainOf η d v ξ (I₁ \ Ioo (T - 1) (T - b)) 0 T μ =
      gainOf η d v ξ (Icc (0 + 1) (T - 1)) 0 T μ := by
    refine gainOf_congr_ae hW ((hI.diff measurableSet_Ioo).diff measurableSet_Ioo)
      measurableSet_Icc 0 T μ (ae_eq_of_diff_subset (a := b) (c := T - b) ?_ ?_)
    · intro x hx
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
      rcases eq_or_ne x b with e | e
      · exact Or.inl e
      rcases eq_or_ne x (T - b) with e' | e'
      · exact Or.inr e'
      exfalso
      have h1' : b ≤ x := by linarith
      have hx1 : 1 ≤ x := by
        by_contra hc
        exact h3 ⟨by linarith [lt_of_le_of_ne h1' (Ne.symm e)], by linarith⟩
      have hx2 : x ≤ T - 1 := by
        by_contra hc
        exact h4 ⟨by linarith, lt_of_le_of_ne h2 e'⟩
      exact h6 ⟨⟨by linarith, hx2⟩, h5⟩
    · rintro x ⟨⟨h1, h2⟩, h5⟩
      exact ⟨⟨⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩,
        fun h => by linarith [h.1]⟩, h5⟩
  rw [smoothedGain_eq_gainOf, smoothedGain_eq_gainOf, ← h3]
  have hsplit : (fun ω => gainOf η d v ξ I 0 T μ ω -
      gainOf η d v ξ (I₁ \ Ioo (T - 1) (T - b)) 0 T μ ω) =
      (fun ω => gainOf η d v ξ I 0 T μ ω - gainOf η d v ξ I₁ 0 T μ ω) +
      (fun ω => gainOf η d v ξ I₁ 0 T μ ω - gainOf η d v ξ (I₁ \ Ioo (T - 1) (T - b)) 0 T μ ω) := by
    funext ω; simp only [Pi.add_apply]; ring
  rw [hsplit]
  refine (eLpNorm_add_le (by simpa using hp)).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  have hl : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [le_div_iff₀ hb0]; linarith)
  rw [← ENNReal.ofReal_add (by positivity [oneConst_pos η 1 p])
    (by positivity [oneConst_pos η 1 p])]
  ring_nf

/-- **Both ends, `b > 1`.** -/
theorem ends_large (hW : Window 1 d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {b T p : ℝ}
    (hb : 1 < b) (hT : 2 * b < T) (hp : 1 ≤ p) :
    eLpNorm (fun ω => smoothedGain η d v ξ b 0 T 0 0 ω - smoothedGain η d v ξ 1 0 T 0 0 ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (4 * oneConst η 1 p * b) := by
  set μ : Measure (Plane × Plane) := Measure.dirac ((0 : Plane), (0 : Plane))
  set I := Icc (0 + 1) (T - 1)
  set I₁ := I \ Ioo (0 + 1) (0 + b)
  have hI : MeasurableSet I := measurableSet_Icc
  have hIb : Bornology.IsBounded I := Metric.isBounded_Icc _ _
  have h1 := left_large (μ := μ) (η := η) (P := P) le_rfl hW hξ hI hIb (s := 0) (t := T) hb
    (by linarith) hp
  have h2 := right_large (μ := μ) (η := η) (P := P) (I := I₁) le_rfl hW hξ (hI.diff measurableSet_Ioo)
    (hIb.subset sdiff_subset) (s := 0) (t := T) hb (by linarith) hp
  have h3 : gainOf η d v ξ (I₁ \ Ioo (T - b) (T - 1)) 0 T μ =
      gainOf η d v ξ (Icc (0 + b) (T - b)) 0 T μ := by
    refine gainOf_congr_ae hW ((hI.diff measurableSet_Ioo).diff measurableSet_Ioo)
      measurableSet_Icc 0 T μ (ae_eq_of_diff_subset (a := 1) (c := T - 1) ?_ ?_)
    · intro x hx
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
      rcases eq_or_ne x 1 with e | e
      · exact Or.inl e
      rcases eq_or_ne x (T - 1) with e' | e'
      · exact Or.inr e'
      exfalso
      have h1' : 1 ≤ x := by linarith
      have hx1 : b ≤ x := by
        by_contra hc
        exact h3 ⟨by linarith [lt_of_le_of_ne h1' (Ne.symm e)], by linarith⟩
      have hx2 : x ≤ T - b := by
        by_contra hc
        exact h4 ⟨by linarith, lt_of_le_of_ne h2 e'⟩
      exact h6 ⟨⟨by linarith, hx2⟩, h5⟩
    · rintro x ⟨⟨h1, h2⟩, h5⟩
      exact ⟨⟨⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩,
        fun h => by linarith [h.1]⟩, h5⟩
  rw [smoothedGain_eq_gainOf, smoothedGain_eq_gainOf, ← h3]
  have hsplit : (fun ω => gainOf η d v ξ (I₁ \ Ioo (T - b) (T - 1)) 0 T μ ω -
      gainOf η d v ξ I 0 T μ ω) =
      -((fun ω => gainOf η d v ξ I 0 T μ ω - gainOf η d v ξ I₁ 0 T μ ω) +
      (fun ω => gainOf η d v ξ I₁ 0 T μ ω -
        gainOf η d v ξ (I₁ \ Ioo (T - b) (T - 1)) 0 T μ ω)) := by
    funext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
  rw [hsplit, eLpNorm_neg]
  refine (eLpNorm_add_le (by simpa using hp)).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  have := oneConst_pos η 1 p
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

/-- **Both ends**: `‖G^b_{0,T}(0,0) - G^1_{0,T}(0,0)‖_p ≤ C(p)(1 + log_+(1/b) + b 1_{b>1})`. -/
theorem ends (hW : Window 1 d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {b T p : ℝ} (hb : 0 < b)
    (hT : 2 * max b 1 < T) (hp : 1 ≤ p) :
    eLpNorm (fun ω => smoothedGain η d v ξ b 0 T 0 0 ω - smoothedGain η d v ξ 1 0 T 0 0 ω)
      (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (4 * oneConst η 1 p *
        (1 + max (Real.log (1 / b)) 0 + if 1 < b then b else 0)) := by
  have hC := oneConst_pos η 1 p
  have hm : 0 ≤ max (Real.log (1 / b)) 0 := le_max_right _ _
  rcases lt_trichotomy b 1 with h | rfl | h
  · have hT' : 2 < T := by have := le_max_right b 1; linarith
    refine (ends_small hW hξ hb h hT' hp).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [ite_eq_right_iff.2 fun h1 => absurd h1 (by linarith)]
    have := le_max_left (Real.log (1 / b)) 0
    nlinarith
  · simp only [sub_self]
    rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, eLpNorm_zero]
    exact zero_le
  · have hT' : 2 * b < T := by have := le_max_left b 1; linarith
    refine (ends_large hW hξ h hT' hp).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [ite_eq_left_iff.2 fun h1 => absurd h h1]
    nlinarith

end Ends

/-- `‖f‖_p ≤ K` in terms of `∫ |f|^p`. -/
theorem eLpNorm_le_iff {W : Type} [MeasurableSpace W] {Q : Measure W} {f : W → ℝ} {p K : ℝ}
    (hf : AEStronglyMeasurable f Q) (hp : 1 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) Q ≤ ENNReal.ofReal K ↔
      ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂Q ≤ ENNReal.ofReal K ^ p := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top hf, eLpNorm',
    ENNReal.toReal_ofReal hp0.le]
  have h : ∀ ω, ‖f ω‖ₑ ^ p = ENNReal.ofReal (|f ω| ^ p) := fun ω => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  simp_rw [h]
  constructor
  · intro hle
    calc ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂Q
        = ((∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂Q) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal K ^ p := ENNReal.rpow_le_rpow hle hp0.le
  · intro hle
    calc (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂Q) ^ (1 / p)
        ≤ (ENNReal.ofReal K ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hle (by positivity)
      _ = ENNReal.ofReal K := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The smoothing triple `(b, 0, T)`. -/
def tripleAt (b T : ℝ) (hb : 0 < b) (hT : 2 * b < T) : SmoothingTriple :=
  ⟨(b, 0, T), hb, by rw [zero_add]; exact hT⟩

/-- **Theorem C(c) for a reference limit point.** -/
theorem partC_ref {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (h : Transfer.RefSeqLimit η v N P Z₀) {b T p : ℝ} (hb : 0 < b) (hT : 2 * max b 1 < T)
    (hp : 1 ≤ p) :
    eLpNorm (fun ω => flowGain Z₀ b 0 T 0 0 ω - flowGain Z₀ 1 0 T 0 0 ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (4 * oneConst η 1 p *
        (1 + max (Real.log (1 / b)) 0 + if 1 < b then b else 0)) := by
  have hTb : 2 * b < T := by have := le_max_left b 1; linarith
  have hT1 : 2 * 1 < T := by have := le_max_right b 1; linarith
  set qb := tripleAt b T hb hTb
  set q1 := tripleAt 1 T one_pos hT1
  have hTD := kernelLimit_partFunctions.2 η v h.1 h.2.1 N Ω P Z₀ h.2.2.1 h.2.2.2 2 0
    ![qb, q1] Fin.elim0
  have hL := (Transfer.LawConv.of_tendstoInDistribution hTD).comp
    (g := fun w : (Fin 2 → KernelSlice) × (Fin 0 → ℝ) =>
      (w.1 0 ((0 : Plane), (0 : Plane)), w.1 1 ((0 : Plane), (0 : Plane))))
    (((continuous_eval_const _).comp ((continuous_apply 0).comp continuous_fst)).prodMk
      ((continuous_eval_const _).comp ((continuous_apply 1).comp continuous_fst)))
  have hL' : Transfer.LawConv N.P
      (fun k ω => (smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) b 0 T 0 0 ω,
        smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) 1 0 T 0 0 ω)) P
      (fun ω => (flowGain Z₀ b 0 T 0 0 ω, flowGain Z₀ 1 0 T 0 0 ω)) := by
    refine hL.congr_ae (fun k => ?_) ?_
    · have hcont : ∀ q : SmoothingTriple, ∀ ω ∈ goodSet (seqFlow η v N k) q,
          Continuous fun z : Plane × Plane => smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
            q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω := fun q ω hω => by
        have heq : (fun z : Plane × Plane => smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
            q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω) = fun z =>
            flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω := funext fun z =>
          smoothedGain_eq_flowGain η (Real.exp_pos _) (h.1 k).le le_top
            (N.white k).toIsWhiteNoise q.2.1 q.2.2 z.1 z.2 ω
        rw [heq]
        exact continuous_flowGain_of_good hω
      filter_upwards [ae_mem_goodSet_seqFlow η v h.1 N k qb,
        ae_mem_goodSet_seqFlow η v h.1 N k q1] with ω h1 h2
      exact Prod.ext (sliceOf_apply (hcont qb ω h1) _) (sliceOf_apply (hcont q1 ω h2) _)
    · filter_upwards [Transfer.ae_continuous_flowGain kernelLimit_partFunctions
        h.isRefLimitPoint qb, Transfer.ae_continuous_flowGain kernelLimit_partFunctions
        h.isRefLimitPoint q1] with ω h1 h2
      exact Prod.ext (sliceOf_apply h1 _) (sliceOf_apply h2 _)
  have hp0 : 0 < p := by linarith
  have hY : AEMeasurable (fun ω => (flowGain Z₀ b 0 T 0 0 ω, flowGain Z₀ 1 0 T 0 0 ω)) P :=
    ((Transfer.measurable_flowGain h.2.2.1 b 0 T 0 0).prodMk
      (Transfer.measurable_flowGain h.2.2.1 1 0 T 0 0)).aemeasurable
  rw [eLpNorm_le_iff (f := fun ω => flowGain Z₀ b 0 T 0 0 ω - flowGain Z₀ 1 0 T 0 0 ω) ((Transfer.measurable_flowGain h.2.2.1 b 0 T 0 0).sub
    (Transfer.measurable_flowGain h.2.2.1 1 0 T 0 0)).aestronglyMeasurable hp]
  refine hL'.lintegral_le hY (f := fun w : ℝ × ℝ => |w.1 - w.2| ^ p)
    ((continuous_fst.sub continuous_snd).abs.rpow_const fun _ => Or.inr hp0.le)
    (fun _ => by positivity) ?_
  filter_upwards [h.eventually_le_one] with k hk
  have hm := fun c => Transfer.measurable_smoothedGain (η := η) (Real.exp_pos (-(2 * Real.pi / v k)))
    (h.1 k).le (N.white k).toIsWhiteNoise (b := c) (show (0 : ℝ) < T by linarith) 0 0
  exact (eLpNorm_le_iff (f := fun ω =>
      smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) b 0 T 0 0 ω -
        smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) 1 0 T 0 0 ω)
    ((hm b).sub (hm 1)).aestronglyMeasurable hp).1
    (ends (window_one (h.1 k) hk) (N.white k) hb hT hp)

/-- **Theorem C(c)**, with `C(p) = 4 C₁(p)`. -/
theorem partC (η : Mollifier) : PartC η (fun p => 4 * oneConst η 1 p) := by
  intro θ Ω _ P _ Z hZ R2 b T p hb hT hp
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  obtain ⟨v, N, hseq⟩ := Transfer.exists_refSeqLimit hZ₀
  set R := unitLength η θ
  have hR : 0 < R := unitLength_pos η θ
  have hR2 : 0 < R ^ 2 := by positivity
  have hT' : 2 * max (b / R ^ 2) 1 < T / R ^ 2 := by
    have hmax : max (b / R ^ 2) 1 = max b (R ^ 2) / R ^ 2 := by
      rw [← max_div_div_right hR2.le, div_self hR2.ne']
    rw [hmax, ← mul_div_assoc, div_lt_div_iff_of_pos_right hR2]
    exact hT
  have h := partC_ref hseq (div_pos hb hR2) hT' hp
  show eLpNorm (fun ω => flowGain (dilate R Z₀) b 0 T 0 0 ω -
      flowGain (dilate R Z₀) (R ^ 2) 0 T 0 0 ω) (ENNReal.ofReal p) P ≤ _
  rw [flowGain_dilate Z₀ hR hb, flowGain_dilate_one Z₀ hR, zero_div, smul_zero]
  refine h.trans (le_of_eq ?_)
  have h1 : (1 : ℝ) / (b / R ^ 2) = R ^ 2 / b := one_div_div _ _
  have h2 : (1 < b / R ^ 2) ↔ R ^ 2 < b := one_lt_div hR2
  simp only [h1, h2]
  try rfl

end KPZ.SHF.TheoremCProof
