module

public import SigmaModel.Proofs.Cal.EntropyTransfer.Disintegration
public import SigmaModel.Proofs.Entropy.Windows.EventCount
public import SigmaModel.Proofs.Entropy.Windows.Square
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Restoring windows of a forward step under a change of law
Used for `CalEntropyTransfer` and `CalEntropyChordTransfer`, P2:L4780–4801. A coupling of the
reference output with independent restricted windows, whose errors are exponentially small on
every subfamily, gives under every law `T ≪ P` of finite entropy the mean distance to the local
kernels.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

/-- Jensen's inequality for the square, without measurability. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  obtain ⟨g, hg, hgf, he⟩ := exists_measurable_le_lintegral_eq μ f
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hg.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const, measure_univ, ENNReal.rpow_two, one_pow,
    ENNReal.one_rpow] at h
  rw [he]
  refine (pow_le_pow_left₀ zero_le h 2).trans ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
  exact lintegral_mono fun x => pow_le_pow_left₀ zero_le (hgf x) 2

section Windows

variable {Ω W V O I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  [MeasurableSpace V] [MeasurableSpace O] [Fintype I]
  {X Y : I → Type*} [∀ a, MeasurableSpace (X a)] [∀ a, StandardBorelSpace (X a)]
  [∀ a, Nonempty (X a)] [∀ a, MeasurableSpace (Y a)]

omit [∀ a, Nonempty (X a)] in
/-- The restricted outputs replace the outputs under the changed law at the price of the entropy
and of the errors, by the exponential counting of the errors, P2:L4782–4791. -/
theorem mismatch_sum (T : Measure Ω) [IsProbabilityMeasure T]
    (Pμ : Measure (Ω × (∀ a, X a))) [IsProbabilityMeasure Pμ]
    (Tμ : Measure (Ω × (∀ a, X a))) [IsProbabilityMeasure Tμ] (hfst : Tμ.map Prod.fst = T)
    (hfin : klDiv Tμ Pμ ≠ ∞)
    {w : Ω → W} (hw : Measurable w) {out : Ω → O} (hout : Measurable out)
    {read : ∀ a, O → X a} (hread : ∀ a, Measurable (read a))
    {keep : ∀ a, W → Y a} (hkeep : ∀ a, Measurable (keep a))
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hev : ∀ J : Finset I, Pμ.real (⋂ a ∈ J, {q | read a (out q.1) ≠ q.2 a}) ≤ p ^ J.card) :
    ∑ a, (Bg.tv (T.map (fun z => (keep a (w z), read a (out z))))
        (Tμ.map (fun q => (keep a (w q.1), q.2 a)))).toReal ≤
      Real.sqrt (Fintype.card I * (klDiv Tμ Pμ).toReal) + 2 * Fintype.card I * p := by
  have hMis : ∀ a, MeasurableSet {q : Ω × (∀ a, X a) | read a (out q.1) ≠ q.2 a} := fun a =>
    (measurableSet_eq_fun ((hread a).comp (hout.comp measurable_fst))
      ((measurable_pi_apply a).comp measurable_snd)).compl
  have hcount := EntropyEventCount.proof (Ω × (∀ a, X a)) I Tμ Pμ
    (fun a => {q | read a (out q.1) ≠ q.2 a}) p hp hp1 hMis hfin hev
  have hstep : ∀ a, (Bg.tv (T.map (fun z => (keep a (w z), read a (out z))))
      (Tμ.map (fun q => (keep a (w q.1), q.2 a)))).toReal ≤
      Tμ.real {q | read a (out q.1) ≠ q.2 a} := by
    intro a
    have hf : Measurable (fun z => (keep a (w z), read a (out z))) :=
      ((hkeep a).comp hw).prodMk ((hread a).comp hout)
    have hf1 : Measurable (fun q : Ω × (∀ a, X a) => (keep a (w q.1), read a (out q.1))) :=
      hf.comp measurable_fst
    have hf2 : Measurable (fun q : Ω × (∀ a, X a) => (keep a (w q.1), q.2 a)) :=
      (((hkeep a).comp hw).comp measurable_fst).prodMk
        ((measurable_pi_apply a).comp measurable_snd)
    have e : T.map (fun z => (keep a (w z), read a (out z))) =
        Tμ.map (fun q => (keep a (w q.1), read a (out q.1))) := by
      rw [← hfst, Measure.map_map hf measurable_fst]
      rfl
    rw [e]
    refine ENNReal.toReal_mono (measure_ne_top _ _)
      ((tv_map_le_ne Tμ hf1 hf2).trans (measure_mono ?_))
    intro q hq h
    exact hq (Prod.ext rfl h)
  have hKL0 : 0 ≤ (klDiv Tμ Pμ).toReal := ENNReal.toReal_nonneg
  have he : Real.exp 1 - 1 ≤ 2 := by
    have := Real.exp_one_lt_d9
    linarith
  have hcp : 0 ≤ (Fintype.card I : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  have ha := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hstep a).trans hcount
  have hb : ∑ a, (Bg.tv (T.map (fun z => (keep a (w z), read a (out z))))
      (Tμ.map (fun q => (keep a (w q.1), q.2 a)))).toReal ≤ Fintype.card I := by
    refine (Finset.sum_le_sum fun a _ => (hstep a).trans measureReal_le_one).trans ?_
    simp
  have hc : (Fintype.card I : ℝ) * (Real.exp 1 - 1) * p ≤ 2 * Fintype.card I * p := by
    nlinarith
  rcases le_total (klDiv Tμ Pμ).toReal (Fintype.card I) with h | h
  · have : (klDiv Tμ Pμ).toReal ≤ Real.sqrt (Fintype.card I * (klDiv Tμ Pμ).toReal) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right h hKL0
    linarith
  · have : (Fintype.card I : ℝ) ≤ Real.sqrt (Fintype.card I * (klDiv Tμ Pμ).toReal) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    linarith

/-- Under the changed law the restricted outputs are, in mean, close to the product of the local
kernels: the chain rule, Pinsker and Cauchy–Schwarz, P2:L4793. -/
theorem conditional_sum (T P : Measure Ω) [IsProbabilityMeasure T] [IsProbabilityMeasure P]
    (Pμ : Measure (Ω × (∀ a, X a))) [IsProbabilityMeasure Pμ]
    (Tμ : Measure (Ω × (∀ a, X a))) [IsProbabilityMeasure Tμ] (hfst : Tμ.map Prod.fst = T)
    (hfin : klDiv Tμ Pμ ≠ ∞)
    {w : Ω → W} (hw : Measurable w) {v : W → V} (hv : Measurable v)
    (κ : ∀ a, Kernel V (X a)) [∀ a, IsMarkovKernel (κ a)]
    (K : Kernel V (∀ a, X a)) [IsMarkovKernel K] (hK : ∀ x, K x = Measure.pi fun a => κ a x)
    (href : Pμ.map (fun q => (w q.1, q.2)) = P.map w ⊗ₘ K.comap v hv)
    {keep : ∀ a, W → Y a} (hkeep : ∀ a, Measurable (keep a)) :
    ∑ a, (Bg.tv (Tμ.map (fun q => (keep a (w q.1), q.2 a)))
        (lift (κ a) ∘ₘ T.map (fun z => (keep a (w z), v (w z))))).toReal ≤
      Real.sqrt (Fintype.card I * (klDiv Tμ Pμ).toReal) := by
  have hw2 : Measurable (fun q : Ω × (∀ a, X a) => (w q.1, q.2)) :=
    (hw.comp measurable_fst).prodMk measurable_snd
  have hTw := isProbabilityMeasure_map' T hw
  have hPw := isProbabilityMeasure_map' P hw
  have hTμw := isProbabilityMeasure_map' Tμ hw2
  obtain ⟨ζ, hζm, hζ⟩ : ∃ ζ : Kernel W (∀ a, X a),
      IsMarkovKernel ζ ∧ T.map w ⊗ₘ ζ = Tμ.map (fun q => (w q.1, q.2)) := by
    refine ⟨(Tμ.map (fun q => (w q.1, q.2))).condKernel, inferInstance, ?_⟩
    have h : (Tμ.map (fun q => (w q.1, q.2))).fst = T.map w := by
      change (Tμ.map (fun q => (w q.1, q.2))).map Prod.fst = _
      rw [Measure.map_map measurable_fst hw2, ← hfst, Measure.map_map hw measurable_fst]
      rfl
    rw [← h]
    exact Measure.disintegrate _ _
  have hζa : ∀ a, IsMarkovKernel (ζ.map (fun x => x a)) := fun a =>
    Kernel.IsMarkovKernel.map _ (measurable_pi_apply a)
  have hstep : ∀ a, Bg.tv (Tμ.map (fun q => (keep a (w q.1), q.2 a)))
      (lift (κ a) ∘ₘ T.map (fun z => (keep a (w z), v (w z)))) ≤
      ∫⁻ x, Bg.tv ((ζ.map (fun y => y a)) x) ((κ a).comap v hv x) ∂T.map w := by
    intro a
    have hk : Measurable (fun p : W × X a => (keep a p.1, p.2)) :=
      ((hkeep a).comp measurable_fst).prodMk measurable_snd
    have hm : Measurable (Prod.map (id : W → W) (fun y : ∀ a, X a => y a)) :=
      measurable_id.prodMap (measurable_pi_apply a)
    have e1 : Tμ.map (fun q => (keep a (w q.1), q.2 a)) =
        (T.map w ⊗ₘ ζ.map (fun y => y a)).map (fun p => (keep a p.1, p.2)) := by
      rw [Measure.compProd_map (measurable_pi_apply a), hζ, Measure.map_map hm hw2,
        Measure.map_map hk (hm.comp hw2)]
      rfl
    have e2 : lift (κ a) ∘ₘ T.map (fun z => (keep a (w z), v (w z))) =
        (T.map w ⊗ₘ (κ a).comap v hv).map (fun p => (keep a p.1, p.2)) := by
      rw [← lift_bind (T.map w) (κ a) (hkeep a) hv,
        Measure.map_map ((hkeep a).prodMk hv) hw]
      rfl
    rw [e1, e2]
    have := hζa a
    exact (Bg.TotalVariation.map _ _ hk).trans (tv_compProd_le _ _ _)
  have hsquare := EntropyWindowSquare.proof W I X (T.map w) (P.map w) ζ (K.comap v hv)
    (fun a => (κ a).comap v hv) (fun x => hK (v x))
  have hdata : klDiv (T.map w ⊗ₘ ζ) (P.map w ⊗ₘ K.comap v hv) ≤ klDiv Tμ Pμ := by
    rw [hζ, ← href]
    exact klDiv_map_le _ _ hw2
  set d : I → ℝ≥0∞ := fun a =>
    ∫⁻ x, Bg.tv ((ζ.map (fun y => y a)) x) ((κ a).comap v hv x) ∂T.map w with hd
  have hd1 : ∀ a, d a ≠ ∞ := by
    intro a
    have := hζa a
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun x =>
      tv_le_one_of_prob _ _).trans ?_)
    simp
  have hsq : 2 * ∑ a, d a ^ 2 ≤ klDiv Tμ Pμ := by
    refine le_trans ?_ (hsquare.trans hdata)
    gcongr with a
    exact sq_lintegral_le _ _
  have hsqR : 2 * ∑ a, (d a).toReal ^ 2 ≤ (klDiv Tμ Pμ).toReal := by
    have h := ENNReal.toReal_mono hfin hsq
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun a _ => ENNReal.pow_ne_top (hd1 a)),
      ENNReal.toReal_ofNat] at h
    simpa only [ENNReal.toReal_pow] using h
  have hsum : ∑ a, (d a).toReal ≤ Real.sqrt (Fintype.card I * (klDiv Tμ Pμ).toReal) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => (d a).toReal)
    rw [Finset.card_univ] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 0 ≤ ∑ a, (d a).toReal ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine (Finset.sum_le_sum fun a _ => ?_).trans hsum
  exact ENNReal.toReal_mono (hd1 a) (hstep a)

/-- The mean distance of the outputs on the windows to the local kernels, under any law `T ≪ P`
of finite entropy, from a coupling with independent restricted outputs whose errors have
probability `p ^ (number of windows)` on every subfamily, P2:L4780–4801. -/
theorem coupled_error
    (P T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure T]
    (hkl : klDiv T P ≠ ∞)
    {w : Ω → W} (hw : Measurable w) {v : W → V} (hv : Measurable v)
    {out : Ω → O} (hout : Measurable out)
    (K0 : Kernel V O) [IsMarkovKernel K0]
    (hK0 : P.map (fun z => (w z, out z)) = P.map w ⊗ₘ K0.comap v hv)
    {read : ∀ a, O → X a} (hread : ∀ a, Measurable (read a))
    (κ : ∀ a, Kernel V (X a)) [∀ a, IsMarkovKernel (κ a)]
    (K : Kernel V (∀ a, X a)) [IsMarkovKernel K] (hK : ∀ x, K x = Measure.pi fun a => κ a x)
    (μ : Measure ((V × O) × (∀ a, X a))) [IsProbabilityMeasure μ]
    (h1 : μ.map Prod.fst = P.map (fun z => (v (w z), out z)))
    (h2 : μ.map (fun z => (z.1.1, z.2)) = P.map (fun z => v (w z)) ⊗ₘ K)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hev : ∀ J : Finset I, μ.real (⋂ a ∈ J, {z | read a z.1.2 ≠ z.2 a}) ≤ p ^ J.card)
    {keep : ∀ a, W → Y a} (hkeep : ∀ a, Measurable (keep a)) :
    ∑ a, (Bg.tv (T.map (fun z => (keep a (w z), read a (out z))))
        (lift (κ a) ∘ₘ T.map (fun z => (keep a (w z), v (w z))))).toReal ≤
      2 * Real.sqrt (Fintype.card I * (klDiv T P).toReal) + 2 * Fintype.card I * p := by
  obtain ⟨g, hg, hgdef⟩ : ∃ g : Ω → V × O, Measurable g ∧ g = fun z => (v (w z), out z) :=
    ⟨_, (hv.comp hw).prodMk hout, rfl⟩
  obtain ⟨C, hCm, hμ⟩ : ∃ C : Kernel (V × O) (∀ a, X a),
      IsMarkovKernel C ∧ P.map g ⊗ₘ C = μ := by
    refine ⟨μ.condKernel, inferInstance, ?_⟩
    have h : μ.fst = P.map g := hgdef ▸ h1
    rw [← h]
    exact Measure.disintegrate _ _
  have hA : (P ⊗ₘ C.comap g hg).map (fun q => (g q.1, q.2)) = μ :=
    (map_compProd_comap P hg C).trans hμ
  have hF : Measurable (fun q : Ω × (∀ a, X a) => (g q.1, q.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  have hKL : klDiv (T ⊗ₘ C.comap g hg) (P ⊗ₘ C.comap g hg) = klDiv T P :=
    klDiv_compProd_left _ _ _
  have hfin : klDiv (T ⊗ₘ C.comap g hg) (P ⊗ₘ C.comap g hg) ≠ ∞ := hKL ▸ hkl
  have hfst : (T ⊗ₘ C.comap g hg).map Prod.fst = T := Measure.fst_compProd _ _
  have hev' : ∀ J : Finset I, (P ⊗ₘ C.comap g hg).real
      (⋂ a ∈ J, {q | read a (out q.1) ≠ q.2 a}) ≤ p ^ J.card := by
    intro J
    refine le_of_eq_of_le ?_ (hev J)
    have hm : MeasurableSet (⋂ a ∈ J, {z : (V × O) × (∀ a, X a) | read a z.1.2 ≠ z.2 a}) :=
      J.measurableSet_biInter fun a _ =>
        (measurableSet_eq_fun ((hread a).comp measurable_fst.snd)
          ((measurable_pi_apply a).comp measurable_snd)).compl
    conv_rhs => rw [← hA]
    rw [map_measureReal_apply hF hm]
    congr 1
    simp only [Set.preimage_iInter, hgdef]
    rfl
  have href : (P ⊗ₘ C.comap g hg).map (fun q => (w q.1, q.2)) = P.map w ⊗ₘ K.comap v hv := by
    refine retained_law P hw hv hout K0 hK0 C K g hg (fun z => by rw [hgdef]) ?_
    have hfm : Measurable (fun z : (V × O) × (∀ a, X a) => (z.1.1, z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    rw [← h2]
    conv_rhs => rw [← hA]
    rw [Measure.map_map hfm hF]
    refine congrArg (fun f => Measure.map f (P ⊗ₘ C.comap g hg)) (funext fun q => ?_)
    simp only [Function.comp, hgdef]
  have s1 := mismatch_sum T _ (T ⊗ₘ C.comap g hg) hfst hfin hw hout hread hkeep hp hp1 hev'
  have s2 := conditional_sum T P _ (T ⊗ₘ C.comap g hg) hfst hfin hw hv κ K hK href hkeep
  rw [hKL] at s1 s2
  have htri : ∀ a, (Bg.tv (T.map (fun z => (keep a (w z), read a (out z))))
      (lift (κ a) ∘ₘ T.map (fun z => (keep a (w z), v (w z))))).toReal ≤
      (Bg.tv (T.map (fun z => (keep a (w z), read a (out z))))
        ((T ⊗ₘ C.comap g hg).map (fun q => (keep a (w q.1), q.2 a)))).toReal +
      (Bg.tv ((T ⊗ₘ C.comap g hg).map (fun q => (keep a (w q.1), q.2 a)))
        (lift (κ a) ∘ₘ T.map (fun z => (keep a (w z), v (w z))))).toReal := by
    intro a
    have hf : Measurable (fun z => (keep a (w z), read a (out z))) :=
      ((hkeep a).comp hw).prodMk ((hread a).comp hout)
    have hf2 : Measurable (fun q : Ω × (∀ a, X a) => (keep a (w q.1), q.2 a)) :=
      (((hkeep a).comp hw).comp measurable_fst).prodMk
        ((measurable_pi_apply a).comp measurable_snd)
    have hf3 : Measurable (fun z => (keep a (w z), v (w z))) :=
      ((hkeep a).comp hw).prodMk (hv.comp hw)
    have := isProbabilityMeasure_map' T hf
    have := isProbabilityMeasure_map' (T ⊗ₘ C.comap g hg) hf2
    have := isProbabilityMeasure_map' T hf3
    exact toReal_tv_le_add _ _ _ le_rfl (tv_ne_top _ _)
  refine (Finset.sum_le_sum fun a _ => htri a).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

end Windows

end SigmaModel.CalEntropyTransfer
