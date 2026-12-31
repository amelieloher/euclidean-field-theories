module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Tilt.OutcomeSampler.FirstHit

/-!
# `TiltOutcomeSampler` (P2:L5671–5675)
The outcome of one attempt by rejection with shared proposals and shared uniforms. A seed is a
sequence of independent proposals `(coin, mark, uniform)`: a success proposal if the coin is
true and the reference mark `mark` otherwise. With the uniform `u` it is accepted when
`0 ≤ u` and `u C` is less than the pass density, resp. the failure density at the mark. The
outcome is that of the first accepted proposal. Each proposal is accepted with probability
`1/(2C)`, and the two states differ on one proposal with probability at most `δ/C`.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt Set
open scoped ENNReal

namespace SigmaModel.TiltOutcomeSampler

noncomputable section

/-- The fair coin which chooses between a success proposal and a mark. -/
private def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure coin := by
  refine ⟨?_⟩
  simp [coin, ENNReal.inv_two_add_inv_two]

/-- The law of the uniform variable. -/
private def unif : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

private instance : IsProbabilityMeasure unif := by
  refine ⟨?_⟩
  simp [unif]

/-- The uniforms which accept a proposal of density `F`. -/
private def window (C F : ℝ) : Set ℝ := {u | 0 ≤ u ∧ u * C < F}

private theorem unif_window {C F : ℝ} (hC : 0 < C) (hFC : F ≤ C) :
    unif (window C F) = ENNReal.ofReal F * (ENNReal.ofReal C)⁻¹ := by
  have h1 : F / C ≤ 1 := (div_le_one hC).2 hFC
  have h : window C F ∩ Icc (0:ℝ) 1 = Ico 0 (F / C) := by
    ext u
    simp only [window, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico, lt_div_iff₀ hC]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, h.1, ?_⟩
      have : u < F / C := (lt_div_iff₀ hC).2 h.2
      linarith
  have hm : MeasurableSet (window C F) :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt (measurable_id.mul_const C) measurable_const)
  rw [unif, Measure.restrict_apply hm, h, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_div_of_pos hC, div_eq_mul_inv]

private theorem unif_symmDiff_window {C F F' : ℝ} (hC : 0 < C) :
    unif (symmDiff (window C F) (window C F')) ≤
      ENNReal.ofReal |F - F'| * (ENNReal.ofReal C)⁻¹ := by
  have h : symmDiff (window C F) (window C F') ⊆ Ico (min F F' / C) (max F F' / C) := by
    intro u hu
    rw [mem_symmDiff] at hu
    rw [mem_Ico, div_le_iff₀ hC, lt_div_iff₀ hC]
    simp only [window, mem_ofPred_eq, not_and, not_lt] at hu
    rcases hu with ⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h0, h1⟩, h2⟩
    · exact ⟨(min_le_right _ _).trans (h2 h0), h1.trans_le (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (h2 h0), h1.trans_le (le_max_right _ _)⟩
  refine (measure_mono h).trans ((Measure.restrict_apply_le _ _).trans_eq ?_)
  rw [Real.volume_Ico, ← sub_div, max_sub_min_eq_abs, abs_sub_comm,
    ENNReal.ofReal_div_of_pos hC, div_eq_mul_inv]

variable {M : Type} [MeasurableSpace M] (ρ : Measure M) [IsProbabilityMeasure ρ]

/-- The law of one proposal. -/
private def proposal : Measure (Bool × M × ℝ) := coin.prod (ρ.prod unif)

private instance : IsProbabilityMeasure (proposal ρ) := by
  unfold proposal; infer_instance

private theorem proposal_apply {A : Set (Bool × M × ℝ)} (hA : MeasurableSet A) :
    proposal ρ A = 2⁻¹ * (∫⁻ m, unif (Prod.mk m ⁻¹' (Prod.mk true ⁻¹' A)) ∂ρ) +
      2⁻¹ * (∫⁻ m, unif (Prod.mk m ⁻¹' (Prod.mk false ⁻¹' A)) ∂ρ) := by
  rw [proposal, Measure.prod_apply hA, coin, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    Measure.prod_apply (measurable_prodMk_left hA),
    Measure.prod_apply (measurable_prodMk_left hA)]
  rfl

/-- The proposals which are accepted with pass density `p` and failure density `f`. -/
private def accept (C p : ℝ) (f : M → ℝ) : Set (Bool × M × ℝ) :=
  {e | e.2.2 ∈ window C (if e.1 then p else f e.2.1)}

/-- The outcome which a proposal stands for. -/
private def mark (e : Bool × M × ℝ) : Unit ⊕ M := if e.1 then Sum.inl () else Sum.inr e.2.1

private theorem measurable_mark : Measurable (mark : Bool × M × ℝ → Unit ⊕ M) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const
    (measurable_inr.comp (measurable_fst.comp measurable_snd))

private theorem measurableSet_accept {P : Type*} [MeasurableSpace P] (C : ℝ) {p : P → ℝ}
    {f : P × M → ℝ} (hp : Measurable p) (hf : Measurable f) :
    MeasurableSet {z : P × (Bool × M × ℝ) | z.2 ∈ accept C (p z.1) fun m => f (z.1, m)} := by
  have hu : Measurable fun z : P × (Bool × M × ℝ) => z.2.2.2 := by fun_prop
  have hF : Measurable fun z : P × (Bool × M × ℝ) =>
      if z.2.1 then p z.1 else f (z.1, z.2.2.1) := by
    refine Measurable.ite ?_ (hp.comp measurable_fst)
      (hf.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  exact (measurableSet_le measurable_const hu).inter (measurableSet_lt (hu.mul_const C) hF)

/-- The weight of the outcomes in `S` which have pass density `p` and failure density `f`. -/
private theorem proposal_accept_inter {C p : ℝ} {f : M → ℝ} (hC : 0 < C) (hpC : p ≤ C)
    (hf : Measurable f) (hfC : ∀ m, f m ≤ C) {S : Set (Unit ⊕ M)} (hS : MeasurableSet S) :
    proposal ρ (accept C p f ∩ mark ⁻¹' S) =
      (2⁻¹ * (ENNReal.ofReal C)⁻¹) *
        (ENNReal.ofReal p • Measure.dirac (Sum.inl ()) +
          (ρ.withDensity fun m => ENNReal.ofReal (f m)).map Sum.inr :
            Measure (Unit ⊕ M)) S := by
  have hA : MeasurableSet (accept C p f) :=
    measurable_prodMk_left (x := ()) (measurableSet_accept (M := M) (P := Unit) C
      (p := fun _ => p) (f := fun z => f z.2) measurable_const (hf.comp measurable_snd))
  have hSr : MeasurableSet (Sum.inr ⁻¹' S : Set M) := measurable_inr hS
  have htrue : (∫⁻ m, unif (Prod.mk m ⁻¹' (Prod.mk true ⁻¹' (accept C p f ∩ mark ⁻¹' S))) ∂ρ)
      = (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal p * Measure.dirac (Sum.inl ()) S) := by
    classical
    have h : ∀ m : M, unif (Prod.mk m ⁻¹' (Prod.mk true ⁻¹' (accept C p f ∩ mark ⁻¹' S))) =
        (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal p * Measure.dirac (Sum.inl ()) S) := by
      intro m
      rw [Measure.dirac_apply' _ hS]
      by_cases hmem : (Sum.inl () : Unit ⊕ M) ∈ S
      · have hs : Prod.mk m ⁻¹' (Prod.mk true ⁻¹' (accept C p f ∩ mark ⁻¹' S)) =
            window C p := by
          ext u; simp [accept, mark, hmem]
        rw [hs, unif_window hC hpC, indicator_of_mem hmem, Pi.one_apply, mul_one, mul_comm]
      · have hs : Prod.mk m ⁻¹' (Prod.mk true ⁻¹' (accept C p f ∩ mark ⁻¹' S)) = ∅ := by
          ext u; simp [accept, mark, hmem]
        rw [hs, indicator_of_notMem hmem, measure_empty, mul_zero, mul_zero]
    simp only [h, lintegral_const, measure_univ, mul_one]
  have hfalse : (∫⁻ m, unif (Prod.mk m ⁻¹' (Prod.mk false ⁻¹' (accept C p f ∩ mark ⁻¹' S))) ∂ρ)
      = (ENNReal.ofReal C)⁻¹ *
        ((ρ.withDensity fun m => ENNReal.ofReal (f m)).map Sum.inr) S := by
    have h : ∀ m : M, unif (Prod.mk m ⁻¹' (Prod.mk false ⁻¹' (accept C p f ∩ mark ⁻¹' S))) =
        (Sum.inr ⁻¹' S : Set M).indicator
          (fun m => (ENNReal.ofReal C)⁻¹ * ENNReal.ofReal (f m)) m := by
      intro m
      by_cases hmem : (Sum.inr m : Unit ⊕ M) ∈ S
      · have hs : Prod.mk m ⁻¹' (Prod.mk false ⁻¹' (accept C p f ∩ mark ⁻¹' S)) =
            window C (f m) := by
          ext u; simp [accept, mark, hmem]
        rw [hs, unif_window hC (hfC m), indicator_of_mem (mem_preimage.2 hmem), mul_comm]
      · have hs : Prod.mk m ⁻¹' (Prod.mk false ⁻¹' (accept C p f ∩ mark ⁻¹' S)) = ∅ := by
          ext u; simp [accept, mark, hmem]
        rw [hs, indicator_of_notMem (by exact hmem), measure_empty]
    simp only [h]
    rw [lintegral_indicator hSr, Measure.map_apply measurable_inr hS,
      withDensity_apply _ hSr, lintegral_const_mul _ hf.ennreal_ofReal]
  rw [proposal_apply ρ (hA.inter (measurable_mark hS)), htrue, hfalse, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  ring

/-- A proposal tells two pairs of densities apart with probability at most `δ / C`. -/
private theorem proposal_symmDiff {C p p' δ : ℝ} {f f' : M → ℝ} (hC : 0 < C)
    (hf : Measurable f) (hf' : Measurable f') (hp : |p - p'| ≤ δ) (hff : ∀ m, |f m - f' m| ≤ δ) :
    proposal ρ (symmDiff (accept C p f) (accept C p' f')) ≤
      ENNReal.ofReal δ * (ENNReal.ofReal C)⁻¹ := by
  have hA : ∀ (q : ℝ) (h : M → ℝ), Measurable h → MeasurableSet (accept C q h) :=
    fun q h hh => measurable_prodMk_left (x := ()) (measurableSet_accept (M := M) (P := Unit) C
      (p := fun _ => q) (f := fun z => h z.2) measurable_const (hh.comp measurable_snd))
  have hw : ∀ F F' : ℝ, |F - F'| ≤ δ → unif (symmDiff (window C F) (window C F')) ≤
      ENNReal.ofReal δ * (ENNReal.ofReal C)⁻¹ := fun F F' h =>
    (unif_symmDiff_window hC).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)
  have hb : ∀ b : Bool, (∫⁻ m, unif (Prod.mk m ⁻¹' (Prod.mk b ⁻¹'
      symmDiff (accept C p f) (accept C p' f'))) ∂ρ) ≤
        ENNReal.ofReal δ * (ENNReal.ofReal C)⁻¹ := by
    intro b
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal δ * (ENNReal.ofReal C)⁻¹)
      fun m => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    cases b
    · exact hw (f m) (f' m) (hff m)
    · exact hw p p' hp
  rw [proposal_apply ρ ((hA p f hf).symmDiff (hA p' f' hf'))]
  refine (add_le_add (mul_le_mul_right (hb true) _) (mul_le_mul_right (hb false) _)).trans_eq ?_
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end

end SigmaModel.TiltOutcomeSampler

namespace SigmaModel

open SigmaModel.TiltOutcomeSampler in
theorem TiltOutcomeSampler.proof : TiltOutcomeSampler.Stmt := by
  intro X Y B _ _ _ _ n block obsBlock j C hC hj hfail
  obtain ⟨href, -, hpass, hfm, -, -, -, hp01, hf0, hint⟩ := hj
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hpC : ∀ r, j.pass r ≤ C := fun r => (hp01 r).2.trans hC
  have hfr : ∀ r : Hist.State X Y n, Measurable fun m => j.fail (r, m) := fun r =>
    hfm.comp measurable_prodMk_left
  set μ := proposal j.reference with hμ
  set A : Hist.State X Y n → Set (Bool × j.Mark × ℝ) :=
    fun r => accept C (j.pass r) fun m => j.fail (r, m) with hAdef
  have hAj : MeasurableSet {z : Hist.State X Y n × (Bool × j.Mark × ℝ) | z.2 ∈ A z.1} :=
    measurableSet_accept C hpass hfm
  have hA : ∀ r, MeasurableSet (A r) := fun r => measurable_prodMk_left (x := r) hAj
  set κ : ℝ≥0∞ := 2⁻¹ * (ENNReal.ofReal C)⁻¹ with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (by simp) (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  have hκt : κ ≠ ∞ := ENNReal.mul_ne_top (by simp)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hC0).ne')
  let law : Hist.State X Y n → Measure (Unit ⊕ j.Mark) := fun r =>
    ENNReal.ofReal (j.pass r) • Measure.dirac (Sum.inl ()) +
      (j.reference.withDensity fun m => ENNReal.ofReal (j.fail (r, m))).map Sum.inr
  have hweight : ∀ r S, MeasurableSet S → μ (A r ∩ mark ⁻¹' S) = κ * law r S := fun r S hS =>
    proposal_accept_inter j.reference hC0 (hpC r) (hfr r) (fun m => hfail r m) hS
  have htotal : ∀ r, law r univ = 1 := by
    intro r
    have hnn : ∀ m, 0 ≤ j.fail (r, m) := fun m => hf0 (r, m)
    simp only [law, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [Measure.map_apply measurable_inr MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint r).1 (Filter.Eventually.of_forall hnn),
      ← ENNReal.ofReal_add (hp01 r).1 (integral_nonneg hnn), (hint r).2, ENNReal.ofReal_one]
  have hμA : ∀ r, μ (A r) = κ := by
    intro r
    have h := hweight r univ MeasurableSet.univ
    rwa [preimage_univ, inter_univ, htotal, mul_one] at h
  let out : Hist.State X Y n × (ℕ → Bool × j.Mark × ℝ) → Unit ⊕ j.Mark :=
    fun z => firstOutcome (A z.1) mark (Sum.inl ()) z.2
  let differ : Set ((Hist.State X Y n × Hist.State X Y n) × (ℕ → Bool × j.Mark × ℝ)) :=
    {z | z.2 ∈ firstHit (A z.1.1 ∪ A z.1.2) (symmDiff (A z.1.1) (A z.1.2))}
  have hA1 : MeasurableSet {z : (Hist.State X Y n × Hist.State X Y n) × (Bool × j.Mark × ℝ) |
      z.2 ∈ A z.1.1} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hAj
  have hA2 : MeasurableSet {z : (Hist.State X Y n × Hist.State X Y n) × (Bool × j.Mark × ℝ) |
      z.2 ∈ A z.1.2} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hAj
  have hdiffer : MeasurableSet differ :=
    measurableSet_firstHit_param (hA1.union hA2) (hA1.symmDiff hA2)
  refine ⟨ℕ → Bool × j.Mark × ℝ, inferInstance, Measure.infinitePi fun _ : ℕ => μ, out, differ,
    ⟨inferInstance, ?_, hdiffer, fun r => ?_, fun r r' w hp hf => ?_, fun r w m h => ?_,
      fun r r' w h => firstOutcome_eq_of_notMem h, fun r r' δ hp hf => ?_⟩⟩
  · exact measurable_firstOutcome_param hAj measurable_mark _
  · refine Measure.ext fun S hS => ?_
    change (Measure.infinitePi fun _ : ℕ => μ).map (firstOutcome (A r) mark (Sum.inl ())) S =
      law r S
    rw [map_firstOutcome_apply μ (hA r) (by rw [hμA]; exact hκ0) measurable_mark _ hS,
      hweight r S hS, hμA, mul_comm κ, mul_assoc, ENNReal.mul_inv_cancel hκ0 hκt, mul_one]
  · have hAA : A r = A r' := by simp only [hAdef, hp, hf]
    simp only [out, hAA]
  · change firstOutcome (A r) mark (Sum.inl ()) w = Sum.inr m at h
    obtain ⟨⟨b, m', u⟩, he, hm⟩ := exists_mem_of_firstOutcome_ne
      (A := A r) (g := mark) (o := Sum.inl ()) (ω := w) (by rw [h]; exact Sum.inr_ne_inl)
    rw [h] at hm
    cases b
    · have hmm : m' = m := Sum.inr_injective hm
      subst hmm
      have he' : 0 ≤ u ∧ u * C < j.fail (r, m') := he
      exact (mul_nonneg he'.1 hC0.le).trans_lt he'.2
    · exact absurd hm Sum.inl_ne_inr
  · change (Measure.infinitePi fun _ : ℕ => μ)
      (firstHit (A r ∪ A r') (symmDiff (A r) (A r'))) ≤ ENNReal.ofReal (2 * δ)
    rw [infinitePi_firstHit μ ((hA r).union (hA r')) ((hA r).symmDiff (hA r'))
      symmDiff_subset_union]
    have hnum : μ (symmDiff (A r) (A r')) ≤ ENNReal.ofReal δ * (ENNReal.ofReal C)⁻¹ :=
      proposal_symmDiff j.reference hC0 (hfr r) (hfr r') hp hf
    have hden : (μ (A r ∪ A r'))⁻¹ ≤ κ⁻¹ :=
      ENNReal.inv_le_inv.2 ((hμA r).symm.le.trans (measure_mono subset_union_left))
    refine (mul_le_mul' hnum hden).trans_eq ?_
    have h2 : ENNReal.ofReal δ * (ENNReal.ofReal C)⁻¹ = ENNReal.ofReal (2 * δ) * κ := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hκ]
      have h : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
      rw [mul_mul_mul_comm, h, one_mul]
    rw [h2, mul_assoc, ENNReal.mul_inv_cancel hκ0 hκt, mul_one]

end SigmaModel
