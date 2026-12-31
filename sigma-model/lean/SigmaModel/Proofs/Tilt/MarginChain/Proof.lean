module

public import SigmaModel.Proofs.Tilt.MarginChain.Descent

/-!
# `TiltMarginChain`: the endpoint and the margins of one path (P2:L5726–5730)
Each margin has a fractional moment given everything before its step, and the endpoint has the
moment of its mean. The margin bound of a replay kernel holds for inputs in the support of the
level; both runs stay there because their laws are absolutely continuous with respect to the law
of the reference (`Forward.lean`, `Descent.lean`).
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltMarginChain

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Cal.Reference D true}
  {r : Cal.Rules} {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
  {lo hi : Fin (s.J+1)} {π : Measure (FieldPair s lo)} {Q : Measure (DescentSample D)}

theorem stepsIn_self (k : Fin (s.J+1)) : stepsIn s k k = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun l _ h => ?_
  exact absurd (h.2.trans h.1) (not_le.mpr l.castSucc_lt_succ)

theorem stepsIn_succ {k : Fin (s.J+1)} {l : Fin s.J} (hl : k ≤ l.castSucc) :
    stepsIn s k l.succ = insert l (stepsIn s k l.castSucc) := by
  ext i
  simp only [stepsIn, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact h2.eq_or_lt.imp_right fun h => ⟨h1, h⟩
  · rintro (rfl | ⟨h1, h2⟩)
    exacts [⟨hl, le_rfl⟩, ⟨h1, h2.le⟩]

theorem lt_of_mem_stepsIn {k : Fin (s.J+1)} {i l : Fin s.J} (h : i ∈ stepsIn s k l.castSucc) :
    i < l :=
  Fin.succ_le_castSucc_iff.mp (Finset.mem_filter.mp h).2.2

/-- A set of labels which touches a block is connected. -/
theorem connected_of_mem_touching {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
    {d : Hist.StepData g.X g.Y g.Y g.TestLabel n} {y : g.Y} {A : Finset g.TestLabel}
    (h : A ∈ connectedTouching d y) : Hist.connected d.rules A := by
  classical
  simp only [connectedTouching, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

/-- One step: the factor of the new draw is bounded given everything before it. -/
theorem lintegral_factor_step (hE : E.Valid r) (hQ : IsDescent D lo hi κ π Q) (l : Fin s.J)
    [IsMarkovKernel (κ l)] (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi)
    (hdom : Dominated E Q l.castSucc) (f₀ : FieldPair s lo → ℝ≥0∞) (hf₀ : Measurable f₀)
    (g : ∀ i : Fin s.J, StepDraw D i → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) (c : ℝ≥0∞)
    (hc : ∀ v : StepInput s hs l, v.1 ∈ Cal.levelSupport D r.t true l.castSucc →
      v.2 ∈ Cal.levelSupport D r.t true l.castSucc → ∫⁻ z, g l z ∂κ l v ≤ c) :
    ∫⁻ ω, (f₀ (ω.1 lo) * ∏ i ∈ stepsIn s lo l.castSucc, g i (ω.2 i)) * g l (ω.2 l) ∂Q ≤
      (∫⁻ ω, f₀ (ω.1 lo) * ∏ i ∈ stepsIn s lo l.castSucc, g i (ω.2 i) ∂Q) * c := by
  let G : DescentPast D l → ℝ≥0∞ := fun p =>
    f₀ (p.1 ⟨lo, hl⟩) * ∏ i ∈ stepsIn s lo l.castSucc,
      if h : i < l then g i (p.2 ⟨i, h⟩) else 1
  have hG : Measurable G := by
    refine Measurable.mul (hf₀.comp ?_) (Finset.measurable_prod _ fun i _ => ?_)
    · exact (measurable_pi_apply
        (X := fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} => FieldPair s k.val)
        ⟨lo, hl⟩).comp measurable_fst
    · by_cases h : i < l
      · simp only [dite_eq_left h]
        exact (hg i).comp ((measurable_pi_apply
          (X := fun m : {m : Fin s.J // m < l} => StepDraw D m.val) ⟨i, h⟩).comp measurable_snd)
      · simp only [dite_eq_right h]
        exact measurable_const
  have hread : ∀ ω : DescentSample D,
      f₀ (ω.1 lo) * ∏ i ∈ stepsIn s lo l.castSucc, g i (ω.2 i) = G (descentPast D l ω) := by
    intro ω
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i hi => ?_)
    rw [dite_eq_left (lt_of_mem_stepsIn hi)]
    rfl
  simp only [hread]
  have hGl : Measurable (Function.uncurry fun p z => G p * g l z) :=
    (hG.comp measurable_fst).mul ((hg l).comp measurable_snd)
  have hGω : Measurable fun ω : DescentSample D => G (descentPast D l ω) :=
    hG.comp (measurable_descentPast l)
  rw [lintegral_step hQ l hl hh (fun p z => G p * g l z) hGl, ← lintegral_mul_const c hGω]
  refine lintegral_mono_ae ?_
  have hsup := CalForwardStage.ae_levelSupport hE l.castSucc
  have h1 := ae_of_ae_map (measurable_fst.comp (measurable_field (D := D) l.castSucc)).aemeasurable
    (hdom.1.ae_le hsup)
  have h2 := ae_of_ae_map (measurable_snd.comp (measurable_field (D := D) l.castSucc)).aemeasurable
    (hdom.2.ae_le hsup)
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [lintegral_const_mul _ (hg l)]
  exact mul_le_mul_right (hc _ hω1 hω2) _

/-- Factors of the draws with bounds given the past multiply along a descent. -/
theorem lintegral_factors_le (hr : r.Valid) (hE : E.Valid r) (hQ : IsDescent D lo hi κ π Q)
    {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ} (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (hdom : Dominated E Q lo) (f₀ : FieldPair s lo → ℝ≥0∞) (hf₀ : Measurable f₀)
    (g : ∀ i : Fin s.J, StepDraw D i → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) (c : Fin s.J → ℝ≥0∞)
    (hc : ∀ l ∈ stepsIn s lo hi, ∀ v : StepInput s hs l,
      v.1 ∈ Cal.levelSupport D r.t true l.castSucc →
      v.2 ∈ Cal.levelSupport D r.t true l.castSucc → ∫⁻ z, g l z ∂κ l v ≤ c l)
    (k : Fin (s.J+1)) (hk : lo ≤ k) (hkh : k ≤ hi) :
    Dominated E Q k ∧ ∫⁻ ω, f₀ (ω.1 lo) * ∏ i ∈ stepsIn s lo k, g i (ω.2 i) ∂Q ≤
      (∫⁻ ω, f₀ (ω.1 lo) ∂Q) * ∏ i ∈ stepsIn s lo k, c i := by
  have base : Dominated E Q lo ∧ ∫⁻ ω, f₀ (ω.1 lo) * ∏ i ∈ stepsIn s lo lo, g i (ω.2 i) ∂Q ≤
      (∫⁻ ω, f₀ (ω.1 lo) ∂Q) * ∏ i ∈ stepsIn s lo lo, c i := by
    refine ⟨hdom, ?_⟩
    simp only [stepsIn_self, Finset.prod_empty, mul_one, le_refl]
  induction k using Fin.induction with
  | zero =>
    obtain rfl : lo = 0 := le_antisymm hk (Fin.zero_le _)
    exact base
  | succ l ih =>
    rcases hk.eq_or_lt with h | h
    · subst h
      exact base
    have hl : lo ≤ l.castSucc := Fin.le_castSucc_iff.mpr h
    obtain ⟨hd, hle⟩ := ih hl (l.castSucc_lt_succ.le.trans hkh)
    have : IsMarkovKernel (κ l) := (hκ l).1
    refine ⟨dominated_succ hr hE hQ l (hκ l) hl hkh hd, ?_⟩
    have hmem : l ∈ stepsIn s lo hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hkh⟩
    have hnot : l ∉ stepsIn s lo l.castSucc := fun h => lt_irrefl l (lt_of_mem_stepsIn h)
    have hstep := lintegral_factor_step hE hQ l hl hkh hd f₀ hf₀ g hg (c l) (hc l hmem)
    rw [stepsIn_succ hl, Finset.prod_insert hnot]
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hstep.trans ?_)
    · rw [Finset.prod_insert hnot]
      ring
    · refine (mul_le_mul_left hle _).trans (le_of_eq ?_)
      ring

/-- The fractional moment of a nonnegative function under a probability measure. -/
theorem lintegral_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) {a : ℝ} (ha : 0 < a)
    (ha1 : a < 1) : ∫⁻ x, f x ^ a ∂μ ≤ (∫⁻ x, f x ∂μ) ^ a := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := f) (g := fun _ => 1)
    hf.aemeasurable aemeasurable_const ha.le (sub_nonneg.mpr ha1.le) (by ring)
  simpa only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] using h

end SigmaModel.TiltMarginChain

namespace SigmaModel

open TiltMarginChain in
open Classical in
/-- The endpoint and the margins of one path (P2:L5726–5730). -/
theorem TiltMarginChain.proof : TiltMarginChain.Stmt := by
  intro r hr s hs D E hE C P Cs κ hκ k lo hi _ hlo T _ hac π hπ Q hQ m γ hγ a ha ha1
  have : IsProbabilityMeasure Q := hQ.1
  let x := γ.1 lo
  let f₀ : FieldPair s lo → ℝ≥0∞ := fun z => edist (z.1 x) (z.2 x) ^ a
  let g : ∀ i : Fin s.J, StepDraw D i → ℝ≥0∞ := fun i z =>
    if γ.2 i = ∅ then 1 else (z.2 (γ.2 i)) ^ a
  let c : Fin s.J → ℝ≥0∞ := fun i =>
    if γ.2 i = ∅ then 1 else
      ENNReal.ofReal (Cs a * (1+Real.log (D.b i.val))^P * (γ.2 i).card)
  have hd : Measurable fun z : FieldPair s lo => edist (z.1 x) (z.2 x) := by
    have := s.levelNeZero hs true lo
    exact ((measurable_pi_apply x).comp measurable_fst).edist
      ((measurable_pi_apply x).comp measurable_snd)
  have hf₀ : Measurable f₀ := hd.pow_const a
  have hg : ∀ i, Measurable (g i) := by
    intro i
    by_cases h : γ.2 i = ∅
    · simp only [g, ite_eq_left h]
      exact measurable_const
    · simp only [g, ite_eq_right h]
      exact ((measurable_pi_apply (γ.2 i)).comp measurable_snd).pow_const a
  have hbound : ∀ l ∈ stepsIn s lo hi, ∀ v : StepInput s hs l,
      v.1 ∈ Cal.levelSupport D r.t true l.castSucc →
      v.2 ∈ Cal.levelSupport D r.t true l.castSucc → ∫⁻ z, g l z ∂κ l v ≤ c l := by
    intro l hl v hv1 hv2
    have : IsMarkovKernel (κ l) := (hκ l).1
    by_cases h : γ.2 l = ∅
    · simp only [g, c, ite_eq_left h, lintegral_const, measure_univ, mul_one, le_refl]
    simp only [g, c, ite_eq_right h]
    let := (D.steps true l).order
    have hmem := ((hγ.1 l hl).resolve_left fun h' => h h'.1).1
    have hcon := connected_of_mem_touching hmem
    have hb : (D.steps true l).data.b = D.b l.val := by
      obtain ⟨-, -, hsteps, -⟩ := hE.1.2.2.2.2.2.2.1 true
      obtain ⟨-, -, -, -, hb, -⟩ := hsteps l
      exact hb
    rw [← hb]
    exact ((hκ l).2 v.1 v.2 hv1 hv2).2.1 _ hcon a ha ha1
  have hπ₀ : Q.map (fun ω => ω.1 lo) = π := hQ.2.1
  have : IsProbabilityMeasure π := by
    rw [← hπ₀]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_field lo).aemeasurable).2
      inferInstance
  have hdom : Dominated E Q lo := by
    constructor
    · have h : Q.map (fun ω => (ω.1 lo).1) = (E.Uk k T).map (Cal.Run.v lo) := by
        rw [← hπ.1, ← hπ₀, Measure.map_map measurable_fst (measurable_field lo)]
        rfl
      rw [h]
      exact uk_ac hE k lo T hac
    · have h : Q.map (fun ω => (ω.1 lo).2) = E.P.map (Cal.Run.v lo) := by
        rw [← hπ.2, ← hπ₀, Measure.map_map measurable_snd (measurable_field lo)]
        rfl
      rw [h]
  have h := (lintegral_factors_le hr hE hQ hκ hdom f₀ hf₀ g hg c hbound hi hlo le_rfl).2
  have hend : ∫⁻ ω, f₀ (ω.1 lo) ∂Q ≤ (∫⁻ z, edist (z.1 x) (z.2 x) ∂π) ^ a := by
    rw [← lintegral_map hf₀ (measurable_field (D := D) lo), hπ₀]
    exact lintegral_rpow_le π hd ha ha1
  exact h.trans (mul_le_mul_left hend _)

end SigmaModel
