module

public import SigmaModel.Proofs.Tilt.Intermediate.Coupling
public import SigmaModel.Proofs.Tilt.Intermediate.Scales
public import SigmaModel.Proofs.Tilt.DescentRuns.Main
public import SigmaModel.Proofs.Tilt.Recorded.Proof
public import SigmaModel.Proofs.Tilt.ExceptionalCount.Proof

/-!
# Transfer of gain and failure bounds to the coupled descent (P2:L5661–5666)
Each marginal of the descent has its recorded run law on the whole interval.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

open TiltPathTerm (firstGain secondGain lintegral_firstGain lintegral_secondGain
  recordedLift_map_fst)
open TiltPathExpand (mem_steps)

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true} {G : Finset (Anchor s)}

structure DescentLaws (E : Cal.Reference D true) (k lo hi : Fin (s.J+1))
    (T : Measure (Cal.Run s true)) (Q : G → Measure (DescentSample D)) where
  record : Measure (RecordedRun D)
  recorded : IsRecorded r E record
  read : Measurable (runPart D lo hi)
  first : Measurable (firstPart D lo hi)
  second : Measurable (secondPart D lo hi)
  first_law : ∀ x, (Q x).map (firstPart D lo hi) =
    (recordedLift E record k T).map (runPart D lo hi)
  second_law : ∀ x, (Q x).map (secondPart D lo hi) = record.map (runPart D lo hi)

theorem exists_descentLaws (hr : r.Valid) (hE : E.Valid r)
    {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (k lo hi : Fin (s.J+1)) (hk : k ≤ lo) (hlo : lo ≤ hi)
    (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P)
    (π : G → Measure (FieldPair s lo)) (Q : G → Measure (DescentSample D))
    (hπ : ∀ x, Bg.IsCoupling ((E.Uk k T).map (Cal.Run.v lo)) (E.P.map (Cal.Run.v lo)) (π x))
    (hQ : ∀ x, IsDescent D lo hi κ (π x) (Q x)) :
    Nonempty (DescentLaws (r := r) E k lo hi T Q) := by
  obtain ⟨R, hR⟩ := TiltRecordedReference.proof r hr s hs D E hE
  obtain ⟨hread, hfirst, hsecond, hlaw⟩ :=
    TiltDescentRuns.proof r hr s hs D E hE R hR C P Cs κ hκ k lo hi hk hlo
  have he (x : G) := hlaw T hT (π x) (hπ x) (Q x) (hQ x)
  exact ⟨⟨R, hR, hread, hfirst, hsecond, fun x => (he x).1, fun x => (he x).2⟩⟩

/-- Transfer both gain moments from the laws of the runs to the descent. -/
theorem descent_gain_bounds (hE : E.Valid r) {k lo hi : Fin (s.J+1)} (hk : k ≤ lo)
    {T : Measure (Cal.Run s true)} [IsProbabilityMeasure T] (hT : T ≪ E.P)
    {Q : G → Measure (DescentSample D)} (law : DescentLaws (r := r) E k lo hi T Q)
    {H M : ℝ} {N : ℕ} (hg : RunGainBounds r H M N E k hi T G)
    {i R : ℕ}
    (hN : ∀ d, lo ≤ d → d ≤ hi → pathRadius s.L 0 0 R i (s.J-d.val) ≤ N)
    (d : Fin (s.J+1)) (hd : lo ≤ d) (hh : d ≤ hi) (b : Branch s hs i R hi d) :
    (average Q (fun x ω => (firstGain r.φ (stepsIn s d hi)
      (fun j => placeAt j x.val (b.offset j)) ω)^2) ≤ (gainScale H M d)^2) ∧
    (average Q (fun x ω => (secondGain r.φ (stepsIn s d hi)
      (fun j => placeAt j x.val (b.offset j)) ω)^2) ≤ (gainScale H M d)^2) := by
  let y (x : G) (j : Fin (s.J+1)) := placeAt j x.val (b.offset j)
  let I := stepsIn s d hi
  have hI : I ⊆ stepsIn s lo hi := fun l hl =>
    mem_steps.mpr ⟨hd.trans (mem_steps.mp hl).1, (mem_steps.mp hl).2⟩
  obtain ⟨hp, hu⟩ := hg d (hk.trans hd) hh b.offset
    (fun j hj hji => PathSumAsm.offsetBox_mono (hN j (hd.trans hj) hji) (b.inBox j hj hji))
    (fun x _ l hl => b.parent l hl x)
  have hU := recordedLift_map_fst r E hE law.record law.recorded k T hT
  have h₁ (x : G) := lintegral_firstGain r.φ I hI (y x) (Q x) law.first law.read
    _ (law.first_law x) _ hU 2
  have h₂ (x : G) := lintegral_secondGain r.φ I hI (y x) (Q x) law.second law.read
    _ (law.second_law x) _ law.recorded.2.1 2
  simp only [ENNReal.rpow_two] at h₁ h₂
  constructor
  · unfold average at hu ⊢
    refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => (h₁ x).le) _).trans ?_
    exact hu
  · unfold average
    refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ =>
      (h₂ x).trans_le (hp x)) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right' ENNReal.div_self_le_one

/-- Uniform singleton failure control at the fixed fine depth, for any coupled descent from
there or from a coarser level. The entropy tolerance depends on the fine depth. -/
theorem uniform_failure_bounds (hFail : TiltFailRuns.Stmt) :
    Tilt.ForLargeRules fun r => ∃ H₀ c : ℝ, 1 ≤ H₀ ∧ 0 < c ∧
      ∀ H ≥ H₀, ∀ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ (E : Cal.Reference D true), E.Valid r →
      ∀ k lo hi : Fin (s.J+1), Cal.depth k = j → k ≤ lo →
      ∀ (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T], klDiv T E.P ≠ ∞ →
      ∀ (G : Finset (Anchor s)), 0 < G.card → (klDiv T E.P).toReal ≤ ε * G.card →
      ∀ (Q : G → Measure (DescentSample D)) [∀ x, IsProbabilityMeasure (Q x)],
      DescentLaws (r := r) E k lo hi T Q →
      ∀ l ∈ stepsIn s lo hi, ∀ a : Site 0 0,
        (∑ x : G, Q x (touchesFailure D l (placeAt l.succ x.val a))) / (G.card : ℝ≥0∞) ≤
          ENNReal.ofReal (2 * Real.exp (-(c/2)*D.b l.val)) := by
  unfold Tilt.ForLargeRules
  refine calRules_mono (fun r hv h _ => ?_) hFail
  obtain ⟨Hf, c, hHf, hc, hfail⟩ := h
  have hCL : 0 < r.CL := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCm : 1 ≤ r.Cmove := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcD := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcP := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C', P', hC', hExc⟩ := TiltExceptionalCount.proof r.Cmove r.Pmove r.cDrop r.cPath
    hCm hcD hcP
  obtain ⟨b₀, hb₀, hsml⟩ := TiltLargeComponents.exists_log_small C' hC' P' c hc
  refine ⟨max Hf (r.CL*b₀), c, hHf.trans (le_max_left _ _), hc, fun H hH j => ?_⟩
  obtain ⟨Mmax, ε, hε, hnum⟩ := failure_allowance C' hC' P' c b₀ (r.CL*(H+j)) hc hb₀ hsml
  refine ⟨ε, hε, ?_⟩
  intro s hs D hsH E hE k lo hi hkj hk T hT hne G hG hKL Q hQ law l hl a
  have hstep := mem_steps.mp hl
  have hkl : k ≤ l.castSucc := hk.trans hstep.1
  have h₀ : b₀ ≤ D.b l.val := by
    refine le_trans ((le_div_iff₀ hCL).mpr ?_) (level_scale hE.1 l.castSucc).2.1
    rw [hsH, mul_comm]
    have := (le_max_right Hf (r.CL*b₀)).trans hH
    linarith [Nat.cast_nonneg (α := ℝ) (Cal.depth l.castSucc)]
  have h₁ : D.b l.val ≤ r.CL*(H+j) := by
    refine (level_scale hE.1 l.castSucc).2.2.trans ?_
    rw [hsH, ← hkj]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hkl s.J)) H) hCL.le
  obtain ⟨hm, hmain, herr⟩ := hnum _ h₀ h₁
  have hPm : IsProbabilityMeasure law.record := law.recorded.1
  choose π hπ hev using fun x =>
    TiltLargeComponents.exists_record_coupling E law.record k lo hi hk T (Q x)
      law.read law.first law.second (law.first_law x) (law.second_law x)
  have hF : RecordedFailureBound k c (klDiv T E.P).toReal π := by
    intro A _ _ hA prescr N d p hcard hdeg _
    have hHs : Hf ≤ s.H := hsH ▸ (le_max_left _ _).trans hH
    exact hfail s hs D hHs E hE law.record law.recorded k T hne A hA prescr N d hcard hdeg
      (π ∘ p) (fun x => hπ (p x))
  have hL : 0 < s.L := by have := hs.2.1; omega
  have h := failure_probability hE.1 hExc hL c ε (klDiv T E.P).toReal
    (Real.exp (-(c/2)*D.b l.val)) k l hkl Mmax hm hmain herr G hG π Q hF
    (fun x => hev x l hstep.1 hstep.2) ENNReal.toReal_nonneg hε.le hKL a
  simpa only [placeAt, two_mul] using h

end SigmaModel.TiltIntermediate
