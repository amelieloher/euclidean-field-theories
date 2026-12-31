module

public import SigmaModel.Statements.Tilt.PathTerm
public import SigmaModel.Statements.Tilt.Recorded
public import SigmaModel.Statements.Tilt.DescentRuns
public import SigmaModel.Proofs.Tilt.PathTerm.Holder
public import SigmaModel.Proofs.Tilt.PathTerm.Steps

/-!
# The endpoint and the failures of one family of paths (for `TiltPathTerm`, P2:L5722–5730)

The average over the anchors of the moments of the endpoint chord with the margins, from
`TiltMarginChain` and concavity, and the average probability of the failures, from the bound of
`TiltFailRuns` for the recorded runs.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathTerm

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The endpoint and the margins, averaged over the anchors (`TiltMarginChain` and concavity,
P2:L5726–5730). -/
theorem endpoint_average (hM : TiltMarginChain.Stmt) (r : Cal.Rules) (hv : r.Valid)
    (E : Cal.Reference D true) (hE : E.Valid r) (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ)
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l))
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l)) (k lo hi : Fin (s.J+1)) (hk : k ≤ lo)
    (hlohi : lo ≤ hi) (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P)
    {ι : Type*} [Fintype ι] [Nonempty ι] (π : ι → Measure (FieldPair s lo))
    (hπ : ∀ x, Bg.IsCoupling ((E.Uk k T).map (Cal.Run.v lo)) (E.P.map (Cal.Run.v lo)) (π x))
    (Q : ι → Measure (DescentSample D)) (hQ : ∀ x, IsDescent D lo hi κ (π x) (Q x))
    (m : ℕ) (γ : ι → BlockPath s hs) (hγ : ∀ x, IsPath D lo hi m (γ x))
    (N : Fin s.J → ℕ) (hN : ∀ x l, ((γ x).2 l).card = N l) (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hCs : 0 ≤ Cs a) (hb : ∀ l ∈ stepsIn s lo hi, 1 ≤ D.b l.val) (A : ℝ)
    (hend : (∑ x, ∫⁻ z, edist (z.1 ((γ x).1 lo)) (z.2 ((γ x).1 lo)) ∂π x) / Fintype.card ι ≤
      ENNReal.ofReal A) :
    (∑ x, ∫⁻ ω, chordMargins lo hi (γ x) ω ^ a ∂Q x) / Fintype.card ι ≤
      ENNReal.ofReal A ^ a * ENNReal.ofReal
        (∏ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
          Cs a * (1+Real.log (D.b l.val))^P * N l) := by
  classical
  set M := ENNReal.ofReal (∏ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
    Cs a * (1+Real.log (D.b l.val))^P * N l) with hMdef
  have hterm : ∀ x, ∫⁻ ω, chordMargins lo hi (γ x) ω ^ a ∂Q x ≤
      (∫⁻ z, edist (z.1 ((γ x).1 lo)) (z.2 ((γ x).1 lo)) ∂π x) ^ a * M := by
    intro x
    have h := hM r hv s hs D E hE C P Cs κ hκ k lo hi hk hlohi T hT (π x) (hπ x) (Q x) (hQ x)
      m (γ x) (hγ x) a ha ha1
    have h0 : ∀ l, (γ x).2 l = ∅ ↔ N l = 0 := fun l => by rw [← hN x l, Finset.card_eq_zero]
    have hleft : ∀ ω : DescentSample D, chordMargins lo hi (γ x) ω ^ a =
        chordAt ω lo ((γ x).1 lo) ^ a * ∏ l ∈ stepsIn s lo hi,
          (if (γ x).2 l = ∅ then 1 else ((ω.2 l).2 ((γ x).2 l)) ^ a) := by
      intro ω
      unfold chordMargins
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.prod_rpow_of_nonneg ha.le]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs <;> simp
    have hright : (∏ l ∈ stepsIn s lo hi, (if (γ x).2 l = ∅ then (1:ℝ≥0∞) else
        ENNReal.ofReal (Cs a * (1+Real.log (D.b l.val))^P * ((γ x).2 l).card))) = M := by
      have hlog : ∀ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
          0 ≤ Cs a * (1+Real.log (D.b l.val))^P * N l := fun l hl => by
        have := Real.log_nonneg (hb l (Finset.mem_filter.mp hl).1)
        positivity
      rw [hMdef, ENNReal.ofReal_prod_of_nonneg hlog, Finset.prod_filter]
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hl : N l = 0
      · rw [ite_eq_left ((h0 l).2 hl), ite_eq_right (not_not_intro hl)]
      · rw [ite_eq_right (mt (h0 l).1 hl), ite_eq_left hl, hN x l]
    rw [lintegral_congr hleft, ← hright]
    exact h
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => hterm x) _).trans ?_
  rw [← Finset.sum_mul, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  refine mul_le_mul_left ?_ M
  exact (average_rpow_le_rpow_average _ ha.le ha1.le).trans (ENNReal.rpow_le_rpow hend ha.le)

/-- The average probability of the recorded failures (`TiltFailRuns`, P2:L5722–5725), with the
entropy term made at most `η`. The hypothesis `hfail` is the bound of `TiltFailRuns` for the
records from the level `i₀`, with rate `c`. -/
theorem failure_average {r : Cal.Rules} (hv : r.Valid) (E : Cal.Reference D true)
    (P' : Measure (RecordedRun D)) (hP' : IsRecorded r E P')
    (c : ℝ) (i₀ lo hi : Fin (s.J+1)) (hi₀ : i₀ ≤ lo)
    (T : Measure (Cal.Run s true))
    (hfail : ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
      ∀ (prescr : A → ∀ l : {l : Fin s.J // i₀ ≤ l.castSucc},
          Finset (s.grid hs true l.val).TestLabel)
        (N : {l : Fin s.J // i₀ ≤ l.castSucc} → ℕ) (d : ℕ),
        (∀ x l, (prescr x l).card = N l) →
        (∀ x, (Finset.univ.filter fun y : A =>
          x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty).card ≤ d) →
      ∀ π : A → Measure (RecordsFrom D i₀ × RecordsFrom D i₀),
        (∀ x, Bg.IsCoupling ((recordedLift E P' i₀ T).map (recordsFrom D i₀))
          (P'.map (recordsFrom D i₀)) (π x)) →
        (∑ x, (π x).real {z | ∀ l, prescr x l ⊆
            recordFailures D l.val (z.1 l) ∪ recordFailures D l.val (z.2 l)}) / Fintype.card A ≤
          Real.exp (-c * ∑ l, D.b l.val.val*N l) +
            2^(∑ l, N l)*Real.sqrt ((1+(d : ℝ))*(klDiv T E.P).toReal / Fintype.card A))
    (hrun : Measurable (runPart D lo hi)) (hfirst : Measurable (firstPart D lo hi))
    (hsecond : Measurable (secondPart D lo hi))
    (ι : Type) [Fintype ι] [Nonempty ι] (Q : ι → Measure (DescentSample D))
    (hQ : ∀ x, IsProbabilityMeasure (Q x))
    (h1 : ∀ x, (Q x).map (firstPart D lo hi) = (recordedLift E P' i₀ T).map (runPart D lo hi))
    (h2 : ∀ x, (Q x).map (secondPart D lo hi) = P'.map (runPart D lo hi))
    (γ : ι → BlockPath s hs) (N : Fin s.J → ℕ) (hN : ∀ x l, ((γ x).2 l).card = N l)
    (hNout : ∀ l ∉ stepsIn s lo hi, N l = 0) (m n : ℕ)
    (hNm : ∀ l ∈ stepsIn s lo hi, N l ≤ m) (hn : (stepsIn s lo hi).card ≤ n)
    (hinter : ∀ x, ∀ F : Finset ι,
      (∀ y ∈ F, x ≠ y ∧ ∃ l, ((γ x).2 l ∩ (γ y).2 l).Nonempty) →
      F.card ≤ ∑ l ∈ stepsIn s lo hi, N l^2)
    (η : ℝ) (hη : 0 ≤ η)
    (hKL : (klDiv T E.P).toReal / Fintype.card ι ≤ (η / 2^(m*n))^2 / (1+n*m^2)) :
    (∀ x, MeasurableSet (recordedPrescribed D lo hi (γ x).2)) ∧
    (∑ x, Q x (recordedPrescribed D lo hi (γ x).2)) / Fintype.card ι ≤
      ENNReal.ofReal (Real.exp
        (-c * ∑ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0), D.b l.val * N l) + η) := by
  classical
  have := hP'.1
  have hmem : ∀ l : Fin s.J, ¬(lo ≤ l.castSucc ∧ l.succ ≤ hi) → l ∉ stepsIn s lo hi :=
    fun l h h' => h (Finset.mem_filter.mp h').2
  have hrec := fun x =>
    have := hQ x
    exists_record_coupling E P' i₀ lo hi hi₀ T (Q x) hrun hfirst hsecond (h1 x) (h2 x) hv
      (γ x).2 fun l hl => by rw [← Finset.card_eq_zero, hN x l, hNout l (hmem l hl)]
  refine ⟨fun x => (hrec x).1, ?_⟩
  choose π hπ hπQ using fun x => (hrec x).2
  -- sums over the records are sums over the steps between the levels
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Fin s.J → M),
      (∀ l ∉ stepsIn s lo hi, f l = 0) →
      ∑ l : {l : Fin s.J // i₀ ≤ l.castSucc}, f l.val = ∑ l ∈ stepsIn s lo hi, f l := by
    intro M _ f hf
    rw [← Finset.sum_subtype (Finset.univ.filter fun l : Fin s.J => i₀ ≤ l.castSucc)
      (p := fun l => i₀ ≤ l.castSucc) (fun l => by simp) f]
    refine (Finset.sum_subset (fun l hl => ?_) fun l _ hl => hf l hl).symm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi₀.trans (Finset.mem_filter.mp hl).2.1⟩
  have hfilter : ∀ x, (Finset.univ.filter fun y : ι => x ≠ y ∧
      ∃ l : {l : Fin s.J // i₀ ≤ l.castSucc}, ((γ x).2 l.val ∩ (γ y).2 l.val).Nonempty).card ≤
      ∑ l ∈ stepsIn s lo hi, N l^2 := by
    intro x
    refine hinter x _ fun y hy => ?_
    obtain ⟨_, hxy, l, hl⟩ := Finset.mem_filter.mp hy
    exact ⟨hxy, l.val, hl⟩
  have h := hfail ι Fintype.card_pos (fun x l => (γ x).2 l.val) (fun l => N l.val) _
    (fun x l => hN x l.val) hfilter π hπ
  have hexp : ∑ l : {l : Fin s.J // i₀ ≤ l.castSucc}, D.b l.val.val * N l.val =
      ∑ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0), D.b l.val * N l := by
    rw [hsum (fun l => D.b l.val * N l) fun l hl => by simp [hNout l hl]]
    exact (Finset.sum_filter_of_ne (p := fun l => ¬N l = 0)
      fun l _ h0 (h : N l = 0) => h0 (by simp [h])).symm
  have htwo : ∑ l : {l : Fin s.J // i₀ ≤ l.castSucc}, N l.val ≤ m*n := by
    rw [hsum N hNout]
    refine (Finset.sum_le_card_nsmul _ _ m hNm).trans ?_
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left m hn
  have hd : ∑ l ∈ stepsIn s lo hi, N l^2 ≤ n*m^2 := by
    refine (Finset.sum_le_card_nsmul _ _ (m^2) fun l hl =>
      Nat.pow_le_pow_left (hNm l hl) 2).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn
  have herr : (2:ℝ)^(∑ l : {l : Fin s.J // i₀ ≤ l.castSucc}, N l.val) *
      Real.sqrt ((1+((∑ l ∈ stepsIn s lo hi, N l^2 : ℕ) : ℝ)) * (klDiv T E.P).toReal /
        Fintype.card ι) ≤ η := by
    have hd' : ((∑ l ∈ stepsIn s lo hi, N l^2 : ℕ) : ℝ) ≤ n*m^2 := by exact_mod_cast hd
    have hsq : (1+((∑ l ∈ stepsIn s lo hi, N l^2 : ℕ) : ℝ)) * (klDiv T E.P).toReal /
        Fintype.card ι ≤ (η / 2^(m*n))^2 := by
      have h0 : 0 ≤ (klDiv T E.P).toReal / Fintype.card ι := by positivity
      have hpos : (0:ℝ) < 1+n*m^2 := by positivity
      rw [mul_div_assoc]
      refine (mul_le_mul (add_le_add le_rfl hd') hKL h0 hpos.le).trans_eq ?_
      field_simp
    have hroot := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hroot
    refine (mul_le_mul (pow_le_pow_right₀ one_le_two htwo) hroot (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)
  have hreal : (∑ x, (Q x).real (recordedPrescribed D lo hi (γ x).2)) / Fintype.card ι ≤
      Real.exp (-c * ∑ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0), D.b l.val * N l) +
        η := by
    rw [← hexp]
    simp only [← hπQ]
    exact h.trans (add_le_add le_rfl herr)
  have hcard : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hreal)
  rw [ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hQ x
  exact (ofReal_measureReal (measure_ne_top _ _)).symm

end SigmaModel.TiltPathTerm
