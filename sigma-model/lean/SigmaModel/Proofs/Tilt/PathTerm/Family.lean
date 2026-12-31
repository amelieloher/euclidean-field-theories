module

public import SigmaModel.Proofs.Tilt.PathTerm.Averages
public import SigmaModel.Proofs.Tilt.PathTerm.Combine
public import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# One family of translated paths at a fixed schedule (for `TiltPathTerm`, P2:L5719–5733)

The data of one schedule, one tilt and one family of paths, with the constants already chosen.
The gains are the conclusion of `TiltPathGain` and the failures that of `TiltFailRuns`, both at
this tilt.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathTerm

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- There are at most `i - j` steps between the reversed levels `i` and `j`. -/
private theorem card_stepsIn_le (i j : ℕ) (hi : i ≤ s.J) (hj : j ≤ s.J) (ii ij : Fin (s.J+1))
    (hii : ii.val = s.J - i) (hij : ij.val = s.J - j) : (stepsIn s ii ij).card ≤ i - j := by
  have h : ∀ l ∈ stepsIn s ii ij, l.val ∈ Finset.Ico (s.J - i) (s.J - j) := by
    intro l hl
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hl).2
    have h1' : ii.val ≤ l.val := h1
    have h2' : l.val + 1 ≤ ij.val := h2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have := Finset.card_le_card_of_injOn (s := stepsIn s ii ij)
    (t := Finset.Ico (s.J - i) (s.J - j)) (fun l => l.val) h fun a _ b _ hab => Fin.ext hab
  rw [Nat.card_Ico] at this
  omega

/-- The weight of an ordinary step is at most one. -/
private theorem Q_le_one {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid) (Y : g.Y) (x : g.X) :
    g.Q φ Y x ≤ 1 := by
  have h0 : ∀ z : g.X, 0 ≤ g.raw φ Y z := by
    intro z
    unfold Grid.raw
    split_ifs
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · exact le_rfl
  unfold Grid.Q
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun z _ => h0 z) (Finset.mem_univ x))
    (Finset.sum_nonneg fun z _ => h0 z)

/-- The strengths between the reversed levels `i` and `j`, and the ratio at the two ends. -/
private theorem strengths (r : Cal.Rules) (hv : r.Valid) (E : Cal.Reference D true)
    (hE : E.Valid r) (i j : ℕ) (hij : j < i) (hi : i ≤ s.J) (ii ij : Fin (s.J+1))
    (hiv : ii.val = s.J - i) (hjv : ij.val = s.J - j) :
    (∀ l ∈ stepsIn s ii ij, 1 ≤ D.b l.val ∧ D.b l.val ≤ max 1 (r.CL * (s.H+i))) ∧
      (r.CL^2)⁻¹ ≤ D.b ii.val / D.b ij.val ∧
      D.b ii.val / D.b ij.val ≤ max 1 (r.CL^2 * (s.H+i)) := by
  have hCL : 0 < r.CL := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hH, _, hlev, _⟩ := hE.1.2.2.2.2.2.2.2.2.2.1
  have h1H : 1 ≤ s.H := hs.2.2.2.2.1
  have hlo : ∀ n ≤ s.J, (s.H + (s.J - n : ℕ))/r.CL ≤ D.b n := fun n hn => (hlev n hn).2.1
  have hhi : ∀ n ≤ s.J, D.b n ≤ r.CL * (s.H + (s.J - n : ℕ)) := fun n hn => (hlev n hn).2.2
  refine ⟨fun l hl => ?_, ?_⟩
  · have h1 : ii.val ≤ l.val := ((Finset.mem_filter.mp hl).2).1
    have hl' : l.val ≤ s.J := l.isLt.le
    refine ⟨h1H.trans (hH l.val hl'), (hhi l.val hl').trans (le_trans ?_ (le_max_right _ _))⟩
    have : (s.J - l.val : ℕ) ≤ i := by omega
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (by exact_mod_cast this)) hCL.le
  · have ei : s.J - (s.J - i) = i := by omega
    have ej : s.J - (s.J - j) = j := by omega
    rw [hiv, hjv]
    have a1 := hlo (s.J - i) (by omega)
    have a2 := hhi (s.J - i) (by omega)
    have b1 := hlo (s.J - j) (by omega)
    have b2 := hhi (s.J - j) (by omega)
    rw [ei] at a1 a2
    rw [ej] at b1 b2
    have hji : (j:ℝ) ≤ i := by exact_mod_cast hij.le
    have hHi : 0 < s.H + i := by
      have : (0:ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hHj : 1 ≤ s.H + j := by
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hbj : 0 < D.b (s.J - j : ℕ) := lt_of_lt_of_le (div_pos (by linarith) hCL) b1
    constructor
    · rw [le_div_iff₀ hbj]
      calc (r.CL^2)⁻¹ * D.b (s.J - j : ℕ)
          ≤ (r.CL^2)⁻¹ * (r.CL * (s.H + j)) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ = (s.H + j)/r.CL := by field_simp
        _ ≤ (s.H + i)/r.CL := div_le_div_of_nonneg_right (by linarith) hCL.le
        _ ≤ D.b (s.J - i : ℕ) := a1
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ hbj]
      have h1 : r.CL ≤ r.CL^2 * D.b (s.J - j : ℕ) := by
        have h2 : 1/r.CL ≤ D.b (s.J - j : ℕ) :=
          le_trans (div_le_div_of_nonneg_right hHj hCL.le) b1
        calc r.CL = r.CL^2 * (1/r.CL) := by field_simp
          _ ≤ r.CL^2 * D.b (s.J - j : ℕ) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      calc D.b (s.J - i : ℕ) ≤ r.CL * (s.H + i) := a2
        _ ≤ (r.CL^2 * D.b (s.J - j : ℕ)) * (s.H + i) := mul_le_mul_of_nonneg_right h1 hHi.le
        _ = r.CL^2 * (s.H + i) * D.b (s.J - j : ℕ) := by ring

/-- The bound of one family of translated paths at one schedule and one tilt. The constants:
`c` and `Kg` of the failures and the gains, the exponents `a = s`, `e = 1/q'`, the error size `t`
and the bounds `U, U₁` of the other factors. -/
theorem family_bound (hMargin : TiltMarginChain.Stmt) (hRec : TiltRecordedReference.Stmt)
    (hRuns : TiltDescentRuns.Stmt) {r : Cal.Rules} (hv : r.Valid)
    (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ) (hC : 1 ≤ C)
    (H C₀ c₀ p a e c Kg K : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hpa : p ≤ a) (he0 : 0 < e) (he1 : e ≤ 1) (hsum : p/a + 2*e = 1) (hCs : 0 < Cs a)
    (hKg : 1 ≤ Kg) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hK1 : 1 ≤ K)
    (hKstep : C * max (Cs a) 1 * 2 * Kg ≤ K)
    (hKpre : Kg * ((r.CL^2)⁻¹)^(5/4*p - 2) * C₀^p ≤ K)
    (i j m : ℕ) (hij : j < i) (δ t U U₁ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hU1 : 1 ≤ U)
    (hUX : C₀^p ≤ U) (hUY : Kg^(1+(i-j)) * (max 1 (r.CL^2 * (H+i)))^2 ≤ U)
    (hU₁ : (max 1 (K * (max 1 (r.CL * (H+i)))^(2*P)))^(m*(i-j)) ≤ U₁)
    (hδ : U₁ * (7 * U^2 * t) ≤ δ)
    (hsH : s.H = H) (E : Cal.Reference D true) (hE : E.Valid r)
    (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T] (hklne : klDiv T E.P ≠ ∞)
    (hi : i ≤ s.J) (hj : j ≤ s.J) (ik ii ij : Fin (s.J+1)) (hiv : ii.val = s.J - i)
    (hjv : ij.val = s.J - j) (hik : ik ≤ ii)
    (G : Finset (s.LevelSite true (Fin.last s.J))) (hGpos : 0 < G.card)
    (hKL : (klDiv T E.P).toReal / G.card ≤
      (t^(1/e) / 2^(m*(i-j)))^2 / (1+(i-j : ℕ)*m^2))
    (hfail : ∀ P' : Measure (RecordedRun D), IsRecorded r E P' →
      ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
      ∀ (prescr : A → ∀ l : {l : Fin s.J // ik ≤ l.castSucc},
          Finset (s.grid hs true l.val).TestLabel)
        (N : {l : Fin s.J // ik ≤ l.castSucc} → ℕ) (d : ℕ),
        (∀ x l, (prescr x l).card = N l) →
        (∀ x, (Finset.univ.filter fun y : A =>
          x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty).card ≤ d) →
      ∀ π : A → Measure (RecordsFrom D ik × RecordsFrom D ik),
        (∀ x, Bg.IsCoupling ((recordedLift E P' ik T).map (recordsFrom D ik))
          (P'.map (recordsFrom D ik)) (π x)) →
        (∑ x, (π x).real {z | ∀ l, prescr x l ⊆
            recordFailures D l.val (z.1 l) ∪ recordFailures D l.val (z.2 l)}) / Fintype.card A ≤
          Real.exp (-c * ∑ l, D.b l.val.val*N l) +
            2^(∑ l, N l)*Real.sqrt ((1+(d : ℝ))*(klDiv T E.P).toReal / Fintype.card A))
    (N₀ : ℕ)
    (hgain : ∀ I ⊆ stepsIn s ii ij, ∀ b : Fin (s.J+1) → Site 0 0,
      (∀ k, ii ≤ k → k ≤ ij → b k ∈ offsetBox N₀) →
      (∀ x ∈ G, ∀ l ∈ I,
        (s.grid hs true l).index (placed s.L (s.J-l.castSucc.val) x (b l.castSucc)) =
          placed s.L (s.J-l.succ.val) x (b l.succ)) →
      (∀ x ∈ G, (∫⁻ z, ENNReal.ofReal
          (pathGain (hs := hs) r.φ I (fun k => placed s.L (s.J-k.val) x (b k)) z)^(p/e) ∂E.P) ≤
        ENNReal.ofReal
          (Kg^(1+(stepsIn s ii ij).card-I.card) *
            (D.b ii.val / D.b ij.val)^(5/4*(p/e)))) ∧
      (∑ x : G, ∫⁻ z, ENNReal.ofReal
          (pathGain (hs := hs) r.φ I (fun k => placed s.L (s.J-k.val) x.val (b k)) z)^(p/e)
          ∂(E.Uk ik T)) / (G.card : ℝ≥0∞) ≤
        ENNReal.ofReal
          (Kg^(1+(stepsIn s ii ij).card-I.card) *
            (D.b ii.val / D.b ij.val)^(5/4*(p/e)) + t^(1/e)))
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l))
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (π : G → Measure (FieldPair s ii))
    (hπ : ∀ x, Bg.IsCoupling ((E.Uk ik T).map (Cal.Run.v ii)) (E.P.map (Cal.Run.v ii)) (π x))
    (Q : G → Measure (DescentSample D))
    (hQ : ∀ x, IsDescent D ii ij κ (π x) (Q x))
    (γ : s.LevelSite true (Fin.last s.J) → BlockPath s hs) (N : Fin s.J → ℕ)
    (q : Fin s.J → ℝ) (b : Fin (s.J+1) → Site 0 0)
    (hpath : ∀ x ∈ G, IsPath D ii ij m (γ x))
    (hcard : ∀ x ∈ G, ∀ l, ((γ x).2 l).card = N l)
    (hq : ∀ x ∈ G, ∀ l ∈ stepsIn s ii ij, N l = 0 →
      (s.grid hs true l).Q r.φ ((γ x).1 l.succ) ((γ x).1 l.castSucc) = q l)
    (hb : ∀ k, ii ≤ k → k ≤ ij → b k ∈ offsetBox N₀ ∧
      ∀ x ∈ G, (γ x).1 k = placed s.L (s.J-k.val) x (b k))
    (hinter : ∀ x ∈ G, (G.filter fun x' => x ≠ x' ∧
      ∃ l, ((γ x).2 l ∩ (γ x').2 l).Nonempty).card ≤ ∑ l ∈ stepsIn s ii ij, N l^2)
    (hend : (∑ x : G, ∫⁻ z, edist (z.1 (placed s.L i x.val (b ii)))
        (z.2 (placed s.L i x.val (b ii))) ∂π x) / (G.card : ℝ≥0∞) ≤
      ENNReal.ofReal (C₀ * Real.exp (-c₀*(H+i)) + t^(1/p))) :
    (∑ x : G, ∫⁻ ω, (pathWeight r.φ C P ii ij ω (γ x.val))^p *
        (chordAt ω ii ((γ x.val).1 ii))^p ∂Q x) / (G.card : ℝ≥0∞) ≤
      ENNReal.ofReal ((∏ l ∈ stepsIn s ii ij,
          if N l = 0 then (q l)^p else
            (K*D.b l.val^(2*P))^N l * Real.exp (-(c*e)*D.b l.val*N l)) *
        (K*(D.b ii.val / D.b ij.val)^2 * Real.exp (-c₀*p*(H+i))) + δ) := by
  have hiij : ii ≤ ij := by
    change ii.val ≤ ij.val
    omega
  have hGne : Nonempty G := (Finset.card_pos.mp hGpos).to_subtype
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hGpos
  have hT : T ≪ E.P := (klDiv_ne_top_iff.mp hklne).1
  -- the two runs
  obtain ⟨P', hP'⟩ := hRec r hv s hs D E hE
  have := hP'.1
  obtain ⟨hrun, hfirst, hsecond, hlaws⟩ :=
    hRuns r hv s hs D E hE P' hP' C P Cs κ hκ ik ii ij hik hiij
  have hQlaw := fun x : G => hlaws T hT (π x) (hπ x) (Q x) (hQ x)
  have hlift := recordedLift_map_fst r E hE P' hP' ik T hT
  -- the steps
  have hScard : (stepsIn s ii ij).card ≤ i - j := card_stepsIn_le i j hi hj ii ij hiv hjv
  have hbdata : ∀ l : Fin s.J, letI := (D.steps true l).order
      (D.steps true l).data.b = D.b l.val := fun l => by
    let := (D.steps true l).order
    exact ((hE.1.2.2.2.2.2.2.1 true).2.2.1 l).2.2.2.2.1
  obtain ⟨hbS, hxlo, hxhi⟩ := strengths r hv E hE i j hij hi ii ij hiv hjv
  rw [hsH] at hbS hxhi
  have hpx₀ := hpath x₀ hx₀
  have hN0 : ∀ x : G, ∀ l, (γ x).2 l = ∅ ↔ N l = 0 := fun x l => by
    rw [← hcard x x.2 l, Finset.card_eq_zero]
  have hNout : ∀ l ∉ stepsIn s ii ij, N l = 0 := fun l hl =>
    (hN0 ⟨x₀, hx₀⟩ l).1 (hpx₀.2.1 l hl)
  have hNm : ∀ l ∈ stepsIn s ii ij, N l ≤ m := by
    intro l hl
    rw [← hcard x₀ hx₀ l]
    rcases hpx₀.1 l hl with h | h
    · rw [h.1]; exact Nat.zero_le _
    · exact h.2.1
  have hbump : IsBump r.φ := hv.2.2.2.1
  have hqS : ∀ l ∈ stepsIn s ii ij, N l = 0 → 0 ≤ q l ∧ q l ≤ 1 := by
    intro l hl h0
    rw [← hq x₀ hx₀ l hl h0]
    exact ⟨CompactGridFacts.Q_nonneg hbump _ _ _, Q_le_one hbump _ _ _⟩
  let y : G → ∀ k : Fin (s.J+1), s.LevelSite true k :=
    fun x k => placed s.L (s.J-k.val) x.val (b k)
  have hγy : ∀ x : G, ∀ k, ii ≤ k → k ≤ ij → (γ x).1 k = y x k :=
    fun x k h1 h2 => (hb k h1 h2).2 x x.2
  have hsucc : ∀ l ∈ stepsIn s ii ij,
      ii ≤ l.succ ∧ l.succ ≤ ij ∧ ii ≤ l.castSucc ∧ l.castSucc ≤ ij := by
    intro l hl
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hl).2
    have h3 : l.castSucc ≤ l.succ := (Fin.castSucc_lt_succ (i := l)).le
    exact ⟨h1.trans h3, h2, h1, h3.trans h2⟩
  have hIS : (stepsIn s ii ij).filter (fun l => N l = 0) ⊆ stepsIn s ii ij :=
    Finset.filter_subset _ _
  have hyI : ∀ x ∈ G, ∀ l ∈ (stepsIn s ii ij).filter (fun l => N l = 0),
      (s.grid hs true l).index (placed s.L (s.J-l.castSucc.val) x (b l.castSucc)) =
        placed s.L (s.J-l.succ.val) x (b l.succ) := by
    intro x hx l hl
    obtain ⟨hlS, h0⟩ := Finset.mem_filter.mp hl
    obtain ⟨c1, c2, c3, c4⟩ := hsucc l hlS
    have he : (γ x).2 l = ∅ := (hN0 ⟨x, hx⟩ l).2 h0
    rcases (hpath x hx).1 l hlS with h | h
    · have hidx := h.2
      rw [hγy ⟨x, hx⟩ _ c3 c4, hγy ⟨x, hx⟩ _ c1 c2] at hidx
      exact hidx
    · let := (D.steps true l).order
      have hA := h.1
      rw [he] at hA
      simp [connectedTouching] at hA
  obtain ⟨hgP, hgU⟩ := hgain _ hIS b (fun k h1 h2 => (hb k h1 h2).1) hyI
  have hIJ : 1 + (stepsIn s ii ij).card -
      ((stepsIn s ii ij).filter fun l => N l = 0).card =
      1 + ((stepsIn s ii ij).filter fun l => ¬N l = 0).card := by
    have : ((stepsIn s ii ij).filter fun l => N l = 0).card +
        ((stepsIn s ii ij).filter fun l => ¬N l = 0).card = (stepsIn s ii ij).card :=
      Finset.card_filter_add_card_filter_not _
    omega
  rw [hIJ] at hgP hgU
  -- the four averages
  have hGι : (G.card : ℝ≥0∞) = (Fintype.card G : ℝ≥0∞) := by rw [Fintype.card_coe]
  have hA₁ : (∑ x : G, ∫⁻ ω,
        firstGain r.φ ((stepsIn s ii ij).filter fun l => N l = 0) (y x) ω ^ (p/e) ∂Q x) /
        Fintype.card G ≤
      ENNReal.ofReal (Kg^(1 + ((stepsIn s ii ij).filter fun l => ¬N l = 0).card) *
        (D.b ii.val/D.b ij.val)^(5/4*(p/e)) + t^(1/e)) := by
    rw [← hGι]
    refine le_of_eq_of_le ?_ hgU
    congr 1
    exact Finset.sum_congr rfl fun x _ =>
      lintegral_firstGain r.φ _ hIS (y x) (Q x) hfirst hrun _ (hQlaw x).1 _ hlift _
  have hA₂ : (∑ x : G, ∫⁻ ω,
        secondGain r.φ ((stepsIn s ii ij).filter fun l => N l = 0) (y x) ω ^ (p/e) ∂Q x) /
        Fintype.card G ≤
      ENNReal.ofReal (Kg^(1 + ((stepsIn s ii ij).filter fun l => ¬N l = 0).card) *
        (D.b ii.val/D.b ij.val)^(5/4*(p/e))) := by
    refine ENNReal.div_le_of_le_mul ((Finset.sum_le_sum fun x _ =>
      (lintegral_secondGain r.φ _ hIS (y x) (Q x) hsecond hrun _ (hQlaw x).2 _
        hP'.2.1 _).trans_le (hgP x x.2)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hA₀ := endpoint_average hMargin r hv E hE C P Cs κ hκ ik ii ij hik hiij T hT
    (ι := G) (fun x => π x) (fun x => hπ x) (fun x => Q x) (fun x => hQ x) m (fun x => γ x)
    (fun x => hpath x x.2) N (fun x l => hcard x x.2 l) a ha0 ha1 hCs.le
    (fun l hl => (hbS l hl).1) (C₀ * Real.exp (-c₀*(H+i)) + t^(1/p)) (by
      have hii : s.J - ii.val = i := by omega
      have hy : ∀ x : G, (γ x).1 ii = placed s.L i x.val (b ii) := fun x => by
        have h := hγy x ii le_rfl hiij
        simp only [y, hii] at h
        exact h
      simp only [hy]
      rw [← hGι]
      exact hend)
  have hKL' : (klDiv T E.P).toReal / (Fintype.card G : ℝ) ≤
      (t^(1/e) / 2^(m*(i-j)))^2 / (1+(i-j : ℕ)*m^2) := by
    rwa [Fintype.card_coe]
  obtain ⟨hRm, hA₃⟩ := failure_average hv E P' hP' c ik ii ij hik T (hfail P' hP')
    hrun hfirst hsecond G (fun x => Q x) (fun x => (hQ x).1) (fun x => (hQlaw x).1)
    (fun x => (hQlaw x).2) (fun x => γ x) N (fun x l => hcard x x.2 l) hNout m (i-j) hNm hScard
    (fun x F hF => by
      refine le_trans ?_ (hinter x x.2)
      refine Finset.card_le_card_of_injOn Subtype.val (fun z hz => ?_)
        Subtype.val_injective.injOn
      obtain ⟨hne, hl⟩ := hF z hz
      exact Finset.mem_filter.mpr ⟨z.2, fun h => hne (Subtype.ext h), hl⟩)
    (t^(1/e)) (Real.rpow_nonneg ht0 _) hKL'
  -- Hölder
  have hE₀ : Real.exp (-c₀*p*(H+i)) = Real.exp (-c₀*(H+i))^p := by
    rw [← Real.exp_mul]; ring_nf
  have hH0 : 0 ≤ H + i := by
    have h1 : 1 ≤ s.H := hs.2.2.2.2.1
    have h2 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hE₁ : Real.exp (-c₀*(H+i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hc₀ hH0))
  have hθ : 0 < (r.CL^2)⁻¹ := by
    have hCL : 0 < r.CL := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    positivity
  rw [hGι, hE₀]
  exact combine r.φ C P ii ij (ι := G) (fun x => Q x) (fun x => γ x) N q y
    (fun x l => hcard x x.2 l) hbdata (fun x l hl h0 => hq x x.2 l hl h0)
    (fun x l hl => (hγy x _ (hsucc l hl).1 (hsucc l hl).2.1).symm) hRm m (i-j) (Cs a) Kg K p a e
    (D.b ii.val/D.b ij.val) ((r.CL^2)⁻¹) (max 1 (r.CL^2 * (H+i))) C₀
    (Real.exp (-c₀*(H+i))) c t U U₁ δ (max 1 (r.CL * (H+i))) hC hCs.le hKg hp0 hp1 ha0 hpa he0
    he1 hsum hθ hxlo hxhi (le_max_left _ _) hC₀ (Real.exp_pos _).le hE₁ hc ht0 ht1 hK1 hKstep
    hKpre hbS hqS hNm hScard hU1 hUX hUY hU₁ hδ hA₀ hA₁ hA₂ hA₃

end SigmaModel.TiltPathTerm
