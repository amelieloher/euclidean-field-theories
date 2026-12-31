module

public import SigmaModel.Statements.Tilt.DescentRuns
public import SigmaModel.Statements.Tilt.FailRuns
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Tilt.PathAssembly
public import SigmaModel.Proofs.Tilt.LargeComponents.Steps
public import SigmaModel.Proofs.Tilt.LargeComponents.Sums

/-!
# `TiltLargeComponents` (u.tilt.largecomp, P2:L5695–5711)

On the event `G_m` some step of the descent has a connected set of `m+1` failed labels which
touches a path square. The number of such sets is polylogarithmic in the strength to the power
of `m`, the sets for one anchor offset and one choice of index meet for few anchors, and
`TiltFailRuns` bounds the probability of each family on average over the anchors.

The statements used and not proved here are `TiltRecordedReference`, `TiltDescentRuns`,
`TiltFailRuns` and `TiltExceptionalCount`. The constants are chosen with `ρ₀ = 0`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltLargeComponents

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The strengths of the steps between the depths `j` and `i`, from the clock (P2:L5617–5620). -/
private theorem strength_bounds {r : Cal.Rules} (hD : r.ChainInput D) (hCL : 0 < r.CL)
    {H : ℝ} (hsH : s.H = H) {i j : ℕ} (l : Fin s.J) (hj : j ≤ s.J - l.succ.val + 1)
    (hi : s.J - l.succ.val + 1 ≤ i) :
    (H+j)/r.CL ≤ D.b l.val ∧ D.b l.val ≤ r.CL*(H+i) := by
  have hclock := hD.2.2.2.2.2.2.2.2.2.1
  have hbounds := (hclock.2.2.2.2.1 l.val l.isLt.le).2
  have hnl : s.J - l.val = s.J - l.succ.val + 1 := by
    have := l.isLt
    rw [Fin.val_succ]; omega
  rw [hnl, hsH] at hbounds
  constructor
  · refine le_trans ?_ hbounds.1
    gcongr
  · refine hbounds.2.trans ?_
    gcongr

/-- The anchors of one step and one offset: `TiltFailRuns` for each choice of the sets. -/
private theorem offset_bound {r : Cal.Rules} (hD : r.ChainInput D) {C' : ℝ} {P' : ℕ}
    (hExc : CountBounds r C' P') (hsL : 0 < s.L) (c ε KL : ℝ) (k : Fin (s.J+1)) (l : Fin s.J)
    (hl : k ≤ l.castSucc) (m Mmax : ℕ)
    (hM : Nat.ceil (C'*(1+Real.log (D.b l.val))^P') ≤ Mmax)
    (G : Finset (s.LevelSite true (Fin.last s.J)))
    (π : G → Measure (RecordsFrom D k × RecordsFrom D k))
    (Q : G → Measure (DescentSample D)) [∀ x, IsFiniteMeasure (Q x)]
    (hfail : ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
      ∀ (prescr : A → ∀ t : {t : Fin s.J // k ≤ t.castSucc},
          Finset (s.grid hs true t.val).TestLabel)
        (N : {t : Fin s.J // k ≤ t.castSucc} → ℕ) (d : ℕ) (p : A → G),
        (∀ x t, (prescr x t).card = N t) →
        (∀ x, (Finset.univ.filter fun y : A =>
          x ≠ y ∧ ∃ t, (prescr x t ∩ prescr y t).Nonempty).card ≤ d) →
        Function.Injective p →
        (∑ x, (π (p x)).real {z | ∀ t, prescr x t ⊆
            recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)}) /
            Fintype.card A ≤
          Real.exp (-c * ∑ t, D.b t.val.val*N t) +
            2^(∑ t, N t)*Real.sqrt ((1+(d : ℝ))*KL / Fintype.card A))
    (hev : ∀ (x : G) (B : Finset (s.grid hs true l).TestLabel),
      π x {z | ∀ t : {t : Fin s.J // k ≤ t.castSucc},
          Function.update (β := fun t => Finset (s.grid hs true t).TestLabel)
            (fun _ => ∅) l B t.val ⊆
          recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)} =
        Q x (failsAt D l B))
    (hKL0 : 0 ≤ KL) (hε : 0 ≤ ε) (hKL : KL ≤ ε * G.card) (a : Site 0 0) :
    ∑ x : G, ∑ B ∈ exSets D l (placed s.L (s.J - l.succ.val) x.val a) m,
        Q x (failsAt D l B) ≤
      ENNReal.ofReal
        (((2*(Nat.ceil (C'*(1+Real.log (D.b l.val))^P'))^2)^(m+1) : ℕ) *
          ((G.card : ℝ) * (Real.exp (-c * (D.b l.val * (m+1))) +
            2^(m+1) * Real.sqrt
              ((1+(((2*(Mmax*(m+1) + Mmax*(m+1))+1)^2 : ℕ) : ℝ))*ε)))) := by
  have hGtype : Fintype.card G = G.card := Fintype.card_coe G
  refine anchor_sum hD hExc hsL l m Mmax hM a G Q _ fun G' B hB hdeg => ?_
  rw [← hGtype]
  exact family_bound (fun t => D.b t.val) c ε KL k l hl m _ π Q hfail hev hKL0 hε
    (by rwa [hGtype]) G' B hB hdeg

end SigmaModel.TiltLargeComponents

namespace SigmaModel

open TiltLargeComponents

/-- u.tilt.largecomp (P2:L5695–5711), from the records of the descent, the prescribed failures
and the count of the exceptional choices. -/
theorem TiltLargeComponents.proof_of (hRec : TiltRecordedReference.Stmt)
    (hRuns : TiltDescentRuns.Stmt) (hFail : TiltFailRuns.Stmt)
    (hExc : TiltExceptionalCount.Stmt) : TiltLargeComponents.Stmt := by
  refine Tilt.calRules_mono (fun r hv hY _ => ?_) hFail
  intro C P Cs _ _
  have hv' := hv
  obtain ⟨_, hL, _, _, _, _, _, _, _, _, _, _, _, _, hCL, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hCm, hcD, hcP, _⟩ := hv'
  obtain ⟨H₀, c, hH₀, hc, hfail⟩ := hY
  obtain ⟨C', P', hC', hexc⟩ := hExc r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
  obtain ⟨b₀, hb₀, hsmall⟩ := exists_log_small C' hC' P' c hc
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := hH₀.trans hH
  refine ⟨⌈r.CL*b₀⌉₊ + 1, c/(2*r.CL), Nat.le_add_left 1 _, div_pos hc (by linarith), ?_⟩
  intro j hj A _ i hi
  have hjr : r.CL*b₀ ≤ (j:ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    omega
  refine ⟨0, fun ρ _ => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = pathRadius r.L ρ 1 (offsetRadius A) j i := ⟨_, rfl⟩
  have hCi : (0:ℝ) < (i:ℝ)*(2*(F:ℝ)+1)^2 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) one_pos
  refine ⟨_, hCi, fun m _ δ hδ k hk => ?_⟩
  obtain ⟨Mmax, hMmax⟩ : ∃ M, M = ⌈C'*(1+Real.log (max 1 (r.CL*(H+i))))^P'⌉₊ := ⟨_, rfl⟩
  obtain ⟨Nmax, hNmax⟩ : ∃ N : ℕ, N = (2*Mmax^2)^(m+1) := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ d : ℕ, d = (2*(Mmax*(m+1) + Mmax*(m+1))+1)^2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
    Z = ((2*(F*(1+m))+1)^2 : ℕ) * (Nmax : ℝ) * 2^(m+1) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg zero_le_two _)
  have hW0 : 0 ≤ (i:ℝ)*Z := mul_nonneg (Nat.cast_nonneg _) hZ0
  have hW1 : 0 < δ/((i:ℝ)*Z+1) := div_pos hδ (by linarith)
  obtain ⟨ε, hε0, hsqrt⟩ := exists_tolerance δ ((i:ℝ)*Z) hδ hW0 dd
  refine ⟨1, H, ε, one_pos, le_rfl, hε0, ?_⟩
  intro s hs D hsH _ hj' E hE _ o h hh h2h T _ hKL hk' hi' ik ii ij G κ hκ π hπ Q hQ
  have hCI := hE.1
  have hsL : s.L = r.L := hCI.2.1
  have hikii : ik ≤ ii := by
    change s.J - k ≤ s.J - i; omega
  have hiiij : ii ≤ ij := by
    change s.J - i ≤ s.J - j; omega
  have hfin : klDiv T E.P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hac : T ≪ E.P := by
    by_contra hcon
    exact hfin (klDiv_of_not_ac hcon)
  -- the records of the two runs
  obtain ⟨Pm, hPm⟩ := hRec r hv s hs D E hE
  have hPp : IsProbabilityMeasure Pm := hPm.1
  obtain ⟨hrun, hfirst, hsecond, hlaws⟩ :=
    hRuns r hv s hs D E hE Pm hPm C P Cs κ hκ ik ii ij hikii hiiij
  have hQp : ∀ x, IsProbabilityMeasure (Q x) := fun x => (hQ x).1
  have hrec := fun x : G =>
    exists_record_coupling E Pm ik ii ij hikii T (Q x) hrun hfirst hsecond
      (hlaws T hac (π x) (hπ x) (Q x) (hQ x)).1 (hlaws T hac (π x) (hπ x) (Q x) (hQ x)).2
  choose πr hπr hev using hrec
  -- the square of anchors
  have hGcard : G.card = h^2 := by
    have := s.levelNeZero hs true (Fin.last s.J)
    refine Tilt.PathAsm.card_square o h ?_
    change h ≤ s.sideAt true s.J
    omega
  have hGpos : 0 < G.card := by rw [hGcard]; exact pow_pos hh 2
  have hKLr : (klDiv T E.P).toReal ≤ ε * (G.card : ℝ) := by
    rw [hGcard]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
    rwa [ENNReal.toReal_ofReal (mul_nonneg hε0.le (sq_nonneg _)), ← Nat.cast_pow] at this
  have hfail' := hfail s hs D (hsH.symm ▸ hH) E hE Pm hPm ik T hfin
  -- one step
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-(c/(2*r.CL)) * (H+j) * m) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact Real.exp_nonneg _
  obtain ⟨T₁, hT₁⟩ : ∃ T : ℝ, T = (2*(F:ℝ)+1)^2 * (1+(m:ℝ))^2 * e +
      Z * (δ/((i:ℝ)*Z+1)) := ⟨_, rfl⟩
  have hT₁0 : 0 ≤ T₁ := by
    rw [hT₁]
    exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) he0)
      (mul_nonneg hZ0 hW1.le)
  have hstep : ∀ l ∈ stepsIn s ii ij,
      ∑ x : G, ∑ a ∈ offsetBox (pathRadius s.L ρ m (offsetRadius A) j (s.J - l.succ.val)),
        ∑ B ∈ exSets D l (placed s.L (s.J - l.succ.val) x.val a) m,
          Q x (failsAt D l B) ≤ ENNReal.ofReal ((G.card : ℝ) * T₁) := by
    intro l hl
    have hmem := PathSumAsm.mem_stepsIn.mp hl
    have hdepth := (PathSumAsm.step_depth hi' hj' l).mp hl
    have hni : s.J - l.succ.val ≤ i := by
      have := l.isLt
      rw [Fin.val_succ]; omega
    have hjn : j ≤ s.J - l.succ.val + 1 := by
      have := l.isLt
      rw [Fin.val_succ]; omega
    have hni1 : s.J - l.succ.val + 1 ≤ i := by
      have := l.isLt
      rw [Fin.val_succ]; omega
    obtain ⟨hbL, hbU⟩ := strength_bounds hCI hCL hsH l hjn hni1
    have hbb : b₀ ≤ D.b l.val := by
      refine le_trans ?_ hbL
      rw [le_div_iff₀ hCL]
      have : (0:ℝ) ≤ H := by linarith
      linarith
    have hb1 : 1 ≤ D.b l.val := (step_facts hCI hexc l m).1
    obtain ⟨hMmax', hmain⟩ := step_numbers C' hC' P' c b₀ hc hsmall (D.b l.val) ((H+j)/r.CL)
      (r.CL*(H+i)) hb1 hbb hbL hbU m
    rw [← hMmax] at hMmax'
    rw [show -(c/2) * ((H+j)/r.CL) * m = -(c/(2*r.CL)) * (H+j) * m by field_simp, ← he] at hmain
    have hNN : (2*(⌈C'*(1+Real.log (D.b l.val))^P'⌉₊)^2)^(m+1) ≤ Nmax := by
      rw [hNmax]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hMmax' 2)) _
    have hsl : 0 < s.L := by
      have : 10 ≤ r.L := hL
      omega
    have hbox : (offsetBox (pathRadius s.L ρ m (offsetRadius A) j (s.J - l.succ.val))).card ≤
        (2*(F*(1+m))+1)^2 := by
      have h1 : pathRadius s.L ρ m (offsetRadius A) j (s.J - l.succ.val) ≤ F*(1+m) := by
        refine (PathSumAsm.pathRadius_mono hsl _ _ _ _ hni).trans ?_
        rw [hF, ← hsL]
        exact pathRadius_le_mul _ _ _ _ _ _
      rw [card_offsetBox]
      exact Nat.pow_le_pow_left (by omega) 2
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = δ/((i:ℝ)*Z+1) := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := hw ▸ hW1.le
    have hsq : Real.sqrt ((1+(dd:ℝ))*ε) = w := hsqrt.trans hw.symm
    have herr : Z * w = ((2*(F*(1+m))+1)^2 : ℕ) * (Nmax : ℝ) * (2^(m+1) * w) := by
      rw [hZ]; ring
    rw [Finset.sum_comm, hT₁, ← hw, herr]
    refine offsets_le _ _ G.card _ Nmax F m _ e _ (fun a _ => ?_) hbox hNN hmain
      (Real.exp_nonneg _) (mul_nonneg (pow_nonneg zero_le_two _) hw0)
    rw [← hsq, hdd]
    exact offset_bound hCI hexc hsl c ε (klDiv T E.P).toReal ik l (hikii.trans hmem.1) m Mmax
      hMmax' G πr Q
      (fun α _ _ hα prescr Nl d p hNl hd _ =>
        hfail' α hα prescr Nl d hNl hd (fun y => πr (p y)) (fun y => hπr (p y)))
      (fun x B => hev x l hmem.1 hmem.2 B) ENNReal.toReal_nonneg hε0.le hKLr a
  -- the union bound and the average
  refine (average_le (stepsIn s ii ij) i G.card (PathSumAsm.card_steps hi' hj') hGpos _ _
    (fun x => measure_largeBad_le (Q x) ii ij ρ m _ j x.val)
    T₁ hT₁0 hstep).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hT₁, ← he]
  exact total_le i F m e δ Z he0 hδ hZ0

end SigmaModel
