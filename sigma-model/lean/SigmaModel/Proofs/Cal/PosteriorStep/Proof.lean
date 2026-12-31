module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.PosteriorStep.Observation

/-!
# `CalPosteriorStep`: one reverse step (p.cal.posterior, P2:L4657–4699)

Agreement and covariance of tests bounded by one under one reverse step, from the positive free
density of the pinned residual fields (`CalPinnedKernel`), the exterior comparison e.cal.exterior
(`CalPinnedExterior`) and the agreement of the residual fields (`CalResidualAgreement`).

The initial step and the appended cutoffs only undo histories, so l.hist.local gives both bounds.
For an observation step the agreement takes the residual agreement on the sites within half of
the radius, and the covariance takes a quarter of the separation for the histories, the locality
of the history means and the exterior comparison.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal Hist CalReverseMGF CalPosteriorStep

/-- p.cal.posterior for one reverse step (P2:L4657–4699), from the pinned residual kernels, the
exterior comparison and the residual agreement. -/
theorem CalPosteriorStep.proof_of (ker : CalPinnedKernel.Stmt) (ext : CalPinnedExterior.Stmt)
    (agree : CalResidualAgreement.Stmt) : CalPosteriorStep.Stmt := by
  unfold CalPinnedKernel.Stmt at ker
  unfold CalPinnedExterior.Stmt at ext
  unfold CalResidualAgreement.Stmt at agree
  unfold CalPosteriorStep.Stmt
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and ext agree)
  rintro r hr ⟨⟨C₁, c₁, hC₁, hc₁, H₁, hH₁, ext⟩, C₂, c₂, P₂, hC₂, hc₂, H₂, hH₂, agree⟩
  have hr' := hr
  unfold Rules.Valid at hr'
  obtain ⟨hn, -, -, -, htv, -, -, -, -, -, -, ha₂, hmesh, -, -, -, -, hα, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hCmove, hcDrop, hcPath, -⟩ := hr'
  have htv' := htv
  unfold Tests.Valid at htv'
  obtain ⟨-, -, -, -, hτ, -, -, -, -, -, hσ, -⟩ := htv'
  obtain ⟨H₃, -, ker⟩ := ker r hr
  obtain ⟨E₀, v, b₀, hE₀, hv, hb₀, hist⟩ := history_facts r.α hα r.n hn r.Cmove r.Pmove r.cDrop
    r.cPath r.s₀ hCmove hcDrop hcPath
  -- the constants
  obtain ⟨Ka, hKa, hsqa⟩ := square_le_exp hc₂
  obtain ⟨Kc, hKc, hsqc⟩ := square_le_exp hc₁
  set wa := min v (c₂/2) with hwa
  set wc := min v (c₁/2) with hwc
  have hwa0 : 0 < wa := lt_min hv (by positivity)
  have hwc0 : 0 < wc := lt_min hv (by positivity)
  set Ca := (E₀ + 2*C₂*2^P₂*Ka) * Real.exp (wa/2) with hCa
  set Cc := (3*E₀ + 4*C₁*Kc) * Real.exp (wc*3/4) with hCc
  have hCa0 : 0 ≤ Ca := by positivity
  have hCc0 : 0 ≤ Cc := by positivity
  set C := 2 + E₀ + Ca + Cc with hC
  set c := min v (min (wa/2) (wc/4)) with hc
  have hc0 : 0 < c := lt_min hv (lt_min (by positivity) (by positivity))
  have hcv : c ≤ v := min_le_left _ _
  have hca : c ≤ wa/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcc : c ≤ wc/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hE₀C : E₀ ≤ C := by rw [hC]; linarith
  have h2C : 2 ≤ C := by rw [hC]; linarith
  have hCaC : Ca ≤ C := by rw [hC]; linarith
  have hCcC : Cc ≤ C := by rw [hC]; linarith
  have hC0 : 0 < C := two_pos.trans_le h2C
  clear_value C c
  refine ⟨C, c, P₂+1, hC0, hc0, max (max H₁ H₂) (max H₃ b₀),
    hH₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro s hs D hH E hE u
  have hHH₁ : H₁ ≤ s.H := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
  have hHH₂ : H₂ ≤ s.H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH
  have hHH₃ : H₃ ≤ s.H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hHb₀ : b₀ ≤ s.H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hCh := hE.1
  have hsn : s.n = r.n := hCh.1
  have hsmesh : s.mesh = r.t.mesh := hCh.2.2.1
  have heqs := hCh.2.2.2.2.2.2.1
  have hobs := hCh.2.2.2.2.2.2.2.2.1
  have hclock := hCh.2.2.2.2.2.2.2.2.2.1
  have hguard := hCh.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨radius₀, hinputs⟩ := hCh.2.2.2.2.2.2.2.2.2.2.2.2
  have hn3 : 3 ≤ s.n := by rw [hsn]; exact hn
  rw [← hsn] at hist
  have hb1 : ∀ i ≤ s.J, 1 ≤ D.b i := fun i hi =>
    (hb₀.trans hHb₀).trans (hclock.2.2.1 i hi)
  have hbb : ∀ i ≤ s.J, b₀ ≤ D.b i := fun i hi => hHb₀.trans (hclock.2.2.1 i hi)
  -- the two kinds of steps which only undo histories
  have undo : ∀ (i : Fin (s.J+1)), letI := s.levelNeZero hs true i
      ∀ (J : Type) [Fintype J] [LinearOrder J]
      (d : StepData (s.LevelSite true i) Empty (s.LevelSite true i) J s.n), d.block = id →
      HistoryFacts d E₀ v → ∀ (K : Kernel (Level s true i) (Level s true i))
      (S : Set (Level s true i)), (∀ V ∈ S, Hist.spinState V ∈ d.chart) →
      (∀ V ∈ S, K V = (d.weights ∅).reverse (Hist.spinState V)) →
      ∀ (A : Finset (s.LevelSite true i)), A.Nonempty →
      ∀ f : Level s true i → ℝ, Measurable f → (∀ q, |f q| ≤ 1) →
        (∀ q q', Set.EqOn q q' (descendants s hs true i i A) → f q = f q') →
      (∀ V V', V ∈ S → V' ∈ S → ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
          |(∫ q, f q ∂K V) - ∫ q, f q ∂K V'| ≤
            C * (D.b i.val)^(P₂+1) * (1+(A.card : ℝ))^(P₂+1) * Real.exp (-c*radius)) ∧
      ∀ (B : Finset (s.LevelSite true i)), B.Nonempty →
      ∀ g : Level s true i → ℝ, Measurable g → (∀ q, |g q| ≤ 1) →
        (∀ q q', Set.EqOn q q' (descendants s hs true i i B) → g q = g q') →
      ∀ V ∈ S,
        |(∫ q, f q * g q ∂K V) - (∫ q, f q ∂K V) * (∫ q, g q ∂K V)| ≤
          C * (D.b i.val)^(P₂+1) * (1+(A.card : ℝ)+B.card)^(P₂+1) *
            Real.exp (-c*Hist.setDistance A B) := by
    intro i
    have : NeZero (s.sideAt true i) := s.levelNeZero hs true i
    intro J _ _ d hblock F K S hchart hK A hA f hf hf1 hfl
    rw [descendants_self hs] at hfl
    have hi : i.val ≤ s.J := by omega
    have hbound : ∀ (y z x : ℝ), 0 ≤ y → y ≤ z → 1 ≤ z → 0 ≤ x →
        E₀ * y * Real.exp (-v*x) ≤
          C * (D.b i.val)^(P₂+1) * z^(P₂+1) * Real.exp (-c*x) := by
      intro y z x hy hyz hz hx
      have h := le_bound (k := 0) (P := P₂+1) hE₀.le hE₀C (hb1 _ hi) (Nat.zero_le _)
        (Nat.succ_ne_zero _) hy hyz hz hcv hx
      simpa only [pow_zero, mul_one] using h
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    refine ⟨fun V V' hV hV' radius hVV => ?_, fun B hB g hg hg1 hgl V hV => ?_⟩
    · rw [hK V hV, hK V' hV']
      refine ((undo_step hblock F V (hchart V hV) A hA f hf hf1 hfl).1 V' (hchart V' hV')
        radius hVV).trans (hbound _ _ _ hA0 (by linarith) (by linarith) (Nat.cast_nonneg _))
    · rw [descendants_self hs] at hgl
      have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      rw [hK V hV]
      refine ((undo_step hblock F V (hchart V hV) A hA f hf hf1 hfl).2 B hB g hg hg1 hgl).trans
        (hbound _ _ _ hA0 (by linarith) (by linarith) (Nat.cast_nonneg _))
  rcases u with (_ | i) | i
  · -- the initial cutoff
    have : NeZero (s.sideAt true ((0 : Fin (s.J+1)) : ℕ)) := s.levelNeZero hs true 0
    have : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
    let := (D.initial true).order
    have hstep := (heqs true).2.1
    have hprop := hstep.1
    have hsmooth := hstep.2.1
    have hinit := hstep.2.2.1
    have hdb : (D.initial true).data.b = s.β := hstep.2.2.2.1
    have hR : 3 ≤ s.sideAt true ((0 : Fin (s.J+1)) : ℕ) :=
      hs.2.2.2.2.2.2.2.2.1 true 0 (Nat.zero_le _)
    have F := hist _ hR _ _ _ (D.initial true).data
      (by rw [hdb]; exact hHb₀.trans hs.2.2.2.2.2.1) hprop hsmooth (hinputs true).1.incoming
    intro A hA f hf hf1 hfl
    exact undo 0 _ (D.initial true).data hinit.1 F E.reverse.initial
      (levelSupport D r.t true 0) (fun V _ => by rw [hinit.2.2.1]; trivial)
      (fun V hV => hE.2.2.2.2.1.1 V hV) A hA f hf hf1 hfl
  · -- an observation step
    have hiJ : i.val < s.J := i.isLt
    have hg : (s.grid hs true i).Legal := (hobs true i).1
    let := (D.steps true i).order
    have hstep := (heqs true).2.2.1 i
    have hobsstep := hstep.2.2.1
    have hdb : (D.steps true i).data.b = D.b i.val := hstep.2.2.2.2.1
    have hR : 3 ≤ (s.grid hs true i).coarse := hg.1
    have F := hist (s.grid hs true i).coarse hR _ _ _ (D.steps true i).data
      (by rw [hdb]; exact hbb _ (by omega)) hstep.1 hstep.2.1 ((hinputs true).2.1 i).incoming
    have hchartd : (D.steps true i).data.chart = {r' | r'.1 ∈ Compact.chart r.t.τ} :=
      hobsstep.2.2.2.1
    have hblock : (D.steps true i).data.block = (s.grid hs true i).index := hobsstep.1
    have hres := residualFacts hr hE i
    -- the strengths of the two levels
    have hstr : D.b i.val ≤ 2 * D.b ((i.val+1 : ℕ) : ℤ) := by
      have h := (hclock.1.2.2.2 i.val hiJ).1
      have h0 : 0 < D.b i.val := zero_lt_one.trans_le (hb1 _ (by omega))
      rw [le_div_iff₀ h0] at h
      have e : ((i.val+1 : ℕ) : ℤ) = (i.val : ℤ)+1 := by push_cast; rfl
      rw [e]
      linarith
    have hbs : 1 ≤ D.b ((i.val+1 : ℕ) : ℤ) := hb1 _ (by omega)
    have hbi : 0 ≤ D.b i.val := zero_le_one.trans (hb1 _ (by omega))
    change ∀ (A : Finset (s.grid hs true i).Y), A.Nonempty →
      ∀ f : Config (s.grid hs true i).X s.n → ℝ, Measurable f → (∀ q, |f q| ≤ 1) →
        (∀ q q' : Level s true i.castSucc, Set.EqOn q q'
          (descendants s hs true i.castSucc i.succ A : Set (s.LevelSite true i.castSucc)) →
          f q = f q') →
      (∀ V V' : Config (s.grid hs true i).Y s.n, V ∈ levelSupport D r.t true i.succ →
        V' ∈ levelSupport D r.t true i.succ → ∀ radius : ℕ,
        Set.EqOn V V' (Compact.neighbourhood A radius) →
          |(∫ q, f q ∂E.reverse.steps i V) - ∫ q, f q ∂E.reverse.steps i V'| ≤
            C * (D.b ((i.val+1 : ℕ) : ℤ))^(P₂+1) * (1+(A.card : ℝ))^(P₂+1) *
              Real.exp (-c*radius)) ∧
      ∀ (B : Finset (s.grid hs true i).Y), B.Nonempty →
      ∀ h : Config (s.grid hs true i).X s.n → ℝ, Measurable h → (∀ q, |h q| ≤ 1) →
        (∀ q q' : Level s true i.castSucc, Set.EqOn q q'
          (descendants s hs true i.castSucc i.succ B : Set (s.LevelSite true i.castSucc)) →
          h q = h q') →
      ∀ V ∈ levelSupport D r.t true i.succ,
        |(∫ q, f q * h q ∂E.reverse.steps i V) -
          (∫ q, f q ∂E.reverse.steps i V) * (∫ q, h q ∂E.reverse.steps i V)| ≤
          C * (D.b ((i.val+1 : ℕ) : ℤ))^(P₂+1) * (1+(A.card : ℝ)+B.card)^(P₂+1) *
            Real.exp (-c*Hist.setDistance (R := (s.grid hs true i).coarse) A B)
    intro A hA f hf hf1 hfl
    rw [descendants_step hs i hg] at hfl
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    refine ⟨fun V V' hV hV' radius hVV => ?_, fun B hB h hh hh1 hhl V hV => ?_⟩
    · have R := hres V hV
      have R' := hres V' hV'
      obtain ⟨res, hr₁⟩ : ∃ res : Measure (Config (s.grid hs true i).X s.n),
          res = Cal.residual D r i V := ⟨_, rfl⟩
      obtain ⟨res', hr₂⟩ : ∃ res : Measure (Config (s.grid hs true i).X s.n),
          res = Cal.residual D r i V' := ⟨_, rfl⟩
      have : IsProbabilityMeasure res := hr₁ ▸ R.prob
      have : IsProbabilityMeasure res' := hr₂ ▸ R'.prob
      rw [R.law, R'.law, ← hr₁, ← hr₂]
      have h4 : (D.b i.val)^P₂ ≤ 2^P₂ * (D.b ((i.val+1 : ℕ) : ℤ))^P₂ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hbi hstr _
      have h5 : (1 : ℝ) ≤ (D.b ((i.val+1 : ℕ) : ℤ))^P₂ := one_le_pow₀ hbs
      have hT : 0 ≤ C₂ * (D.b i.val)^P₂ := mul_nonneg hC₂.le (pow_nonneg hbi _)
      have h1 := level_agree_bound F hblock hobsstep.2.1 hchartd hE₀.le hv
        res res' (hr₁ ▸ R.chart) (hr₂ ▸ R'.chart) V V' A hA radius
        (fun y hy => hVV hy) hT hc₂ hKa.le hsqa
        (fun A' l hA' hag => by
          rw [hr₁, hr₂]
          exact agree s hs D hHH₂ hCh i V V' hV hV' A' l hA' hag) f hf hf1 hfl
      rw [← hwa] at h1
      have h6 : (E₀ + 2*(C₂ * (D.b i.val)^P₂)*Ka) * Real.exp (wa/2) ≤
          Ca * (D.b ((i.val+1 : ℕ) : ℤ))^P₂ := by
        have h7 : E₀ + 2*(C₂ * (D.b i.val)^P₂)*Ka ≤
            (E₀ + 2*C₂*2^P₂*Ka) * (D.b ((i.val+1 : ℕ) : ℤ))^P₂ := by
          have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*C₂*Ka by positivity)
          have h9 := mul_le_mul_of_nonneg_left h5 hE₀.le
          linear_combination h8 + h9
        refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq ?_
        rw [hCa]
        ring
      have hfin := le_bound (C := C) (z := 1+(A.card : ℝ)) (c := c) (k := P₂) (P := P₂+1)
        (x := radius) (y := A.card) hCa0 hCaC hbs (Nat.le_succ _) (Nat.succ_ne_zero _) hA0
        (by linarith) (by linarith) hca (Nat.cast_nonneg _)
      refine h1.trans (le_trans ?_ hfin)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 hA0) (Real.exp_pos _).le
    · have R := hres V hV
      obtain ⟨res, hr₁⟩ : ∃ res : Measure (Config (s.grid hs true i).X s.n),
          res = Cal.residual D r i V := ⟨_, rfl⟩
      have : IsProbabilityMeasure res := hr₁ ▸ R.prob
      have hadm : ∀ᵐ q ∂res, CalReverseMGF.Admissible ((D.laws true).centres i V) r.t.σ q :=
        hr₁ ▸ R.admissible
      have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      rw [descendants_step hs i hg] at hhl
      rw [R.law, ← hr₁]
      rcases Nat.eq_zero_or_pos (Hist.setDistance (R := (s.grid hs true i).coarse) A B) with
        h0 | hpos
      · -- touching windows
        rw [h0, Nat.cast_zero]
        refine (level_cov_le_two F res V f h hf hf1 hh hh1).trans ?_
        have h3 := le_bound (C := C) (b := D.b ((i.val+1 : ℕ) : ℤ))
          (z := 1+(A.card : ℝ)+B.card) (c := c) (c' := c) (k := 0) (P := P₂+1) (x := 0)
          (y := 1) (C₀ := 2) zero_le_two h2C hbs (Nat.zero_le _) (Nat.succ_ne_zero _)
          zero_le_one (by linarith) (by linarith) le_rfl le_rfl
        refine le_trans (le_of_eq ?_) h3
        rw [pow_zero, mul_zero, Real.exp_zero, mul_one, mul_one, mul_one]
      · have hM : 0 ≤ 2*(C₁ * D.b i.val) := mul_nonneg zero_le_two (mul_nonneg hC₁.le hbi)
        have : IsProbabilityMeasure (Cal.residual D r i V) := R.prob
        have hpinned := residual_cov_bound (r := r) hσ i V hV R.admissible
          (fun B' => ker s hs D hHH₃ hCh i B') (M := C₁ * D.b i.val) (c := c₁)
          (fun A' B' radius hA' hsub a a' ha ha' =>
            ext s hs D hHH₁ hCh i V hV A' B' radius hA' hsub a a' ha ha') A B hA
        have h1 := level_cov_bound F hblock hchartd hE₀.le hv res V
          ((D.laws true).centres i V) r.t.σ hadm R.margin A B hA hB hpos hM hc₁
          hKc.le hsqc (hr₁ ▸ hpinned) f h hf hf1 hh hh1 hfl hhl
        rw [← hwc] at h1
        have h6 : (3*E₀ + 2*(C₁ * D.b i.val)*Kc) * Real.exp (wc*3/4) ≤
            Cc * D.b ((i.val+1 : ℕ) : ℤ) := by
          have h7 : 3*E₀ + 2*(C₁ * D.b i.val)*Kc ≤
              (3*E₀ + 4*C₁*Kc) * D.b ((i.val+1 : ℕ) : ℤ) := by
            have h8 := mul_le_mul_of_nonneg_left hstr (show 0 ≤ 2*C₁*Kc by positivity)
            have h9 := mul_le_mul_of_nonneg_left hbs (show 0 ≤ 3*E₀ by positivity)
            linear_combination h8 + h9
          refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq ?_
          rw [hCc]
          ring
        have hfin := le_bound (C := C) (b := D.b ((i.val+1 : ℕ) : ℤ))
          (z := 1+(A.card : ℝ)+B.card) (c := c) (k := 1) (P := P₂+1)
          (x := Hist.setDistance (R := (s.grid hs true i).coarse) A B)
          (y := (A.card : ℝ)+B.card) hCc0 hCcC hbs (Nat.le_add_left 1 P₂) (Nat.succ_ne_zero _)
          (add_nonneg hA0 hB0) (by linarith) (by linarith) hcc (Nat.cast_nonneg _)
        rw [pow_one] at hfin
        refine h1.trans (le_trans ?_ hfin)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h6 (add_nonneg hA0 hB0)) (Real.exp_pos _).le
  · -- an appended cutoff
    have : NeZero (s.sideAt true i) := s.levelNeZero hs true i
    let := (E.appended i).order
    have happ := hE.2.1.2 i
    have hterm := happ.2.2.2.1
    have hdb : (E.appended i).data.b = D.b i.val := happ.2.2.2.2.1
    obtain ⟨rad, hstage⟩ := happ.2.2.2.2.2
    have hR : 3 ≤ s.sideAt true i.val := hs.2.2.2.2.2.2.2.2.1 true i.val (by omega)
    have F := hist _ hR _ _ _ (E.appended i).data (by rw [hdb]; exact hbb _ (by omega)) happ.1
      happ.2.1 hstage.incoming
    have hmesh0 : 0 < s.mesh := by rw [hsmesh]; omega
    have hchart : ∀ V ∈ outputSupport s true i r.a₂ r.cut,
        Hist.spinState V ∈ (E.appended i).data.chart := by
      intro V hV
      rw [hterm.2.2.1]
      have h := ((hguard true i).2.2 V (chord_le_of_mem_outputSupport ha₂ hmesh0 r.cut hV)).2
      intro e
      exact (h e).trans_le (by linarith)
    intro A hA f hf hf1 hfl
    exact undo i _ (E.appended i).data hterm.1 F (E.appendReverse i)
      (outputSupport s true i r.a₂ r.cut) hchart (fun V hV => hE.2.2.2.2.1.2.2.1 i V hV) A hA f
      hf hf1 hfl

end SigmaModel
