module

public import SigmaModel.Proofs.Cal.TestsLimit.Depth
public import SigmaModel.Proofs.Cal.TestsLimit.Coupling
public import SigmaModel.Proofs.Cal.TestsLimit.Inputs
public import SigmaModel.Proofs.Cal.TestsLocal.Local
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Closed.CalPosteriorAgreement
public import SigmaModel.Proofs.Cal.EntropyTransfer.Closed.CalEntropyTransfer

/-!
# Tests of the calibrated posteriors, c.cal.tests, P2:L5166–5189

`CalTestsLimit.Stmt` from the scalar tail and the universal scalar moments.

At fixed reverse depth `k`, every posterior of the appended output is nearly local on the window of
radius `k`, and under `T₀` it is close to the block average: the appended cutoff rarely moves a spin
near the window, the posterior mean given the level depends locally on its field, and the scalar
tail applies at the lag `k - j`. The joint-window stability replaces `T` by `T₀` on the windows,
and the entropy transfer through the appended reverse step compares the coupled and the completed
laws. `k` is taken large first; the size, the inverse temperature and the entropy rate after it.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal CalTestsLimit

/-- **c.cal.tests** (P2:L5166–5172), from the scalar tail and the scalar moments. -/
theorem CalTestsLimit.proof_of (tail : CalScalarTail.Stmt)
    (moments : CalScalarMoments.Stmt) : CalTestsLimit.Stmt := by
  have agree : CalPosteriorAgreement.Stmt := CalPosteriorAgreement.proof
  have locality : CalTestsLocal.Stmt := CalTestsLocal.proof_of moments agree
  have joint := window_marginals CalEntropyTransfer.proof
  have coupling := window_coupling CalEntropyTransfer.proof
  unfold CalScalarTail.Stmt at tail
  unfold CalScalarMoments.Stmt at moments
  unfold CalPosteriorAgreement.Stmt at agree
  unfold CalTestsLocal.Stmt at locality
  unfold CalTestsLimit.Stmt
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and locality (Cal.forLargeRules_and agree
    (Cal.forLargeRules_and tail (Cal.forLargeRules_and moments
      (Cal.forLargeRules_and joint coupling)))))
  rintro r hr ⟨⟨CL', cL, PL, hCL', hcL, HL, hHL, hL⟩, ⟨CA, cA, PA, hCA, hcA, HA, hHA, hA⟩,
    ⟨HT, hHT, hT⟩, ⟨HM, hHM, hM⟩, ⟨HJ, hHJ, hJ⟩, ⟨HR, hHR, hR⟩⟩
  obtain ⟨Bm, cm, bm, hBm, hcm, hbm, hmove⟩ := appended_move r hr
  have hCL : 0 < r.CL := by
    have h := hr
    unfold Cal.Rules.Valid at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := h
    exact h
  refine ⟨max HL (max HA (max HT (max HM (max HJ (max HR bm))))),
    le_max_of_le_left hHL, fun H hH t j f diam mult ε hε => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨hHL', hHA', hHT', hHM', hHJ', hHR', hHbm⟩ := hH
  have hH1 : 1 ≤ H := hHL.trans hHL'
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨0, fun h => h.elim0, fun k _ => ⟨1, H, 1, one_pos, le_rfl, one_pos, ?_⟩⟩
    intro s hs D _ _ hn E hE i _ levels _ m _ sites _ T hTp hTP _
    have h0 : IsProbabilityMeasure (E.T0 T) := (T0_facts hE T hTP).1
    exact le_of_eq_of_le (sum_abs_eval_of_isEmpty f T (E.T0 T)
      (fun z p w => E.Y i (levels p.1) (w.M E.samplers i) (sites z p.1) (Fin.cast hn.symm p.2))
      (fun z p w => w.X hs (levels p.1) (sites z p.1) (Fin.cast hn.symm p.2))) hε.le
  obtain ⟨Cf, d, hCf, hpoly⟩ := exists_eval_bounds f
  set q : ℕ := ⌈|spinNu r.n 1|⌉₊ with hq
  have hνq : spinNu r.n 1 ≤ q := (le_abs_self _).trans (Nat.le_ceil _)
  set J0 : ℕ := Finset.univ.sup j with hJ0
  have hj : ∀ h, j h ≤ J0 := fun h => Finset.le_sup (Finset.mem_univ h)
  obtain ⟨C4, hC4, hM4⟩ := hM 4 (by norm_num)
  obtain ⟨Cp, hCp, hMp⟩ := hM ((2*d+2 : ℕ) : ℝ≥0) (by exact_mod_cast (by omega : 1 ≤ 2*d+2))
  obtain ⟨BT, hBT, hT⟩ := hT 2 (by norm_num) ((q*d+1 : ℕ) : ℝ) (by positivity)
  obtain ⟨CT, hCT, hT⟩ := hT H hHT'
  set Cb : ℝ := r.CL * (H+1) with hCb
  have hCb0 : 0 ≤ Cb := mul_nonneg hCL.le (by linarith)
  set NW : ℝ := Cp * (r.CL * (H + J0))^q with hNW
  have hNW0 : 0 ≤ NW := by positivity
  set σn : ℕ := Fintype.card (Fin t × Fin r.n) with hσn
  set Mc : ℝ := Real.sqrt ((σn + 1 : ℝ) ^ (2*d+1) * (1 + σn * NW ^ (2*d+2))) with hMc
  have hMc0 : 0 ≤ Mc := Real.sqrt_nonneg _
  set Cbar : ℝ := Cf * Mc * σn with hCbar
  have hCbar0 : 0 ≤ Cbar := by positivity
  set c0 : ℝ := min cA (cm / r.CL) with hc0
  have hc00 : 0 < c0 := lt_min hcA (div_pos hcm hCL)
  set E0c : ℝ := 2 * C4 * Cb^(2*q) * (r.n * C4 * CA * Cb^PA * 2^PA + 36 * C4 * Bm) with hE0c
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
    ((eventually_locality_error q d PL Cf C4 Cb σn CL' hcL hε).and
    ((eventually_posterior_error q d PA Cbar C4 Cb E0c hc00 hε).and
    ((eventually_log_sq_le BT (2 + r.CL*H) r.CL hCL J0).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (8 * (Cbar * (1+C4)^d * CT * r.CL + 1) / ε)).and (eventually_ge_atTop (max J0 1))))))
  refine ⟨max k₁ J0, fun h => (hj h).trans (le_max_right _ _), fun k hk => ?_⟩
  obtain ⟨he1, he2, he3, he4, hkJ⟩ := hk₁ k ((le_max_left _ _).trans hk)
  have hJk : J0 ≤ k := (le_max_left _ _).trans hkJ
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hkJ
  set Bahi : ℝ := (1+C4) * (Cb*k)^q with hBahi
  have hBahi0 : 0 ≤ Bahi := by positivity
  set Nhi : ℝ := C4 * (Cb*k)^q with hNhi
  set ε₂ : ℝ := ε / (8 * (Cf * Bahi^d + 1)) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  set ε₃ : ℝ := ε^2 / (32 * ((Cbar * Bahi^d)^2+1) * (4*Nhi^2+1)) with hε₃
  have hε₃0 : 0 < ε₃ := by positivity
  obtain ⟨m₀, β₀, δJ, hm₀, hβ₀, hδJ, hJ⟩ :=
    hJ H hHJ' k (diam+2*k) ((2*k+1)^2 * mult) ε₂ hε₂0
  obtain ⟨CR, cR, hCR, hcR, hR⟩ := hR H hHR' k (diam+2*k) ((2*k+1)^2 * mult)
  obtain ⟨ρ, hρ1, hρ⟩ := exists_radius CR hcR (half_pos hε₃0)
  obtain ⟨Cs, hCs, hR⟩ := hR ρ hρ1
  set δR : ℝ := (ε₃/2)^2 / (2*Cs) with hδR
  have hδR0 : 0 < δR := by positivity
  refine ⟨max m₀ 1, β₀, min δJ δR, lt_max_of_lt_right one_pos, hβ₀, lt_min hδJ hδR0, ?_⟩
  intro s hs D hsH hβ hn E hE i hi levels hlv m hm sites hW T hTp hTP hkl
  have hm0 : 0 < m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hm)
  have _ := s.levelNeZero hs true i
  -- the levels
  have hik : s.J - i.val = k := hi
  have hlvj : ∀ h, s.J - (levels h).val = j h := hlv
  have hle : ∀ h, i ≤ levels h := fun h => by
    have h1 := hlvj h
    have h2 := (hj h).trans hJk
    have h3 := (levels h).isLt
    have h4 := i.isLt
    exact Fin.le_def.2 (by omega)
  -- the strengths
  obtain ⟨hbH, hblow, hbk⟩ := strength_bounds hE hsH i
  rw [hik] at hblow hbk
  have hb1 : 1 ≤ D.b i.val := hH1.trans hbH
  have hbCb : D.b i.val ≤ Cb * k := level_strength_le hCL.le hH0 hk1 hbk
  have hc0b : c0 * k ≤ cm * D.b i.val := rate_le cA hCL hcm.le hH0 hblow
  -- the moments
  have hmom : ∀ V ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) (C4 * (D.b i.val)^spinNu s.n 1) := by
    intro V hV
    have h := hM4 s hs D (hHM'.trans hsH.ge) E hE i V hV i
    rwa [min_self] at h
  have hmomW : ∀ h, ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) ((2*d+2 : ℕ) : ℝ≥0)
        (fun z x => z.X hs (levels h) x) NW := fun h =>
    terminal_moment hE hCL hH1 hsH hCp.le (q := q) (J0 := J0) (by rw [hn]; exact hνq)
      (hMp s hs D (hHM'.trans hsH.ge) E hE) (levels h) ((hlvj h).le.trans (hj h))
  -- the windows
  have hwin := (window_bounds (hs := hs) i ht levels hle sites hW k).1
  have hwinm := (window_bounds (hs := hs) i ht levels hle sites hW k).2
  have hδJm : klDiv T E.P ≤ ENNReal.ofReal (δJ * m) :=
    hkl.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  have hδRm : klDiv T E.P ≤ ENNReal.ofReal (δR * m) :=
    hkl.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hα := hJ s hs D hsH hβ E hE i hi m ((le_max_left _ _).trans hm)
    (fun z => window hs i levels (sites z) k) hwin hwinm T hTp hTP hδJm
  obtain ⟨S, hSp, hS, hβ'⟩ := hR s hs D hsH E hE i hik.le m hm0
    (fun z => window hs i levels (sites z) k) hwin hwinm T hTp hTP δR hδR0.le hδRm
  have hsqrt : Real.sqrt (2*Cs*δR) = ε₃/2 := by
    have : 2*Cs*δR = (ε₃/2)^2 := by
      rw [hδR]
      field_simp
    rw [this, Real.sqrt_sq (half_pos hε₃0).le]
  have hβε := hβ'.trans (show _ ≤ ε₃ by rw [hsqrt]; linarith)
  -- the tail
  have h0p : IsProbabilityMeasure (E.T0 T) := (T0_facts hE T hTP).1
  have htail : ∀ h, fieldLpLe (E.T0 T) 2
      (fun z x => z.X hs (levels h) x - E.meanX i (levels h) (z.v i) x)
      (CT * (D.b i.val)^(-((q*d+1 : ℕ) : ℝ))) := fun h =>
    tail_at_level hE T hTP (CL := r.CL) (H := H) hBT.le i (levels h) (hle h) hik
      ((hlvj h).le.trans (hj h)) hJk hb1 hbk he3 (hT s hs D hsH E hE)
  exact average_error_le hE T S hTP hS levels hle hm0 sites hn f hCf hpoly k q (NW := NW)
    (C4 := C4) (CL' := CL') (cL := cL) (PL := PL) (CA := CA) (cA := cA) (PA := PA) (Bm := Bm)
    (cm := cm) (CT := CT) (CL := r.CL) (H := H) (Cb := Cb) (c0 := c0) (E0c := E0c)
    (Cbar := Cbar) hk1 hε hb1 hbCb hblow hc0b (min_le_left _ _) hνq hC4 hNW0 hCL'.le hCA.le
    hBm.le hCT.le hCL hH0 hCb0 rfl rfl
    (fun z h => ⟨(hL s hs D (hHL'.trans hsH.ge) E hE i (levels h) (hle h) (sites z h)).1,
      (hL s hs D (hHL'.trans hsH.ge) E hE i (levels h) (hle h) (sites z h)).2.2⟩)
    (hA s hs D (hHA'.trans hsH.ge) E hE false i)
    (hmove s hs D E hE i (hHbm.trans hbH)) hmom hmomW htail he1 he2 he4 hα hβε

end SigmaModel
