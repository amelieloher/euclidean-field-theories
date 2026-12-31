module

public import SigmaModel.Statements.Tilt.Recovery
import SigmaModel.Statements.Tilt.PathAssembly
import SigmaModel.Proofs.Cal.Closed.CalBonds
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Assembly
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Bounds
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Inputs
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Numerics
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Strength
import SigmaModel.Proofs.Tilt.ExceptionalCount.Proof
import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltReplay
import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltFailRuns
import SigmaModel.Proofs.Tilt.Chord.Noise
import SigmaModel.Proofs.Tilt.Recorded.Proof
import SigmaModel.Proofs.Geom.ShortRotation.ShortRotationProjectedNoise

/-!
# `TiltProjectedCoupling` (P2:L5635–5659)

Cubic gain after `ceil (2 log² b)` observations: a coupling of the full runs of `U_k` and of the
reference whose moments at the depth `k - ell` are cubic in the noise scale.

The one input without a proof here is `TiltInitialCoupling`. The couplings of the level `i` at
depth `k` come from it, taken at all offsets of a box which contains the children used by the
recursion. The two runs are continued by the shared replay, all moments are
read on the uniform mixture over the anchors of the square, and the telescoping estimate
`Atoms.estimate` gives the bound (`instance_bound`). This file chooses the constants and the
tolerances.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal NNReal

namespace SigmaModel

open SigmaModel.TiltProjectedCoupling

/-- Cubic gain after the first `ceil (2 log² b)` observations (P2:L5635–5659), from the initial
coupling of depth `k`. -/
theorem TiltProjectedCoupling.proof_of (hInit : TiltInitialCoupling.Stmt) :
    TiltProjectedCoupling.Stmt := by
  refine Tilt.calRules_mono ?_ (Tilt.calRules_and hInit (Tilt.calRules_and TiltReplay.proof
    (Tilt.calRules_and TiltFailRuns.proof (Tilt.calRules_and CalBonds.proof
      TiltProjectedCoupling.entropyJoint))))
  rintro r hr ⟨hI, hR, ⟨Hf, c, hHf, hc, hF⟩, ⟨Hb, hHb, hB⟩, ⟨He, hHe, hEnt⟩⟩ hfree
  obtain ⟨Hi, hHi, hI⟩ := hI hfree
  obtain ⟨Hr, C, P, Cs, hHr, -, -, hR⟩ := hR hfree
  have hr' := hr
  unfold Cal.Rules.Valid at hr'
  obtain ⟨hn, hL, _, hφ, ht, _, _, _, _, _, _, _, _, _, hCL, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hCm, hcD, hcP, _⟩ := hr'
  obtain ⟨C', P', hC', hExc⟩ :=
    TiltExceptionalCount.proof r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
  obtain ⟨Cr, hCr0, hCr⟩ := ShortRotationProjectedNoise.proof r.n
  obtain ⟨Hn, -, hNoise⟩ := TiltChordNoise.proof r.n hn r.φ hφ r.t ht
  refine ⟨max Hi (max Hr (max Hf (max Hb (max He Hn)))), le_max_of_le_left hHi,
    fun H hH p hp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hH
  obtain ⟨hHi', hHr', hHf', hHb', hHe', hHn'⟩ := hH
  have hH1 : 1 ≤ H := hHi.trans hHi'
  have hp0 : 0 < p := by linarith
  have h4p : 1 ≤ 4*p := by linarith
  have h3p : 1 ≤ 3*p := by linarith
  obtain ⟨Ci, ki, hCi, hI⟩ := hI H hHi' (4*p) h4p
  obtain ⟨Cb, hCb, hB⟩ := hB (4*p).toNNReal (Real.one_le_toNNReal.mpr h4p)
  obtain ⟨Cn, -, hNoise⟩ := hNoise (3*p) h3p
  obtain ⟨K1, hK1, hcount⟩ := count_mul_exp_le C' hC' P' c hc p hp
  obtain ⟨k₁, hk₁⟩ := exists_lag_le r.CL H hCL
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ,
      Kb = Cb*(1 + Cb + 2*Real.sqrt (r.CL * H))*(2*r.CL) := ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by
    rw [hKb]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 1 (max (Ci+1) (max (Kb+2) (max (max Cn 1 * (2*r.CL))
      ((K1+1) * (2*r.CL)^3)))) := ⟨_, rfl⟩
  have hK1' : 1 ≤ K := hK ▸ le_max_left _ _
  have hKi : Ci+1 ≤ K := hK ▸ le_max_of_le_right (le_max_left _ _)
  have hKbK : Kb+2 ≤ K := hK ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hKn : max Cn 1 * (2*r.CL) ≤ K :=
    hK ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hKf : (K1+1) * (2*r.CL)^3 ≤ K :=
    hK ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hK0 : 0 ≤ K := by linarith
  refine ⟨(48*Cr+118) * K^3, max ki k₁, mul_pos (by linarith) (pow_pos (by linarith) _),
    fun k hk A hA δ hδ => ?_⟩
  have hki : ki ≤ k := (le_max_left _ _).trans hk
  have hk1 : k₁ ≤ k := (le_max_right _ _).trans hk
  -- the offsets
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, Λ = Cal.bumpLag (r.CL*(H+k)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = radius r.L (offsetRadius A) Λ := ⟨_, rfl⟩
  have hsub : offsetBox (offsetRadius A) ⊆ offsetBox N := by
    rw [hN]
    exact offsetBox_mono (radius_mono (L := r.L) (by omega) (offsetRadius A) (Nat.zero_le Λ))
  have hNne : (offsetBox N).Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, hsub (Tilt.PathSumAsm.mem_offsetRadius A ha)⟩
  -- the tolerances
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = min 1 (Real.sqrt (r.CL*(H+k)))⁻¹ := ⟨_, rfl⟩
  have hg₀0 : 0 < g₀ := by
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rw [hg₀]
    exact lt_min one_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hCL (by linarith))))
  have hg₀1 : g₀ ≤ 1 := hg₀ ▸ min_le_left _ _
  obtain ⟨δi, hδi⟩ : ∃ δi : ℝ, δi = g₀^(4*(4*p)) := ⟨_, rfl⟩
  have hδi0 : 0 < δi := hδi ▸ Real.rpow_pos_of_pos hg₀0 _
  obtain ⟨εw, hεw⟩ : ∃ εw : ℝ, εw = g₀^(4*p)/2 := ⟨_, rfl⟩
  have hεw0 : 0 < εw := hεw ▸ half_pos (Real.rpow_pos_of_pos hg₀0 _)
  obtain ⟨m₀, β₂, δ₂, -, -, hδ₂, hEnt⟩ := hEnt H hHe' k (4*N) ((4*N+1)^2) εw hεw0
  obtain ⟨Mmax, hMmax⟩ : ∃ Mmax : ℕ,
      Mmax = Nat.ceil (C'*(1+Real.log (max 1 (r.CL*(H+k))))^P') := ⟨_, rfl⟩
  obtain ⟨εf, hεf⟩ : ∃ εf : ℝ, εf =
      (g₀^(3*p)/(4*((Mmax:ℝ)+1)^2))^2/(1+(((4*Mmax+1)^2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hεf0 : 0 < εf := by
    have := Real.rpow_pos_of_pos hg₀0 (3*p)
    rw [hεf]
    positivity
  obtain ⟨h₁, β₁, ε₁, hh₁, hβ₁, hε₁, hU⟩ := hI k hki (offsetBox N) hNne δi hδi0
  refine ⟨max h₁ (m₀+1), max β₁ β₂, min ε₁ (min δ₂ εf), lt_max_of_lt_left hh₁,
    le_max_of_le_left hβ₁, lt_min hε₁ (lt_min hδ₂ hεf0),
    fun s hs D hsH hsβ hkJ E hE hout o h hh h2h T hTp hkl => ?_⟩
  obtain ⟨hl, π, hπ, hinit, havg⟩ := hU s hs D hsH ((le_max_left _ _).trans hsβ) hkJ E hE hout
    o h ((le_max_left _ _).trans hh) h2h T (hkl.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))))
  -- the levels
  have hCI := hE.1
  have hsH1 : 1 ≤ s.H := hsH ▸ hH1
  have hsL : s.L = r.L := hCI.2.1
  set i : Fin (s.J+1) := Cal.levelAt s k hkJ with hi
  have hiv : i.val = s.J - k := rfl
  have hik : s.J - i.val = k := by omega
  set lag : ℕ := Cal.bumpLag (D.b i.val) with hlag
  have hiJ : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  obtain ⟨-, -, hbi⟩ := clock_bounds hCI hiJ
  have hbi1 : 1 ≤ D.b i.val := hsH1.trans (clock_bounds hCI hiJ).1
  rw [hik, hsH] at hbi
  have hlagΛ : lag ≤ Λ := by
    rw [hlag, hΛ]
    exact bumpLag_mono' (by linarith) hbi
  have h2lag : 2*lag ≤ k := by
    have := hk₁ k hk1
    rw [← hΛ] at this
    omega
  have hlag1 : 0 < lag := by
    rw [hlag]
    refine Nat.ceil_pos.mpr (mul_pos two_pos (pow_pos (Real.log_pos ?_) 2))
    linarith
  refine ⟨hl, ?_⟩
  set t : Fin (s.J+1) := Cal.levelAt s (k-lag) (by omega : k - lag ≤ s.J) with ht'
  have htv : t.val = s.J - (k-lag) := rfl
  have htk : s.J - t.val = k - lag := by omega
  have htJ : t.val < s.J := by omega
  have hti : t.val - i.val = lag := by omega
  have hit : i ≤ t := Fin.le_def.mpr (by omega)
  have hhalfs : ∀ l : Fin s.J, l.succ ≤ t → s.J - i.val ≤ 2*(s.J - l.succ.val) := by
    intro l hlt
    have h1 : l.succ.val ≤ t.val := hlt
    omega
  have hhalf : ∀ l : Fin s.J, l.succ ≤ t → s.J - i.val ≤ 2*(s.J - l.val) := by
    intro l hlt
    have h1 := hhalfs l hlt
    simp only [Fin.val_succ] at h1
    omega
  -- the square of anchors
  have hh0 : 0 < h := lt_of_lt_of_le hh₁ ((le_max_left _ _).trans hh)
  have hGcard : (square o h).card = h^2 := by
    have := s.levelNeZero hs true (Fin.last s.J)
    refine Tilt.PathAsm.card_square o h ?_
    change h ≤ s.sideAt true s.J
    omega
  have hGpos : 0 < (square o h).card := by
    rw [hGcard]
    exact pow_pos hh0 2
  have : Nonempty (square o h) := (Finset.card_pos.mp hGpos).to_subtype
  have hGtype : Fintype.card (square o h) = (square o h).card := Fintype.card_coe _
  have hm₀G : m₀ ≤ (square o h).card := by
    rw [hGcard]
    have h1 : m₀ ≤ h := by
      have := (le_max_right h₁ (m₀+1)).trans hh
      omega
    exact h1.trans (Nat.le_self_pow two_ne_zero h)
  have hGR : ((square o h).card : ℝ) = (h:ℝ)^2 := by
    rw [hGcard]
    push_cast
    ring
  -- the entropy
  have hne : klDiv T E.P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hac : T ≪ E.P := (klDiv_ne_top_iff.mp hne).1
  have hklE : ∀ e : ℝ, min ε₁ (min δ₂ εf) ≤ e →
      klDiv T E.P ≤ ENNReal.ofReal (e * (square o h).card) := fun e he => by
    rw [hGR]
    exact hkl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
  have hklf : (klDiv T E.P).toReal ≤ εf * (square o h).card := by
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hεf0.le (Nat.cast_nonneg _)) (hklE εf ?_)
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- the reference data
  have hex := fun l : Fin s.J => hR s hs D (by rw [hsH]; exact hHr') hCI l
  choose κ hκ using hex
  obtain ⟨Pm, hPm⟩ := TiltRecordedReference.proof r hr s hs D E hE
  -- the scale of this cutoff
  obtain ⟨g, hg⟩ : ∃ g, g = spinNoise (D.b i.val) := ⟨_, rfl⟩
  have hbi0 : 0 < D.b i.val := by linarith
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hg1 : g ≤ 1 := by
    rw [hg]
    refine inv_le_one_of_one_le₀ ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hbi1
  have hgg : g₀ ≤ g := by
    rw [hg₀, hg]
    refine (min_le_right _ _).trans (inv_anti₀ (Real.sqrt_pos.mpr hbi0) ?_)
    exact Real.sqrt_le_sqrt hbi
  have haN : ∀ a ∈ A, ∀ d ≤ t.val - i.val, desc s.L a d ⊆ offsetBox N := by
    intro a ha d hd
    rw [hsL]
    refine (desc_subset (Tilt.PathSumAsm.mem_offsetRadius A ha) d).trans ?_
    rw [hN]
    exact offsetBox_mono (radius_mono (by omega) _ (by omega))
  have hCr' : ∀ (u u' v w : Sph s.n) (O : Amb s.n →L[ℝ] Amb s.n),
      (∀ z, ‖O z‖ = ‖z‖) → O u = (u' : Amb s.n) →
      ‖O - ContinuousLinearMap.id ℝ (Amb s.n)‖ = dist u u' →
      (-1 < inner ℝ (u : Amb s.n) (u' : Amb s.n) → O = Bg.shortestRotation u u') →
      let η := (w : Amb s.n) - (u : Amb s.n)
      let a := dist u u'
      ‖Bg.spinProj v ((O - ContinuousLinearMap.id ℝ (Amb s.n)) η)‖ ≤
        Cr * a * ‖η‖ * (‖η‖ + a + dist u v) := by
    rw [hCI.1]
    exact hCr
  have hM : ENNReal.ofReal (Kb*g) ^ (4*p) +
      2 * (ENNReal.ofReal 2 ^ (4*p) * ENNReal.ofReal εw) ≤ ENNReal.ofReal (K*g) ^ (4*p) := by
    rw [hεw]
    refine chord_numeric (mul_nonneg hKb0 hg0) hg₀0.le hgg h4p ?_
    have := mul_le_mul_of_nonneg_right hKbK hg0
    linarith
  have hsum := instance_bound (E := E) (G := square o h) (A := A) (N := N) (p := p) (K := K)
    (g := g) (Cr := Cr) (M := Kb*g) (ε := εw) hr hE hκ hPm hit htJ hac π hπ haN hp hK1' hg0
    hg1 hCr0.le hM
    (fun μ hμ l _ hlt x => by
      have h := bond_moments (E := E) hE hCL hsH1 (p := 4*p) hCb (i := i) (t := t) hhalfs
        (hB s hs D (by rw [hsH]; exact hHb') E hE) μ hμ l hlt x
      rwa [hsH, ← hKb, ← hg] at h)
    (fun S hS => by
      refine sum_tv_anchors (E := E) (square o h) i N T S m₀ δ₂ εw hm₀G (fun m hm W hW hk' => ?_)
        (hklE δ₂ ((min_le_right _ _).trans (min_le_left _ _)))
      exact hEnt s hs D hsH ((le_max_right _ _).trans hsβ) E hE i hik m hm W hW T hTp hac hk' S
        hS)
    (fun b hb f hf => by
      rw [hGtype]
      refine sum_le_of_average hGpos (by linarith : (0:ℝ) ≤ 4*p) (mul_nonneg hK0 hg0)
        (le_of_eq_of_le ?_ (hinit b hb)) ?_
      · refine congrArg (· / ((square o h).card : ℝ≥0∞))
          (Finset.sum_congr rfl fun x _ => lintegral_congr fun z => ?_)
        rw [hf, hik, Subtype.dist_eq, dist_eq_norm]
      · rw [← hg]
        refine rpow_add_le (mul_nonneg hCi.le hg0) hg0 h4p ?_ ?_
        · rw [hδi]
          exact (Real.rpow_le_rpow_of_exponent_ge hg₀0 hg₀1 (by linarith)).trans
            (Real.rpow_le_rpow hg₀0.le hgg (by linarith))
        · have := mul_le_mul_of_nonneg_right hKi hg0
          linarith)
    (fun a ha f hf => by
      have hg4 : 0 ≤ g^4 := pow_nonneg hg0 _
      rw [hGtype]
      refine sum_le_of_average hGpos (by linarith : (0:ℝ) ≤ 4*p) (mul_nonneg hK0 hg4)
        (le_of_eq_of_le ?_ (havg a (hsub (Tilt.PathSumAsm.mem_offsetRadius A ha)))) ?_
      · refine congrArg (· / ((square o h).card : ℝ≥0∞))
          (Finset.sum_congr rfl fun x _ => lintegral_congr fun z => ?_)
        rw [hf, htk]
      · rw [← hg]
        refine rpow_add_le (mul_nonneg hCi.le hg4) hg4 h4p ?_ ?_
        · rw [hδi, Real.rpow_mul hg₀0.le]
          refine Real.rpow_le_rpow (Real.rpow_nonneg hg₀0.le _) ?_ (by linarith)
          rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ hg₀0.le hgg 4
        · have := mul_le_mul_of_nonneg_right hKi hg4
          linarith)
    (fun l _ hlt => by
      have hN' : ∀ g' : Grid, g'.Legal → ∀ B ≥ Hn, ∀ v : Config g'.X s.n,
          (∀ y, 1/2 ≤ ‖g'.mean r.φ v y‖) →
          let μ := g'.noiseLaw r.φ r.t B v
          IsProbabilityMeasure μ ∧
          ∀ y, Integrable (fun w => g'.noiseChord r.φ v w y ^ (3*p)) μ ∧
            (∫ w, g'.noiseChord r.φ v w y ^ (3*p) ∂μ) ≤ Cn * B ^ (-(3*p)/2) := by
        rw [hCI.1]
        exact hNoise
      exact hg ▸ noise_bound (E := E) hE hCL hsH1 h3p (by rw [hsH]; exact hHn') hKn hN' l
        (hhalf l hlt))
    (fun Q hQp hQ l hil hlt b => by
      have := hQp
      have hfail := hF s hs D (by rw [hsH]; exact hHf') E hE Pm hPm i T hne
      have h := bad_bound (E := E) hr hE hCL hsH1 (by omega) hC' hExc hPm hκ hit hac hπ hQ hfail
        hp hK1 hg₀0.le (hg ▸ hgg) hKf hcount (B := r.CL*(H+k)) (fun l hil => by
          have h1 := (clock_bounds hCI (show l.val ≤ s.J from l.isLt.le)).2.2
          have h2 : i.val ≤ l.val := hil
          have h3 : ((s.J - l.val : ℕ) : ℝ) ≤ (k:ℝ) := by
            exact_mod_cast (show s.J - l.val ≤ k by omega)
          rw [hsH] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) hCL.le))
        Mmax hMmax (hεf ▸ hklf) l hil hlt (hhalf l hlt) b
      rwa [← hg] at h)
    hCr'
  obtain ⟨γ, hγ, hb⟩ := hsum
  refine ⟨γ, hγ, fun a ha => ?_⟩
  have h := hb a ha
  rw [htk, hti] at h
  rw [← hg]
  refine ENNReal.div_le_of_le_mul' (h.trans ?_)
  rw [hGtype]
  refine mul_le_mul' le_rfl ?_
  have hB0 : 0 ≤ (48*Cr+118) * K^3 * (1 + (lag : ℝ))^3 * g^3 := by
    have : 0 ≤ Cr := hCr0.le
    positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hB0 hp0.le]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ.le)

end SigmaModel
