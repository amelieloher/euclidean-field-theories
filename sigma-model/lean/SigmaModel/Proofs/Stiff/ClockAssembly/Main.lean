module

public import SigmaModel.Proofs.Stiff.ClockAssembly.Rules
public import SigmaModel.Proofs.Stiff.ClockAssembly.Chain
public import SigmaModel.Statements.Stiff.Prediction
public import SigmaModel.Statements.Compact.Profiles
public import SigmaModel.Proofs.Compact.Profiles.Parameters

/-!
# `CompactClockConstruction` from its parts: the choice of the constants
P2:L980–988, L2345–2350, L2945–2971. The order is: the class F; the precision constants; the
history rate; the rates of the energies and of the increments; the width h; η, cK, csp, α; the
amplitudes; ε; L; the trajectory; the energy constants; CL; the centres; the penalty; τ; T; σ; the
truncation; the mesh; δ; the margins; the moves; the period.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel.ClockSupply

noncomputable section

theorem valid_delta {t : Tests} (h : t.Valid) {δ : ℝ} (hδ : 0 < δ) :
    ({t with δ := δ} : Tests).Valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hδ, h15⟩

theorem exists_tests (pen : PassProfile 1 2) {h k ζ τ ν T rate σ ε δ : ℝ} (rcut : ℕ) {mesh : ℕ}
    (h1 : 0 < h) (h2 : 0 < k) (h3 : 0 < ζ) (h4 : ζ ≤ 1) (h5 : 0 < τ) (h6 : τ < 1) (h7 : 0 < ν)
    (h8 : 0 < T) (h9 : 0 < rate) (h10 : rate < 1) (h11 : 0 < σ) (h12 : 0 < ε) (h13 : 0 < δ)
    (h14 : 0 < mesh) :
    ∃ d : Tests, d.Valid ∧ d.penProfile = pen ∧ d.h = h ∧ d.kpen = k ∧ d.ζ = ζ ∧ d.τ = τ ∧
      d.ν₀ = ν ∧ d.T = T ∧ d.rate = rate ∧ d.σ = σ ∧ d.rcut = rcut ∧ d.ε = ε ∧ d.mesh = mesh ∧
      d.δ = δ := by
  obtain ⟨d, hd, h⟩ := CompactTestParametersExist.proof h k ζ τ ν T rate σ ε δ rcut mesh h1 h2 h3
    h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨{d with penProfile := pen}, hd, rfl, h⟩

/-- The rates, from the bounds which the sources ask. -/
theorem exists_rates {x₁ x₂ x₃ v rE rG a : ℝ} (h1 : 0 < x₁) (h2 : 0 < x₂) (h3 : 0 < x₃)
    (hv : 0 < v) (hG : 0 < rG) :
    ∃ h η : ℝ, 0 < h ∧ h ≤ x₁ ∧ h ≤ x₂ ∧ h ≤ x₃/8 ∧ h < x₃/4 ∧ h < v/4 ∧ 0 < η ∧ η < rG ∧
      η < v/4 ∧ ∀ rS : ℝ, 0 < rS → 0 < rE → 0 < a → ∃ cK csp α : ℝ, 0 < cK ∧ cK < h/4 ∧
        cK < rS ∧ 4*cK ≤ rE ∧ 0 < csp ∧ 8*csp < cK ∧ 2*csp ≤ a ∧ 4*csp < rE ∧ 0 < α ∧
        α < cK/8 ∧ α < rS ∧ α < η/100 ∧ α ≤ csp/2 ∧ α ≤ 1/2 := by
  obtain ⟨h, p1, p2⟩ : ∃ h, 0 < h ∧ h ≤ x₁ ∧ h ≤ x₂ ∧ h ≤ x₃/8 ∧ h ≤ v/8 :=
    ⟨min (min x₁ x₂) (min (x₃/8) (v/8)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, q1, q2, q3⟩ : ∃ η, 0 < η ∧ η ≤ rG/2 ∧ η ≤ v/8 :=
    ⟨min (rG/2) (v/8), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨h, η, p1, p2.1, p2.2.1, p2.2.2.1, by linarith [p2.2.2.1], by linarith [p2.2.2.2], q1,
    by linarith, by linarith, fun rS hrS hrE ha => ?_⟩
  obtain ⟨cK, k1, k2, k3, k4⟩ : ∃ cK, 0 < cK ∧ cK ≤ h/8 ∧ cK ≤ rS/2 ∧ cK ≤ rE/4 :=
    ⟨min (h/8) (min (rS/2) (rE/4)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨csp, s1, s2, s3⟩ : ∃ csp, 0 < csp ∧ csp ≤ cK/16 ∧ csp ≤ a/2 :=
    ⟨min (cK/16) (a/2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨α, l1, l2, l3, l4, l5, l6⟩ : ∃ α, 0 < α ∧ α ≤ cK/16 ∧ α ≤ η/200 ∧ α ≤ csp/2 ∧
      α ≤ 1/2 ∧ α ≤ rS/2 :=
    ⟨min (min (cK/16) (η/200)) (min (csp/2) (min (1/2) (rS/2))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  exact ⟨cK, csp, α, k1, by linarith, by linarith, by linarith, s1, by linarith, by linarith,
    by linarith, l1, by linarith, by linarith, by linarith, l4, l5⟩

/-- The bounds of δ for the radii. -/
theorem exists_delta {δ₁ δ₂ τ σ k : ℝ} (h1 : 0 < δ₁) (h2 : 0 < δ₂) (hτ : 0 < τ) (hσ : 0 < σ)
    (hk : 0 < k) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ δ₀ ≤ δ₂ ∧
      ∀ δ ≤ δ₀, Real.sqrt δ ≤ τ^3 ∧ Real.sqrt (k*δ) ≤ σ/8 := by
  refine ⟨min (min δ₁ δ₂) (min ((τ^3)^2) ((σ/8)^2/k)), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    fun δ hδ => ⟨?_, ?_⟩⟩
  · exact Real.sqrt_le_iff.2 ⟨by positivity,
      hδ.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hk] at this
    linarith

theorem clockConstants_of (hTraj : ClockTrajectory.Stmt) (hPred : UniformPrediction.Stmt)
    (hReg : RegularEnergy.Stmt) (hInc : GridIncrement.Stmt) (hCen : ClockCentres.Stmt)
    (hRat : ClockRatios.Stmt) (hStr : ClockStrips.Stmt) (h1 : ClockLocalTests.Stmt)
    (h2 : ClockPasses.Stmt) (h3 : ClockFamilies.Stmt) (hSys : ClockSystems.Stmt)
    (hCon : ClockConditional.Stmt) (hHis : ClockHistories.Stmt) (h4 : ClockFirsts.Stmt)
    (hFH : ClockFirstHistory.Stmt) (hFL : ClockFirstLevel.Stmt) (h5 : ClockEndFamilies.Stmt)
    (hEnd : ClockEnds.Stmt) : ForClockRules fun _ r Cinc ρ => r.Supplies Cinc ρ := by
  intro d hd φ hφ a₂Min
  have hQ := localParts_of h1 h2 h3 h4 h5 hd hφ
  obtain ⟨pen⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨a₂, ha₂, ha₂M⟩ : ∃ a₂ : ℝ, 8 < a₂ ∧ a₂Min ≤ a₂ :=
    ⟨max 9 a₂Min, lt_max_of_lt_left (by norm_num), le_max_right _ _⟩
  -- the rates
  obtain ⟨F, hF0, x₁, hx₁, hTraj⟩ := hTraj d hd φ hφ
  obtain ⟨c, B, a, hc, hB, ha, hPred⟩ := hPred φ hφ F
  obtain ⟨v₁, hv₁, hCon⟩ := hCon d hd φ hφ
  obtain ⟨v₂, hv₂, hHis⟩ := hHis d hd φ hφ
  obtain ⟨v, hv, hFH⟩ := hFH d hd
  obtain ⟨vh, hvh, hvh1, hvh2⟩ : ∃ vh, 0 < vh ∧ vh ≤ v₁ ∧ vh ≤ v₂ :=
    ⟨min v₁ v₂, lt_min hv₁ hv₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨rE, hrE, hReg⟩ := hReg d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rG, hrG, hInc⟩ := hInc d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨x₂, hx₂, -, hRat⟩ := hRat d hd φ hφ F rE hrE
  obtain ⟨h, η, hh, hhx₁, hhx₂, hhF, hhF4, hhv, hη, hηG, hηv, hrates⟩ :=
    exists_rates (rE := rE) (a := a) hx₁ hx₂ F.rate_pos hv hrG
  obtain ⟨rS, hrS, hStr⟩ := hStr φ hφ F c B a h η hc hB ha hh hhF hη
  obtain ⟨cK, csp, α, hcK, hcKh, hcKS, hcKE, hcsp, hcspK, hcspa, hcspE, hα, hαK, hαS, hαη, hαc,
    hαh⟩ := hrates rS hrS hrE ha
  obtain ⟨A, E, hA, hE, L₁, -, hStr⟩ := hStr cK csp α hcK (lt_min hcKh hcKS) hcsp hcspK hcspa hα
    (lt_min hαK hαS)
  obtain ⟨ε, hε, hQ⟩ := hQ pen pen a₂ ha₂ c B a cK csp η hc hB ha hcK hcsp hη
  obtain ⟨L₂, hL₂, hQ⟩ := hQ ε hε le_rfl
  obtain ⟨L₃, -, hPred⟩ := hPred h hh hhF cK csp α A E ε hcsp hcspK hcKh hα hαK hA hE hε
  obtain ⟨L₄, -, hReg⟩ := hReg csp hcsp hcspE
  obtain ⟨L₅, -, hInc⟩ := hInc η csp hη hηG hcsp
  obtain ⟨L₆, -, hRat⟩ := hRat h hh hhx₂
  obtain ⟨L₇, -, hTraj⟩ := hTraj h hh hhx₁
  obtain ⟨L₈, -, hCen⟩ := hCen d hd φ hφ c B a csp η hc hB ha hcsp hη
  refine ⟨F, c, B, a, h, cK, csp, η, α, A, E, ε, hh, hhF4, hcK, hcsp, hη, hα, hcspK, hcKh, hαK,
    hαη, hαc, hαh, hA, hE, hc, hB, ha, hε,
    max L₂ (max L₁ (max L₃ (max L₄ (max L₅ (max L₆ (max L₇ L₈)))))), lt_max_of_lt_left hL₂, ?_⟩
  intro L hL hLd hL8
  simp only [max_le_iff] at hL
  obtain ⟨hl2, hl1, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hL
  have hLpos : 1000000 < L := hL₂.trans_le hl2
  have : NeZero L := ⟨by omega⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL8c : 8 ≤ L*csp := hL8.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) hLr.le)
  have hL8e : 8 ≤ L*min csp η := hL8.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hLr.le)
  -- the constants at fixed side
  obtain ⟨κ₀, C₀, polys, T, Mt, αt, ζt, Bt, ρ, hTow, hTr⟩ := hTraj L hl7 hLd
  obtain ⟨M, M', p, Creg, hM, hM', hp, hCreg, hReg⟩ := hReg L hl4 hLd hL8c
  obtain ⟨e, Cinc, Cref, he, hCinc, hRat⟩ :=
    hRat L hl6 κ₀ polys T Mt αt ζt Bt ρ hTr Creg hCreg
  refine ⟨κ₀, C₀, hTr.start, hTr.forms, hTow, T, e, h, Cinc, ρ, hh,
    fun m => one_pos.trans_le (he m), hCinc, hTr.constants.2.1, hTr.constants.2.2, fun Cmin => ?_⟩
  obtain ⟨CL, hCL, hCL1, hCL2, hCL3⟩ : ∃ CL, 0 < CL ∧ Cmin ≤ CL ∧ Creg ≤ CL ∧ Cref ≤ CL :=
    ⟨max Creg (max Cmin Cref), lt_max_of_lt_left hCreg,
      (le_max_left _ _).trans (le_max_right _ _), le_max_left _ _,
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨bP, hbP, hPred⟩ := hPred L hl3 CL hCL
  obtain ⟨Cc, ac, τ₁, hCc, hac, hτ₁, hτ₁1, hCen⟩ := hCen L hl8 M M' hM hM'
  obtain ⟨τ₂, σ₂, hτ₂, -, hσ₂, -, hReg⟩ := hReg Cc ac hCc hac
  obtain ⟨Mg, hMg, hMM⟩ : ∃ Mg, 0 < Mg ∧ ∀ m ≤ 8, 4 ≤ m → M m ≤ Mg := by
    refine ⟨∑ m ∈ Finset.range 9, M m, Finset.sum_pos (fun m _ => hM m) (by simp),
      fun m hm _ => Finset.single_le_sum (f := M) (fun m _ => (hM m).le) ?_⟩
    simp only [Finset.mem_range]
    omega
  obtain ⟨τ₃, σ₃, Cm, hτ₃, hσ₃, -, hCm, hInc⟩ :=
    hInc L hl5 hL8e Mg M' p Cc ac hMg hM' hp hCc hac
  obtain ⟨hN, kp, hhN, hkp, hQ⟩ := hQ L hl2 hLd hL8 M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨ζ, τ₄, hζ, hζ1, hτ₄, -, hQ⟩ := hQ hN kp le_rfl hkp le_rfl
  refine ⟨M, M', p, CL, Cc, ac, hN, kp, ζ, min τ₁ (min τ₂ (min τ₃ τ₄)), hM, hM', hp, hCL, hCL1,
    hCc, hac, hhN, hkp, hζ, hζ1, lt_min hτ₁ (lt_min hτ₂ (lt_min hτ₃ hτ₄)),
    (min_le_left _ _).trans_lt hτ₁1, ?_⟩
  intro τ hτ hττ Tmax hTmax
  simp only [le_min_iff] at hττ
  obtain ⟨hτ1, hτ2, hτ3, hτ4⟩ := hττ
  -- the tests
  obtain ⟨ν, hν, hQ⟩ := hQ ζ τ hζ le_rfl hτ hτ4
  obtain ⟨T₁, hT₁, hQ⟩ := hQ ν hν le_rfl
  obtain ⟨ω, hω, hω1, hQ⟩ := hQ (min T₁ Tmax) (lt_min hT₁ hTmax) (min_le_left _ _)
  obtain ⟨σ₁, hσ₁, hQ⟩ := hQ ω hω le_rfl
  refine ⟨min (min σ₁ (τ/100)) (min (σ₂*τ) (σ₃*τ)), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro σ hσ hσσ meshMin pathChord hpc
  simp only [le_min_iff] at hσσ
  obtain ⟨⟨hσ1, -⟩, hσ2, hσ3⟩ := hσσ
  obtain ⟨rc, u, hu, hQ⟩ := hQ σ hσ hσ1
  obtain ⟨m₁, hQ⟩ := hQ rc u le_rfl hu le_rfl (pathChord a₂) (hpc a₂ ha₂)
  obtain ⟨mesh, hmesh0, hmesh1, hmesh2⟩ : ∃ mesh : ℕ, 0 < mesh ∧ m₁ ≤ mesh ∧ meshMin a₂ ≤ mesh :=
    ⟨max 1 (max m₁ (meshMin a₂)), by simp, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨δ₁, Ac, hδ₁, hAc, hCen⟩ := hCen kp τ σ hkp hτ hτ1 hσ
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (L : ℝ)^2 + |Real.log τ| + |Real.log σ| := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  obtain ⟨S, hS, hSdef⟩ : ∃ S : ℝ, 0 < S ∧ S = Ac + Cm*(1+Ac+l) + 1 := ⟨_, by positivity, rfl⟩
  obtain ⟨δ₂, hδ₂, hQ⟩ := hQ mesh hmesh1 S hS
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀2, hroots⟩ := exists_delta hδ₁ hδ₂ hτ hσ hkp
  obtain ⟨t₀, ht₀, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := exists_tests pen rc
    hhN hkp hζ hζ1 hτ (hτ1.trans_lt hτ₁1) hν (lt_min hT₁ hTmax) hω hω1 hσ hu hδ₀ hmesh0
  refine ⟨t₀, a₂, pen, S, ht₀, e5, e9, e2, e3, e4, by rw [e7]; exact min_le_right _ _, ha₂, ha₂M,
    by rw [e12]; exact hmesh2, hS, by rw [e13]; exact (hroots δ₀ le_rfl).1,
    by rw [e13]; exact (hroots δ₀ le_rfl).2, ?_⟩
  intro δ hδ hδδ
  rw [e13] at hδδ
  have ht : ({t₀ with δ := δ} : Tests).Valid := valid_delta ht₀ hδ
  obtain ⟨j, smin, Ader, hAder, hj1, hj2, hj3, hj4, hCen⟩ := hCen δ hδ (hδδ.trans hδ₀1)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, s₀ = max smin ⌈Cm*(1+j+l)⌉₊ := ⟨_, rfl⟩
  have hs₀1 : smin ≤ s₀ := hs₀ ▸ le_max_left _ _
  have hs₀2 : ⌈Cm*(1+j+l)⌉₊ ≤ s₀ := hs₀ ▸ le_max_right _ _
  have hs₀S : (s₀ : ℝ) ≤ S*(1+|Real.log δ|) := by
    rw [hs₀, hSdef]
    exact margin_bound hAc hCm hl0 (by linarith [abs_nonneg (Real.log δ)]) hj3 hj4
  -- the rules
  let r : ClockRules d :=
    { φ := φ, F := F, κ₀ := κ₀, h := h, CL := CL, csp := csp, η := η, α := α, A := A,
      E := E, cK := cK, M := M, M' := M', p := p, c := c, B := B, aPred := a,
      Cc := Cc, ac := ac, C₁ := 1, cρ := 1, ρ := ρ, ε := ε, t := {t₀ with δ := δ}, a₂ := a₂,
      a₃ := pathChord a₂, cut := pen, j := j, s₀ := s₀, radius := 0, Ader := Ader,
      Cmove := 1, Pmove := 0, cDrop := 1, cPath := 1, L := L, a := 1, h₁ := h, T := T, e := e }
  have hrS : r.Sizes :=
    { bump := hφ, width := ⟨hh, hhF, hh, le_rfl⟩, entry := ⟨hcK, hcKh⟩, space := ⟨hcsp, hcspK⟩,
      increment := hη, history := ⟨hα, hαK, hαη, hαc, hαh⟩, strip := ⟨hA, hE, hCL, hε⟩,
      precision := ⟨hc, hB, ha⟩, side := ⟨hLpos, hLd, hL8⟩, errors := he,
      regular := ⟨hM, hM', hp⟩, centres := ⟨hCc, hac, hAder⟩,
      margin := ⟨hj2.trans hs₀1, hj1.trans hs₀1⟩, chords := ⟨ha₂, hpc a₂ ha₂⟩ }
  have hrQ : LocalParts r := hQ δ hδ (hδδ.trans hδ₀2) r rfl ht e1 rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 rfl hs₀S hrS
  have hrP : r.Predictions := ⟨bP, hbP, fun b hb g hg hgL k κ K q1 q2 q3 q4 =>
    hPred b hb g hg hgL κ (κ₀ k) K q1 q2 q3 q4⟩
  obtain ⟨ra, Cmo, Q, cD, cP, hCmo, hcD, hcP, P, K, hPp, hKp, hmoves⟩ :=
    exists_moves hSys hEnd hd hrS hrQ hrP
  refine ⟨j, s₀, ra, Ader, hAder, hj2.trans hs₀1, hj1.trans hs₀1, hs₀S, Cmo, Q, cD, cP, hCmo, hcD,
    hcP, fun a' _ C₁' => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hmoves a' C₁'
  change (withPeriod (r.withMoves ra Cmo Q cD cP) a' C₁').Supplies Cinc ρ
  have hrad₂ : ConditionalRadii ({t₀ with δ := δ} : Tests) τ₂ σ₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e3, e5, e9]
    exacts [hτ, hτ2, hσ, hσ2, (hroots δ hδδ).1, (hroots δ hδδ).2]
  have hrad₃ : ConditionalRadii ({t₀ with δ := δ} : Tests) τ₃ σ₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e3, e5, e9]
    exacts [hτ, hτ3, hσ, hσ3, (hroots δ hδδ).1, (hroots δ hδδ).2]
  refine supplies_of (vh := vh) k1 k2 k3 (hCen _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl e3 e5
    e9 rfl rfl rfl hs₀1 k1 k2 k3) k4 (starts_of k5 (hFH _ k1 k2 hCmo hcD hcP)
      (hFL d hd _ k1 k2 hF0 hTr.start hTr.zero v hhv hηv)) k6 hCreg hCL2 hcspE hvh ?_ ?_
    (fun Ch ch hCh hch => energies_of (fun penCut wallCut =>
      hReg _ ht hrad₂ penCut wallCut j Ader Ch ch hCh hch) (hσ.trans_eq e9.symm))
    (fun Ch ch hCh hch => increments_of (Mg := Mg) hMM ?_)
    (hRat _ rfl rfl rfl rfl rfl rfl rfl rfl hCL3 k1)
    (hStr d hd _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hl1 k1 k2 k3 Creg rE hCreg hCL2
      hcKE)
  · obtain ⟨C₀, c₀, b₀, N₀, a1, a2, a3, h⟩ := hCon _ rfl k1 k2 k3 hCmo hcD hcP P K hPp hKp
    exact ⟨C₀, c₀, b₀, N₀, a1, a2, a3, fun Ch ch x1 x2 x3 => h Ch ch vh x1 x2 x3 hvh hvh1⟩
  · obtain ⟨C₀, c₀, b₀, N₀, a1, a2, a3, h⟩ := hHis _ rfl k1 k2 hCmo hcD hcP P K hPp hKp
    exact ⟨C₀, c₀, b₀, N₀, a1, a2, a3, fun Ch ch x1 x2 x3 => h Ch ch vh x1 x2 x3 hvh hvh2⟩
  · obtain ⟨sm, -, -, hsm, b₀, hb₀, h⟩ := hInc _ ht hrad₃ j Ader Ch ch hCh hch
    refine ⟨sm, le_trans ?_ hs₀2, b₀, hb₀, h⟩
    have h6 : (sm : ℝ) ≤ Cm*(1+j+l) := by
      refine hsm.trans (le_of_eq ?_)
      simp only [e5, e9, hl]
      ring
    exact_mod_cast h6.trans (Nat.le_ceil _)

/-- `CompactClockConstruction` from its parts. -/
theorem compactClockConstruction_of (hTraj : ClockTrajectory.Stmt) (hPred : UniformPrediction.Stmt)
    (hReg : RegularEnergy.Stmt) (hInc : GridIncrement.Stmt) (hCen : ClockCentres.Stmt)
    (hRat : ClockRatios.Stmt) (hStr : ClockStrips.Stmt) (h1 : ClockLocalTests.Stmt)
    (h2 : ClockPasses.Stmt) (h3 : ClockFamilies.Stmt) (hSys : ClockSystems.Stmt)
    (hCon : ClockConditional.Stmt) (hHis : ClockHistories.Stmt) (h4 : ClockFirsts.Stmt)
    (hFH : ClockFirstHistory.Stmt) (hFL : ClockFirstLevel.Stmt) (h5 : ClockEndFamilies.Stmt)
    (hEnd : ClockEnds.Stmt) (hG : ScheduleGeometry.Stmt) (hA : ChainStart.Stmt)
    (hB : ChainStep.Stmt) (hE : ChainEnd.Stmt) : CompactClockConstruction.Stmt :=
  construction_of (clockConstants_of hTraj hPred hReg hInc hCen hRat hStr h1 h2 h3 hSys hCon hHis
    h4 hFH hFL h5 hEnd) hG hA hB hE

end
end SigmaModel.ClockSupply
