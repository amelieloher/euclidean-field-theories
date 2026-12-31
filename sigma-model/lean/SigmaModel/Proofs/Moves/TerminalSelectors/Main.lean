module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Agreement
public import SigmaModel.Proofs.Moves.TerminalSelectors.Scale
public import SigmaModel.Proofs.Moves.TerminalSelectors.Assembly
public import SigmaModel.Proofs.Moves.FlowTests.Proof
public import SigmaModel.Proofs.Moves.LocalIncrement.LocalIncrement
public import SigmaModel.Proofs.Moves.PenaltyJets.Regularity
public import SigmaModel.Proofs.Moves.EndCounts.EnergySum
public import SigmaModel.Statements.Moves.ObservationAssembly

/-!
# CompactTerminalSelectors (P2:L1510-1536, L1651-1754)

The selectors of the last stage for `n ≥ 4`, with paths. The construction of the observation
selectors without observation maps: a bond chooses uniformly among the ordinary flows at its two
ends, switched off where a truncated weighted sum nearby is large, and the mass flows at the nearby
sites. The weights are smoothed tests of computed local increments (P2:L1716-1725), which agree
exactly on matched patches (P2:L1726-1738, L1769).
-/

public section

open MeasureTheory Set SigmaModel.Compact

namespace SigmaModel

open CompactTerminalSelectors

namespace CompactTerminalSelectors

variable {R n : ℕ} [NeZero R]

/-- The bound of the weights of all candidates at the scale `b`, from the jets. -/
theorem smoothBound_candWeight_scale {P : Par} {d : Tests} {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    {C CG c agr : ℝ} {s : ℕ} (S : Setup P d U Δ C CG c agr s) (base : Sph n) {Dsw : ℕ}
    {E B K : ℝ} (m M : ℕ)
    (hjets : ∀ (high : Bool) (y : Site R R) (I : Finset (Site R R)) (z : Sph n),
      smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
          candWeight P S.dim d Δ base high y I (fun x => r (.inl x)) z) m
        (2 ^ m * ((((P.readSet y).card : ℝ) + 1) * (E / P.w ^ (n + 2))) ^ m *
          ((((switchRead d I).card : ℝ) + 1) * (E / P.w ^ (n + 2))) ^ m))
    (hle : ∀ a c' : ℕ, a ≤ (2 * (4 * P.k + P.r + 2) + 1) ^ 2 →
      c' ≤ 2 * (2 * (Dsw + d.rcut + 3) + 1) ^ 2 →
      2 ^ m * (((a : ℝ) + 1) * (E / P.w ^ (n + 2))) ^ m *
        (((c' : ℝ) + 1) * (E / P.w ^ (n + 2))) ^ m ≤ K * P.b ^ M)
    (hK : K ≤ B) (hM : (M : ℝ) ≤ B) (hb : 1 ≤ P.b) (hB : 0 ≤ B)
    (e : Bond R) (i : Idx P Dsw e) (z : Sph n) :
    smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
      candWeight P S.dim d Δ base (idxHigh i) (idxSite i) (idxSwitch i) (fun x => r (.inl x)) z) m
      (B * P.b ^ B) := by
  refine MovesMixture.smoothBound_of_le (hjets (idxHigh i) (idxSite i) (idxSwitch i) z) ?_
  refine (hle _ _ (card_readSet_le P (idxSite i))
    (card_switchRead_le d (idx_switch_subset i))).trans ?_
  have h2 : P.b ^ M ≤ P.b ^ B := by
    rw [← Real.rpow_natCast P.b M]
    exact Real.rpow_le_rpow_of_exponent_le hb hM
  exact mul_le_mul hK h2 (pow_nonneg (zero_le_one.trans hb) _) hB

end CompactTerminalSelectors

/-- `CompactTerminalSelectors`, P2:L1510-1536 at the last stage. -/
theorem CompactTerminalSelectors.proof : CompactTerminalSelectors.Stmt := by
  intro n hn C c cstar Cstar csp agr hC hc hcstar hCstar hcsp hagr π cut a₂ _
  have hn3 : 3 ≤ n := by omega
  obtain ⟨κi, hκi, hinc⟩ := CompactLocalIncrement.proof
  obtain ⟨ζ₀, τ₀, hζ₀, hζ₀1, hτ₀, hτ₀1, h⟩ :=
    CompactRegularFlowTests.proof n hn C c cstar Cstar csp hC hc hcstar hCstar hcsp π
  refine ⟨ζ₀, τ₀, hζ₀, hζ₀1, hτ₀, hτ₀1, fun ζ τ hζ hζle hτ hτle => ?_⟩
  obtain ⟨T₀, hT₀, h⟩ := h ζ τ hζ hζle hτ hτle
  obtain ⟨T₁, hT₁, hsmall⟩ := small_T (τ := τ / 32) (K := 1) (by positivity) one_pos
  refine ⟨min T₀ T₁, lt_min hT₀ hT₁, fun T hT hTle => ?_⟩
  obtain ⟨ω₀, hω₀, hω₀1, h⟩ := h T hT (hTle.trans (min_le_left _ _))
  refine ⟨ω₀, hω₀, hω₀1, fun ω hω hωle => ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := h ω hω hωle
  refine ⟨δ₀, hδ₀, fun d hd hpen hdζ hdτ hdT hdrate hdδ s₀ => ?_⟩
  obtain ⟨k, rOrd, l, tOrd, tHigh, hOrd, κ, amin, Λ, S, hpath, Cflow, m₀, bf, h2r, h1l, hrk,
    h2l, htO, htH, hhO, hκ, hamin, hΛ, hS, hpa, hCf, hm₀, hbf, hflow⟩ :=
    h d hd hpen hdζ hdτ hdT hdrate hdδ
  have hτ1 : d.τ < 1 := by rw [hdτ]; exact hτle.trans_lt hτ₀1
  have hτd : 0 < d.τ := by rwa [hdτ]
  have hTd : 0 < d.T := by rwa [hdT]
  have hrate : 0 < d.rate := by rwa [hdrate]
  have hchord : 1 * (8 * d.T) ^ (1 / Compact.p) < d.τ / 32 := by
    rw [hdτ, hdT]
    exact hsmall T hT (hTle.trans (min_le_right _ _))
  have hδpos : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdτ hdT hdrate
  refine ⟨hpath / 2, hpath, k, half_pos hpa, hpa, fun Dsw => ?_⟩
  -- the constants which do not depend on `b`
  obtain ⟨L, hL, hlip⟩ := exists_rpow_lip
  obtain ⟨Ez, hEz, hEzl⟩ := exists_ezero_lip d hrate.le
  obtain ⟨CV, hCV, hV⟩ := CompactPenaltyRegularity.proof n hn3 d hd c hc
  obtain ⟨CG, hCG⟩ : ∃ CG : ℝ, CG = C + CV := ⟨_, rfl⟩
  have hCG0 : 0 ≤ CG := hCG ▸ add_nonneg hC.le hCV.le
  obtain ⟨Bd, hBd, hderiv⟩ := exists_deriv_close C CG agr d.τ k hC.le hCG0 hagr hτd
  obtain ⟨tm, htm⟩ : ∃ tm : ℝ, tm = max tOrd tHigh := ⟨_, rfl⟩
  have htm0 : 0 ≤ tm := htm ▸ htO.le.trans (le_max_left _ _)
  obtain ⟨D10, hD10, hjet10⟩ := exists_rule_jets (n := n) hn3 tm 10
  obtain ⟨Aj, hAj, hjacb⟩ := exists_rule_jac (n := n) hn3 tm k
  obtain ⟨E9, hE9, hw9⟩ := exists_candWeight_jets (n := n) hn3 9
  obtain ⟨K9, hK9⟩ : ∃ K9 : ℝ, K9 = 2 ^ 9 *
      ((readConst k κi s₀ agr + 1) * (E9 * radiusConst k κi s₀ agr ^ (n + 2))) ^ 9 *
      ((((2 * (2 * (Dsw + d.rcut + 3) + 1) ^ 2 : ℕ) : ℝ) + 1) *
        (E9 * radiusConst k κi s₀ agr ^ (n + 2))) ^ 9 := ⟨_, rfl⟩
  have hK90 : 0 ≤ K9 := by
    have h1 := readConst_nonneg k κi s₀ agr
    have h2 := (radiusConst_pos k κi s₀ agr).le
    have h3 : 0 ≤ E9 := zero_le_one.trans hE9
    rw [hK9]
    refine mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg ?_ _)) (pow_nonneg ?_ _)
    · exact mul_nonneg (by linarith) (mul_nonneg h3 (pow_nonneg h2 _))
    · exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (mul_nonneg h3 (pow_nonneg h2 _))
  obtain ⟨M9, hM9⟩ : ∃ M9 : ℕ, M9 = 9 * (2 + 18 * (n + 2)) := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ, kk = Dsw + 4 * k + 3 := ⟨_, rfl⟩
  obtain ⟨KD, hKD⟩ : ∃ KD : ℝ,
      KD = (Dsw + 10 * k + 4 * d.rcut + 11 : ℕ) + κi * (s₀ + 3 / agr + k + 2) := ⟨_, rfl⟩
  have hKD0 : 0 ≤ KD := by
    have : 0 ≤ 3 / agr := div_nonneg (by norm_num) hagr.le
    rw [hKD]
    positivity
  obtain ⟨Ov, hOv⟩ : ∃ Ov : ℝ, Ov = ((2 * (4 * kk + 1) ^ 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hOv0 : 0 ≤ Ov := hOv ▸ Nat.cast_nonneg _
  have hM90 : (0 : ℝ) ≤ (M9 : ℝ) := Nat.cast_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + KD + Ov + Cflow + D10 + Aj + 2 * tm + K9 + M9 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨mmin, hmmin⟩ : ∃ mmin : ℝ,
      mmin = ((2 + 2 * (2 * (Dsw + 2 * k + 2) + 1) ^ 2 : ℕ) : ℝ)⁻¹ * (m₀ / 2) := ⟨_, rfl⟩
  have hmmin0 : 0 < mmin :=
    hmmin ▸ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (half_pos hm₀)
  obtain ⟨η, hη0, η1, hsm⟩ := exists_small k hOrd κ amin Λ S d.τ d.T Bd Ez L tm hhO hκ hamin
    hΛ hS hτd hTd hBd hEz hL
  obtain ⟨Λm, hΛm⟩ : ∃ Λm : ℝ, Λm = max 1 S := ⟨_, rfl⟩
  have hΛm0 : 0 ≤ Λm := hΛm ▸ zero_le_one.trans (le_max_left _ _)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = max bf (max 1 (max (1 / η) ((2 * (Λm * Bd)) ^ 2))) :=
    ⟨_, rfl⟩
  have hb₀1 : 1 ≤ b₀ := hb₀ ▸ (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨B, mmin, b₀, kk, hB1, hmmin0, hb₀1, by omega, fun b hb => ?_⟩
  intro D
  -- the constants at the scale `b`
  rw [hb₀] at hb
  have hbf' : bf ≤ b := (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbη : 1 / η ≤ b :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hbK : (2 * (Λm * Bd)) ^ 2 ≤ b :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = stage s₀ agr b := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Par,
      P = scalePar k rOrd l tOrd tHigh hOrd κ amin Λ S κi s₀ agr b := ⟨_, rfl⟩
  have ePk : P.k = k := by rw [hP]; rfl
  have ePr : P.r = κi * (s + k + 1) := by rw [hP, hs]; rfl
  have ePb : P.b = b := by rw [hP]; rfl
  have ePS : P.S = S := by rw [hP]; rfl
  have ePh : P.h = Real.exp (-agr * s / 3) := by rw [hP, hs]; rfl
  have hhb : P.h ≤ 1 / b := by
    rw [ePh, hs]
    exact exp_stage_le hagr hb1
  have hhη : P.h ≤ η := hhb.trans (by
    rw [div_le_iff₀ hb0]
    rw [div_le_iff₀ hη0] at hbη
    linarith)
  have hh0 : 0 < P.h := ePh ▸ Real.exp_pos _
  have hw0 : 0 < P.w := by
    rw [hP]
    exact w_pos
  have hwh : P.w ≤ P.h := by
    rw [hP]
    exact w_le_h hagr
  have hwη : P.w ≤ η := hwh.trans hhη
  have hwexp : 16 * ((((2 * (4 * P.k + P.r + 2) + 1) ^ 2 : ℕ) : ℝ) + 1) ^ 3 * P.w ≤
      Real.exp (-agr * s) := by
    rw [hP, hs]
    exact w_exp
  have hradii : P.Radii := by
    rw [hP]
    exact ⟨h2r, h1l, hrk, h2l⟩
  have hr1 : 1 ≤ P.r := by
    rw [ePr]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
  have epatch : P.patchRad d Dsw = Dsw + 10 * k + P.r + 4 * d.rcut + 10 := by
    unfold Par.patchRad
    rw [ePk]
  have hpD : P.patchRad d Dsw + 1 ≤ D := by
    have h1 := radius_le_mul (s₀ := s₀) (κi := κi) (k := k) hagr hb1
    rw [← hs, ← ePr] at h1
    have h2 := one_le_one_add_log hb1
    have h3 : ((Dsw + 10 * k + 4 * d.rcut + 11 : ℕ) : ℝ) ≤
        (Dsw + 10 * k + 4 * d.rcut + 11 : ℕ) * (1 + Real.log b) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h2
    have h4 : ((P.patchRad d Dsw + 1 : ℕ) : ℝ) ≤ KD * (1 + Real.log b) := by
      have e : P.patchRad d Dsw + 1 = (Dsw + 10 * k + 4 * d.rcut + 11) + P.r := by
        rw [epatch]
        ring
      rw [e, Nat.cast_add, hKD, add_mul]
      exact add_le_add h3 h1
    have h5 : KD * (1 + Real.log b) ≤ B * (1 + Real.log b) :=
      mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans h2)
    exact Nat.cast_le.mp ((h4.trans h5).trans (Nat.le_ceil _))
  have hrD : P.r + 1 ≤ D := by omega
  have hkD : k + 1 ≤ D := by omega
  have htime : ∀ high, 0 ≤ P.time high ∧ P.time high ≤ tm := by
    intro high
    rw [hP, htm]
    cases high
    · exact ⟨htO.le, le_max_left _ _⟩
    · exact ⟨htH.le, le_max_right _ _⟩
  have hlam0 : ∀ high, 0 < P.lam high := by
    intro high
    cases high
    · exact one_pos
    · change 0 < P.S
      rw [ePS]
      exact hS
  have hbh : ∀ high, P.lam high * Bd * P.h ≤ P.b ^ (-1 / 2 : ℝ) / 2 := by
    intro high
    have h1 : P.lam high ≤ Λm := by
      cases high
      · exact hΛm ▸ le_max_left _ _
      · change P.S ≤ Λm
        rw [ePS, hΛm]
        exact le_max_right _ _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hBd.le) hh0.le).trans ?_
    rw [ePb]
    exact div_le_rpow_half (mul_nonneg hΛm0 hBd.le) hb1 hbK hhb
  have Sm : Small P d Bd Ez L tm :=
    hsm P d ePk (by rw [hP]; rfl) (by rw [hP]; rfl) (by rw [hP]; rfl) (by rw [hP]; rfl) ePS
      rfl rfl hw0.le hh0.le hwη hhη htime hbh
  have hmminle : mmin ≤ ((2 + 2 * (2 * P.highRad Dsw + 1) ^ 2 : ℕ) : ℝ)⁻¹ * (m₀ / 2) := by
    have e : P.highRad Dsw = Dsw + 2 * k + 2 := by
      unfold Par.highRad
      rw [ePk]
    rw [e]
    exact hmmin.le
  have ekk : kk = P.movingRad Dsw + 1 := by
    unfold Par.movingRad
    rw [ePk, hkk]
  obtain ⟨base⟩ : Nonempty (Sph n) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  -- the selectors of one torus
  have key : ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R →
      ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy d.τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      ∀ Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ,
      LocalIncrement d.τ C agr s P.k P.r U Δ →
      ∃ _ : Setup P d U Δ C CG c agr s,
        TerminalSelectors d U cut a₂ b B (hpath / 2) hpath mmin kk k D Dsw true
          (bondSel P hn3 d Δ base Dsw) := by
    intro R _ hR U K hU hH hQ Δ hΔ
    have hR3 : 3 ≤ R := by omega
    have S0 : Setup P d U Δ C CG c agr s :=
      { radii := hradii
        side := hR3
        range := hr1
        dim := hn3
        tau_pos := hτd
        tau_lt := hτ1
        CG_nonneg := hCG0
        c_nonneg := hc.le
        inc := hΔ
        reg := hCG ▸ hU.fun_add (hV R hR3).1
        h_eq := ePh
        w_pos := hw0
        w_exp := hwexp
        w_tau := hwη.trans η1
        h_tau := hhη.trans (η1.trans (by linarith))
        lam_pos := hlam0 }
    have F : FlowFacts P d U Cflow hpath m₀ := by
      obtain ⟨h1, h2, h3⟩ := hflow R (by omega) U K hU hH hQ b hbf'
      rw [hP]
      exact ⟨h1, h2, h3⟩
    have hd' := hderiv n R P d U Δ c s S0 ePk rfl
    have T : Tested P hn3 d U Δ Cflow hpath m₀ :=
      tested_of_flow S0 hd' F Sm (fun x q q' h => hEzl R n x q q' P.w hw0.le h) hL hlip
        (by rw [hP]; exact hΛ) (by rw [hP]; exact hκ) (by rw [hP]; exact hamin) hTd hδpos.le
        hchord
    refine ⟨S0, ?_⟩
    have hBt : ∀ high, 0 ≤ P.time high ∧ P.time high ≤ tm ∧ 2 * P.time high ≤ B := fun high =>
      ⟨(htime high).1, (htime high).2, by
        have := (htime high).2
        linarith⟩
    have hcore := terminalSelectors_bondSel S0 T base (Dsw := Dsw) cut a₂ (B := B) (mmin := mmin)
      (T₁ := tm) (k := kk) (kf := k) (D := D) hrate.le hm₀.le ekk ePk.le hpD hB1
      (ePb.symm ▸ hb1) (show Cflow ≤ B by linarith) (show ((2 * (4 * kk + 1) ^ 2 : ℕ) : ℝ) ≤ B by
        rw [← hOv]
        linarith) hmminle hBt
    rw [ePb] at hcore
    refine hcore (fun high y t z ht => ?_) (fun high y t z ht q => ?_) (fun m => ?_)
      (fun e i z => ?_) (fun e i m => ?_)
    · exact MovesMixture.smoothBound_of_le (hjet10 R P high y t z ht) (by linarith)
    · have h1 := hjacb R P hradii ePk high y t z ht q
      have hAB : Aj ≤ B := by linarith
      exact ⟨(inv_anti₀ (zero_lt_one.trans_le hAj) hAB).trans h1.1, h1.2.trans hAB⟩
    · obtain ⟨Em, _, hEm⟩ := exists_rule_jets (n := n) hn3 tm m
      exact ⟨Em, fun high y t z ht => hEm R P high y t z ht⟩
    · rw [← ePb]
      refine smoothBound_candWeight_scale S0 base (E := E9) (K := K9) 9 M9
        (fun high y I z => hw9 R P d S0 base high y I z) (fun a c' ha hc' => ?_)
        (by linarith) (by linarith) (ePb.symm ▸ hb1) (zero_le_one.trans hB1) e i z
      have h1 := weight_le (k := k) (rOrd := rOrd) (l := l) (tOrd := tOrd) (tHigh := tHigh)
        (hOrd := hOrd) (κ := κ) (amin := amin) (Λ := Λ) (S := S) (κi := κi) (s₀ := s₀)
        (agr := agr) (b := b) hagr hb1 9 n a c' (2 * (2 * (Dsw + d.rcut + 3) + 1) ^ 2) hE9
        (by rw [ePk, ePr, hs] at ha; exact ha) hc'
      rw [ePb, hK9, hM9, hP]
      exact h1
    · obtain ⟨Em, _, hEm⟩ := exists_candWeight_jets (n := n) hn3 m
      exact ⟨_, fun z => hEm R P d S0 base (idxHigh i) (idxSite i) (idxSwitch i) z⟩
  -- the reference torus
  intro R' _ hR' U' K' hU' hH' hQ' hMM' hsym
  have h100 : ∀ (N : ℕ), 100 * (D + 1) ≤ N → 100 * (κi * (s + k + 1) + 1) ≤ N := fun N h => by
    rw [← ePr]
    omega
  obtain ⟨Δ', hΔ', hsymΔ, hagree', hrest⟩ := hinc n hn3 C c agr d.τ hC hc hagr hτd hτ1 s₀ s k
    (hs ▸ le_max_left _ _) R' (h100 R' hR') U' hU' hMM' hsym
  rw [← ePr] at hΔ' hsymΔ hagree' hrest
  rw [← ePk] at hΔ' hsymΔ hagree' hrest
  obtain ⟨S', hsel'⟩ := key R' hR' U' K' hU' hH' hQ' Δ' hΔ'
  have hmatch : ∀ (R₁ R₂ : ℕ) [NeZero R₁] [NeZero R₂], 100 * (D + 1) ≤ R₁ →
      ∀ (U₁ : Config (Site R₁ R₁) n → ℝ) (U₂ : Config (Site R₂ R₂) n → ℝ)
        (Δ₁ : Finset (Site R₁ R₁) → Config (Site R₁ R₁) n → Config (Site R₁ R₁) n → ℝ)
        (Δ₂ : Finset (Site R₂ R₂) → Config (Site R₂ R₂) n → Config (Site R₂ R₂) n → ℝ)
        (_ : Setup P d U₁ Δ₁ C CG c agr s) (same : Bool),
      IncrementsAgree d.τ P.k P.r same Δ₁ Δ₂ →
      EndpointMatches (terminalPassData d a₂ cut).stencil (terminalPassData d a₂ cut).stencil
        D true same (bondSel P hn3 d Δ₁ base Dsw) (bondSel P hn3 d Δ₂ base Dsw) := by
    intro R₁ R₂ _ _ hR₁ U₁ U₂ Δ₁ Δ₂ S₁ same hag e e' s1 hs1 _ m hm Q _
    exact bondSel_rulesAgree (n := n) S₁ base m (by omega) (by omega) hm hag Q
  refine ⟨bondSel P hn3 d Δ' base Dsw, hsel',
    hmatch R' R' hR' U' U' Δ' Δ' S' true hagree', ?_, ?_⟩
  · intro σ hσ e e' hpatch _
    obtain ⟨k1, k2, ε, k3, k4, k5⟩ := bondSel_symmetric S' base (Dsw := Dsw) hσ
      (e := e) (e' := e') hpatch hsymΔ
    exact ⟨k1, k2, ε, k3, k4, fun r => ⟨rfl, k5 r⟩⟩
  · intro R _ hR hRR U K hU hH hQ hMM hMM2
    have h100R : 100 * (P.r + 1) ≤ R := by omega
    have hrest' := hrest R
    rw [ePk] at hrest'
    obtain ⟨Δ, hΔ, hag, hag'⟩ := hrest' h100R hRR U hU hMM hMM2
    rw [← ePk] at hΔ hag hag'
    obtain ⟨S0, hsel⟩ := key R hR U K hU hH hQ Δ hΔ
    exact ⟨bondSel P hn3 d Δ base Dsw, hsel, hmatch R R hR U U Δ Δ S0 true hag,
      hmatch R R' hR U U' Δ Δ' S0 false hag'⟩

end SigmaModel
