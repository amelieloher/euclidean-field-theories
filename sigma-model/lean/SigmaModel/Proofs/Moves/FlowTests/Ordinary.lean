module

public import SigmaModel.Proofs.Moves.FlowTests.Path
public import SigmaModel.Proofs.Moves.FlowTests.Forms
public import SigmaModel.Proofs.Moves.PenaltyJets.Regularity

/-!
# The ordinary flow (CompactRegularFlowTests)

P2:L1586–1598, L1640. A logarithmic cutoff around an end of a selecting bond, the strict tests
at a running field, and the path estimates from the weak tests at any field of the chart.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set MeasureTheory

namespace SigmaModel.CompactRegularFlowTests

/-- The trace bound of the penalized energy for one choice of the tests, P2:L1585. -/
@[expose] def TraceBound (n : ℕ) (C c cstar Cstar csp : ℝ) (d : Tests) (a D : ℝ) : Prop :=
  ∀ (R : ℕ) [NeZero R], 3 ≤ R →
  ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
    IsRegularEnergy d.τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
  ∀ q ∈ chart (d.τ / 8), ∀ η : Site R R → ℝ, (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
    flowTrace η (spinEnergy d U) q ≤ -a * cutoffPower η q + D * dirichlet η

/-- Below the running bound both ends of a selecting bond see a negative trace. -/
private theorem ordinary_trace {n R : ℕ} [NeZero R] {r : ℕ} (hr : 2 ≤ r) (hR : 2 * r + 3 ≤ R)
    (q : Config (Site R R) n) (e : Bond R) {δ a D : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hD : 0 < D)
    (hlog : 128 * D / (a * δ ^ 2) ≤ Real.log r) (hc : δ ≤ chord q e) (y : Site R R)
    (hy : y = e.1 ∨ y = e.tip) :
    -a * cutoffPower (logMoveCutoff y r) q + D * dirichlet (logMoveCutoff y r) ≤
      -(a * δ ^ 2 / 2) := by
  obtain ⟨hη, hη1, -⟩ := MoveSpinTrace.log_cutoff_bounds y r hr
  have hself : siteMaxDist y y = 0 := by simp [siteMaxDist]
  have hends : siteMaxDist e.1 y ≤ 1 ∧ siteMaxDist e.tip y ≤ 1 := by
    obtain ⟨h1, h2⟩ := JoinCutoff.radius_step y e.1 e.2
    simp only [JoinCutoff.radius_eq_maxDist] at h1 h2
    change siteMaxDist e.tip y ≤ siteMaxDist e.1 y + 1 at h1
    change siteMaxDist e.1 y ≤ siteMaxDist e.tip y + 1 at h2
    rcases hy with h | h <;> rw [h] at h1 h2 hself ⊢ <;> omega
  have hcut : δ ^ 2 ≤ cutoffPower (logMoveCutoff y r) q := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun e : Bond R => logMoveCutoff y r e.1 * logMoveCutoff y r e.tip * chord q e ^ 2)
      (fun e _ => mul_nonneg (mul_nonneg (hη e.1).1 (hη e.tip).1) (sq_nonneg _))
      (Finset.mem_univ e)
    rw [hη1 _ hends.1, hη1 _ hends.2, one_mul, one_mul] at h
    exact (pow_le_pow_left₀ hδ.le hc 2).trans h
  have hdir := MoveSpinTrace.log_dirichlet_le y hr (Or.inr hR)
  have hL : 0 < 128 * D / (a * δ ^ 2) := by positivity
  have hsmall : D * (64 / Real.log r) ≤ a * δ ^ 2 / 2 := by
    have hl : 0 < Real.log r := hL.trans_le hlog
    rw [← mul_div_assoc, div_le_iff₀ hl]
    have h := (div_le_iff₀ (by positivity : 0 < a * δ ^ 2)).mp hlog
    linarith
  have h1 := mul_le_mul_of_nonneg_left hcut ha.le
  have h2 := mul_le_mul_of_nonneg_left hdir hD.le
  linarith

private theorem log_abs_le {R : ℕ} (y : Site R R) {k : ℕ} (hk : 2 ≤ k) [NeZero R]
    (x : Site R R) : |logMoveCutoff y k x| ≤ 1 := by
  obtain ⟨hη, -, -⟩ := MoveSpinTrace.log_cutoff_bounds y k hk
  rw [abs_of_nonneg (hη x).1]
  exact (hη x).2

/-- The first three derivatives of the penalized energy along one ordinary flow. -/
private theorem ordinary_path {n R : ℕ} [NeZero R] {C c CV : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hCV : 0 ≤ CV) {d : Tests} (hτ : 0 < d.τ) {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy d.τ C c U)
    (hV : IsRegularEnergy d.τ CV 1 (d.V : Config (Site R R) n → ℝ)) {k : ℕ} (hk : 2 ≤ k)
    (q : Config (Site R R) n) (y : Site R R) (hq : q ∈ chart d.τ)
    (hS : ∀ e : Bond R, e.1 ∈ ball y k ∨ e.tip ∈ ball y k → chord q e ≤ d.τ / 8)
    (z : Sph n) :
    let M := jetBound ((2 * k + 1) ^ 2) C + jetBound ((2 * k + 1) ^ 2) CV
    ∃ f1 f2 f3 : ℝ → ℝ, ∀ t ∈ times d.τ,
      HasDerivAt (fun t => spinEnergy d U (flowConfig (logMoveCutoff y k) z q t)) (f1 t) t ∧
      HasDerivAt f1 (f2 t) t ∧ HasDerivAt f2 (f3 t) t ∧ |f2 t| ≤ M ∧ |f3 t| ≤ M := by
  intro M
  have h0 := (MoveSpinTrace.log_cutoff_bounds y k hk).2.2
  have hη1 := log_abs_le y hk
  obtain ⟨u1, u2, u3, hu⟩ := energy_flow_jets hU hC hc hτ (ball y k)
    (logMoveCutoff y k) hη1 h0 z q hq hS
  obtain ⟨v1, v2, v3, hv⟩ := energy_flow_jets hV hCV zero_le_one hτ (ball y k)
    (logMoveCutoff y k) hη1 h0 z q hq hS
  have hcard : (ball y k).card ≤ (2 * k + 1) ^ 2 := card_ball_le_sq y k
  have mono (C' : ℝ) (hC' : 0 ≤ C') :
      jetBound (ball y k).card C' ≤ jetBound ((2 * k + 1) ^ 2) C' := by
    unfold jetBound
    gcongr
  refine ⟨fun t => u1 t + v1 t, fun t => u2 t + v2 t, fun t => u3 t + v3 t, fun t ht => ?_⟩
  obtain ⟨a0, a1, a2, -, a4, a5⟩ := hu t ht
  obtain ⟨b0, b1, b2, -, b4, b5⟩ := hv t ht
  exact ⟨a0.add b0, a1.add b1, a2.add b2,
    (abs_add_le _ _).trans (add_le_add (a4.trans (mono C hC)) (b4.trans (mono CV hCV))),
    (abs_add_le _ _).trans (add_le_add (a5.trans (mono C hC)) (b5.trans (mono CV hCV)))⟩

/-- The bond sizes of the logarithmic cutoff. -/
private theorem ordinary_size {n R : ℕ} [NeZero R] {k : ℕ} (hk : 2 ≤ k)
    (hR : 2 * (k + 1) + 1 ≤ R) (q : Config (Site R R) n) (y : Site R R)
    (hq : ∀ e : Bond R, chord q e ≤ 1) :
    totalSize (logMoveCutoff y k) q ≤ 24 * (2 * (k + 1) + 1 : ℝ) ^ 2 := by
  obtain ⟨hη, -, h0⟩ := MoveSpinTrace.log_cutoff_bounds y k hk
  have hslope (e : Bond R) : |logMoveCutoff y k e.1 - logMoveCutoff y k e.tip| ≤ 1 := by
    have h1 := hη e.1
    have h2 := hη e.tip
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := sum_size_le h0 q zero_le_one hslope hR
  have hsq : squarePower q y (k + 1) ≤ 2 * (2 * (k + 1) + 1 : ℝ) ^ 2 := by
    unfold squarePower
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans ?_
    · exact Real.rpow_le_one (chord_nonneg' q e) (hq e) (by norm_num [p])
    · rw [nsmul_eq_mul, mul_one]
      exact_mod_cast square_bonds_card (r := k + 1) y hR
  rw [Real.one_rpow, mul_one] at h
  unfold totalSize
  linarith

/-- The constants of the ordinary flow and what they give, for one choice of the tests. -/
theorem ordinary_tests {n : ℕ} (hn : 4 ≤ n) {C c cstar Cstar csp : ℝ} (hC : 0 < C)
    (hc : 0 < c) (d : Tests) (hd : d.Valid) {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (htrace : TraceBound n C c cstar Cstar csp d a D) :
    ∃ (r : ℕ) (t₀ h₀ m : ℝ), 2 ≤ r ∧ 0 < t₀ ∧ t₀ ≤ 1 / 8 ∧ 0 < h₀ ∧ 0 < m ∧
    ∀ (R : ℕ) [NeZero R], 100 * (r + 1) ≤ R →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy d.τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
    (∀ q : Config (Site R R) n, q ∈ chart (d.τ / 8) → ∀ e : Bond R, d.δ ≤ chord q e →
      ∀ y, y = e.1 ∨ y = e.tip →
      let good : Set (Sph n) := {z |
        flowFirst (logMoveCutoff y r) (spinEnergy d U) q z ≤ 0 ∧
        flowSecond (logMoveCutoff y r) (spinEnergy d U) q z ≤ -4 * h₀}
      MeasurableSet good ∧ ENNReal.ofReal m ≤ sphUnif n good) ∧
    ∀ q ∈ chart (n := n) d.τ, ∀ y : Site R R,
      (∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord q e ≤ d.τ / 8) →
      ∀ z : Sph n, flowSecond (logMoveCutoff y r) (spinEnergy d U) q z ≤ -2 * h₀ →
      ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath (logMoveCutoff y r) z q Q →
        (∀ t, 0 ≤ t → t ≤ 1 →
          spinEnergy d U (Q (t₀ * t)) - spinEnergy d U q ≤
            flowFirst (logMoveCutoff y r) (spinEnergy d U) q z * (t₀ * t) -
              h₀ / 2 * (t₀ * t) ^ 2 ∧
          (∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
          ∑ e : Bond R, |chord (Q (t₀ * t)) e ^ p - chord q e ^ p| ≤ d.T / 8) ∧
        ∀ x ∉ ball y r, Q t₀ x = q x := by
  have hd' := hd
  obtain ⟨-, -, -, -, hτ, hτ1, -, hT, -, -, -, -, -, hδ, -⟩ := hd'
  obtain ⟨CV, hCV, hV⟩ := CompactPenaltyRegularity.proof n (by omega) d hd 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (Real.exp (128 * D / (a * d.δ ^ 2))))
  have hk2 : 2 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk : (2 : ℝ) ≤ k)
  have hlog : 128 * D / (a * d.δ ^ 2) ≤ Real.log k := by
    rw [← Real.log_exp (128 * D / (a * d.δ ^ 2))]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hk)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set h₀ := a * d.δ ^ 2 / (10 * n) with hh₀
  have hh : 0 < h₀ := by positivity
  set M := jetBound ((2 * k + 1) ^ 2) C + jetBound ((2 * k + 1) ^ 2) CV with hM
  have hMpos : 0 < M := by
    unfold M jetBound
    positivity
  set V := bondConst * (24 * (2 * (k + 1) + 1 : ℝ) ^ 2) with hVdef
  have hVpos : 0 < V := by
    have := bondConst_pos
    positivity
  set t₀ := min (1 / 8) (min (d.τ / 128) (min (h₀ / M) (d.T / (8 * V)))) with ht₀def
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith)
    (lt_min (div_pos hh hMpos) (div_pos hT (by positivity))))
  have ht8 : t₀ ≤ 1 / 8 := min_le_left _ _
  have htτ : t₀ ≤ d.τ / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have htM : t₀ ≤ h₀ / M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htV : t₀ ≤ d.T / (8 * V) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m, hm, hcap⟩ := flow_caps n (by omega) (M / 1) h₀ (by positivity) hh
  refine ⟨k, t₀, h₀, m, hk2, ht₀, ht8, hh, hm, ?_⟩
  intro R _ hR U K hU hK hquad
  have hR3 : 3 ≤ R := by omega
  have hVreg := (hV R hR3).1
  have cut (y : Site R R) := MoveSpinTrace.log_cutoff_bounds y k hk2
  -- derivatives of the energy along the paths
  have path (q : Config (Site R R) n) (y : Site R R) (hq : q ∈ chart d.τ)
      (hS : ∀ e : Bond R, e.1 ∈ ball y k ∨ e.tip ∈ ball y k → chord q e ≤ d.τ / 8)
      (z : Sph n) : ∃ f1 f2 f3 : ℝ → ℝ, ∀ t ∈ times d.τ,
        HasDerivAt (fun t => spinEnergy d U (flowConfig (logMoveCutoff y k) z q t)) (f1 t) t ∧
        HasDerivAt f1 (f2 t) t ∧ HasDerivAt f2 (f3 t) t ∧ |f2 t| ≤ M ∧ |f3 t| ≤ M :=
    ordinary_path hC.le hc.le hCV.le hτ hU hVreg hk2 q y hq hS z
  have h0mem : (0 : ℝ) ∈ times d.τ := ⟨by linarith, by linarith⟩
  have htimes : Icc 0 t₀ ⊆ times d.τ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, ?_⟩
  · intro q hq e he y hy good
    have hqτ : q ∈ chart d.τ := fun e => (hq e).trans_le (by linarith)
    have htr := (htrace R hR3 U K hU hK hquad q hq (logMoveCutoff y k) (cut y).1).trans
      (ordinary_trace hk2 (by omega) q e hδ ha hD hlog he y hy)
    have hsm : ContDiffAt ℝ 2 (normalizedExtension (spinEnergy d U))
        (fun x => (q x : Amb n)) := by
      have h := smooth_sum (smooth_energy hU hqτ) (smooth_energy hVreg hqτ) 1
      simp only [one_mul] at h
      exact h
    have hb (z : Sph n) : |flowSecond (logMoveCutoff y k) (spinEnergy d U) q z| ≤ M / 1 * 1 := by
      obtain ⟨f1, f2, f3, hf⟩ := path q y hqτ (fun e _ => (hq e).le) z
      have h := (flow_first_second (B := spinEnergy d U) isOpen_Ioo h0mem
        (fun t ht => (hf t ht).1) (fun t ht => (hf t ht).2.1)).2
      rw [h, div_one, mul_one]
      exact (hf 0 h0mem).2.2.2.1
    have htr' : flowTrace (logMoveCutoff y k) (spinEnergy d U) q ≤ -5 * n * (h₀ * 1) := by
      refine htr.trans_eq ?_
      rw [hh₀]
      field_simp
      ring
    have h := hcap _ (spinEnergy d U) (logMoveCutoff y k) q 1 one_pos hsm hb htr'
    simp only [mul_one] at h
    exact h
  · intro q hq y hS z hz Q hQ
    obtain ⟨f1, f2, f3, hf⟩ := path q y hq hS z
    have h12 := flow_first_second (B := spinEnergy d U) isOpen_Ioo h0mem
      (fun t ht => (hf t ht).1) (fun t ht => (hf t ht).2.1)
    have h2 (s : ℝ) (hs : s ∈ Icc 0 t₀) : f2 s ≤ -h₀ := by
      have hlip := lip_of_deriv (fun u hu => (hf u (htimes hu)).2.2.1)
        (fun u hu => (hf u (htimes hu)).2.2.2.2) hs
      have hMs : M * s ≤ h₀ := by
        have := (le_div_iff₀ hMpos).mp (hs.2.trans htM)
        linarith
      rw [h12.2] at hz
      linarith [(abs_le.mp hlip).2]
    refine ⟨fun t ht ht1 => ?_, fun x hx => ?_⟩
    · have hs : t₀ * t ∈ Icc 0 t₀ :=
        ⟨mul_nonneg ht₀.le ht, mul_le_of_le_one_right ht₀.le ht1⟩
      have hs8 : t₀ * t ∈ Icc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.trans ht8⟩
      have hη1 := log_abs_le y hk2
      rw [path_eq_flowConfig hQ]
      refine ⟨?_, fun x => ?_, ?_⟩
      · have h := taylor_upper isOpen_Ioo htimes (fun u hu => (hf u hu).1)
          (fun u hu => (hf u hu).2.1) h2 hs
        have h0 : spinEnergy d U (flowConfig (logMoveCutoff y k) z q 0) = spinEnergy d U q := by
          congr 1
          funext x
          exact Subtype.ext (projectedFlow_zero _ _ _)
        rw [h0, ← h12.1] at h
        exact h.trans_eq (by ring)
      · refine (flowConfig_dist _ hη1 z q _ x).trans ?_
        rw [abs_of_nonneg hs.1]
        linarith [hs.2]
      · refine (total_change _ z q (cut y).1 hs8).trans ?_
        have hsize := ordinary_size hk2 (by omega) q y fun e => (hq e).le.trans hτ1.le
        have h1 : bondConst * totalSize (logMoveCutoff y k) q ≤ V :=
          mul_le_mul_of_nonneg_left hsize bondConst_pos.le
        have h2 : V * t₀ ≤ d.T / 8 := by
          have h := (le_div_iff₀ (by positivity : 0 < 8 * V)).mp htV
          linarith
        exact (mul_le_mul h1 hs.2 hs.1 hVpos.le).trans h2
    · rw [path_eq_flowConfig hQ]
      exact flowConfig_still _ z q _ ((cut y).2.2 x hx)

end SigmaModel.CompactRegularFlowTests
