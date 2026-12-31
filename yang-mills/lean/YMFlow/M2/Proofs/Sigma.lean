module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Proofs.Sigma.Quad
public import YMFlow.M2.Proofs.Sigma.Gamma
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.XM2

/-!
# x.sigma (05:115-134)

For a flow with `q ≥ 2` and the shared coefficients `v̄` of the plaquette: `v̄_{m,0} = ½ dim(Lie) γ_m(0)²`
(`Sigma/Quad.lean`), `c/4096 ≤ γ_m(0) ≤ C` (`Sigma/Gamma.lean`, from l.km(i)), hence the bounds on `v̄_{m,0}`
and `σ_m = v̄_{m,0}^{1/2}`; the rates of `a_{m,1}` (p.coefficients) and `a_{m,2}` (the limits of the flow and
the two-loop number θ); the convergence of `σ_m`, `c_m`, `c'_m`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Sigma

open YMFlow Filter Topology

variable {N : ℕ} {ε : ℝ}

/-- Partial sums of an exponentially decaying sequence converge. -/
private theorem tendsto_neg_partial {g : ℕ → ℝ} {r C : ℝ} (hr : 0 < r)
    (hg : ∀ m : ℕ, |g m| ≤ C * Real.exp (-(r * m))) :
    ∃ s : ℝ, Tendsto (fun m => -∑ i ∈ Finset.range m, g i) atTop (𝓝 s) := by
  have hgeo : Summable fun i : ℕ => C * Real.exp (-r) ^ i :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left C
  have hs : Summable g := Summable.of_norm_bounded hgeo fun i => by
    rw [Real.norm_eq_abs, ← Real.exp_nat_mul]
    convert hg i using 3
    ring
  exact ⟨-∑' i, g i, hs.hasSum.tendsto_sum_nat.neg⟩

/-- `dim(Lie) = N² - 1 ≥ 3`. -/
private theorem finrank_eq (K : Construction N ε) :
    (Module.finrank ℝ (Lie N) : ℝ) = (N : ℝ) ^ 2 - 1 ∧ 3 ≤ (Module.finrank ℝ (Lie N) : ℝ) := by
  have h2 := K.two_le_N
  have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [YMFlow.Lib.SUChart.finrank_lie, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have : (2 : ℝ) ≤ N := by exact_mod_cast h2
  exact ⟨rfl, by nlinarith⟩

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.CovExp.Stmt N ε K) → (_root_.YMFlow.M2.Perturbative.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Coefficients1.Stmt N ε K) →
    _root_.YMFlow.M2.Sigma.Stmt N ε K := by
  intro N ε K _ _ hKm hCo θ hθ q Fd hq vbar hv
  obtain ⟨⟨hdom, -⟩, hv0, hlim, -⟩ := hv
  obtain ⟨-, -, c, ν, C, hc, -, -, hC, hmn, -⟩ := hKm
  have hg : ∀ m, c / 4096 ≤ gammaM K.params m 0 ∧ gammaM K.params m 0 ≤ C := fun m =>
    gamma_bounds hc hC (hmn m 0).1
  obtain ⟨hd, hd3⟩ := finrank_eq K
  set d : ℝ := (Module.finrank ℝ (Lie N) : ℝ) with hdd
  have hvq : ∀ m, vbar m 0 = d / 2 * gammaM K.params m 0 ^ 2 := fun m => by
    rw [hv0 m, quadCov_plaq]
  have hc0 : 0 < c / 4096 := by positivity
  have hv₀ : 0 < d / 2 * (c / 4096) ^ 2 := by positivity
  have hbd : ∀ m, d / 2 * (c / 4096) ^ 2 ≤ vbar m 0 ∧ vbar m 0 ≤ d / 2 * C ^ 2 := fun m => by
    rw [hvq m]
    have h1 : (c / 4096) ^ 2 ≤ gammaM K.params m 0 ^ 2 := pow_le_pow_left₀ hc0.le (hg m).1 2
    have h2 : gammaM K.params m 0 ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (hc0.le.trans (hg m).1) (hg m).2 2
    have hd2 : 0 ≤ d / 2 := by linarith
    exact ⟨mul_le_mul_of_nonneg_left h1 hd2, mul_le_mul_of_nonneg_left h2 hd2⟩
  have hsig : ∀ m, K.sigma m = Real.sqrt (vbar m 0) := fun m => by
    unfold Construction.sigma Construction.sigmaSq
    rw [hvq m, hd]
  obtain ⟨L0, hL0⟩ := hlim 0 (by norm_num)
  obtain ⟨L1, hL1⟩ := hlim 1 (by norm_num)
  obtain ⟨L2, hL2⟩ := hlim 2 le_rfl
  have hL0p : 0 < L0 := lt_of_lt_of_le hv₀ (ge_of_tendsto' hL0 fun m => (hbd m).1)
  obtain ⟨-, ⟨r1, C1, hr1, h1⟩, -, ⟨s, hs⟩⟩ := hCo q (by omega) Fd
  obtain ⟨r2, C2, hr2, h2⟩ := YMFlow.Lib.Misc.two_exp hθ Fd hq
  obtain ⟨s', hs'⟩ := tendsto_neg_partial hr2 h2
  refine ⟨⟨_, _, hv₀, hbd⟩, hsig, ⟨hdom, ⟨Real.sqrt L0, ?_⟩, ⟨s + L1 / (2 * L0), ?_⟩,
    ⟨s' - 3 * L1 ^ 2 / (8 * L0 ^ 2) + L2 / (2 * L0), ?_⟩⟩, ?_⟩
  · rw [show K.sigma = fun m => Real.sqrt (vbar m 0) from funext hsig]
    exact hL0.sqrt
  · unfold normalisingC
    exact hs.add (hL1.div (hL0.const_mul 2) (by positivity))
  · unfold normalisingC'Th sSeq'Th
    exact (hs'.sub (((hL1.pow 2).const_mul 3).div ((hL0.pow 2).const_mul 8) (by positivity))).add
      (hL2.div (hL0.const_mul 2) (by positivity))
  · refine ⟨min r1 r2, |C1| + |C2|, lt_min hr1 hr2, fun m => ⟨?_, ?_⟩⟩
    · exact YMFlow.Lib.Misc.bound_mono (h1 m) ((le_abs_self _).trans (by simp))
        (min_le_left _ _) m.cast_nonneg (by positivity)
    · exact YMFlow.Lib.Misc.bound_mono (h2 m) ((le_abs_self _).trans (by simp))
        (min_le_right _ _) m.cast_nonneg (by positivity)

end YMFlow.M2.Proofs.Sigma
