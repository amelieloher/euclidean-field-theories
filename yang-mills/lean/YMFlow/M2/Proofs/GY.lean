module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Proofs.GY.Algebra

/-!
# x.gy (05:145-158): `|1/g_m - y_m| ≤ Cβ_m^{-2}` and `β_m/2 ≤ 1/g_m ≤ 2β_m` for `m ≤ M`

From x.sigma (`σ_m = v̄_{m,0}^{1/2}`, bounds of `v̄_{m,0}`, convergence of `c_m`, `c'_m`), x.fvariance
(`cgm_{*,m} = 1/var_m`, the law of s.hs) and the shared coefficients (e.covexp) with `q = 2`; the algebra
in `GY/Algebra`. The floor: `β_m ≥ β_**/4` for `m ≤ M` (the definition of `U_M` and (e.hM)).
-/

public section

open Filter

namespace YMFlow.M2.Proofs.GY

/-- A convergent real sequence is bounded. -/
private theorem abs_bound_of_tendsto {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (nhds l)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, |u m| ≤ B := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h)
  exact ⟨max B 0, le_max_right _ _, fun m =>
    (by simpa [Real.norm_eq_abs] using hB _ ⟨m, rfl⟩ : |u m| ≤ B).trans (le_max_left _ _)⟩

/-- The floor: if `U_M` is defined, `h_M/2 ≤ β_M ≤ 2h_M` and `β_** ≤ β_M`, then `β_**/4 ≤ β_m` for `m ≤ M`. -/
private theorem floor_le {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K) {M m : ℕ} {βss : ℝ}
    (hdef : F.Def M) (hhi : F.βs M ≤ 2 * hseq N K.b K.βstar F.n M) (hss : βss ≤ F.βs M)
    (hss0 : 0 ≤ βss) (hm : m ≤ M) : βss / 4 ≤ F.βs m := by
  rcases hm.lt_or_eq with hlt | rfl
  · have hk := (hdef.2 m hlt).1
    have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
    have hκ : 0 ≤ kappa N * Real.log K.b :=
      mul_nonneg (by unfold kappa; positivity) (Real.log_nonneg hb)
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm
    have hh : hseq N K.b K.βstar F.n M ≤ hseq N K.b K.βstar F.n m := by
      unfold hseq
      nlinarith
    linarith
  · linarith

/-- The bound of (e.covexp) with `q = 2`, written with `x = β⁻¹`. -/
private theorem cov_form {β var Cc : ℝ} {vbar : ℕ → ℕ → ℝ} {m : ℕ}
    (h : |β ^ 2 * var - ∑ i ∈ Finset.range (2 + 1), vbar m i * β ^ (-(i : ℤ))| ≤
      Cc * β ^ (-((2 : ℕ) + 1 : ℤ))) :
    |β ^ 2 * var - (vbar m 0 + vbar m 1 * β⁻¹ + vbar m 2 * β⁻¹ ^ 2)| ≤ Cc * β⁻¹ ^ 3 := by
  have e1 : ∑ i ∈ Finset.range (2 + 1), vbar m i * β ^ (-(i : ℤ)) =
      vbar m 0 + vbar m 1 * β⁻¹ + vbar m 2 * β⁻¹ ^ 2 := by
    simp [Finset.sum_range_succ, zpow_neg, inv_pow]
  have e2 : β ^ (-((2 : ℕ) + 1 : ℤ)) = β⁻¹ ^ 3 := by
    rw [show (-((2 : ℕ) + 1 : ℤ)) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
  rwa [e1, e2] at h

/-- **x.gy** (05:145-158). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.CovExp.Stmt N ε K) → (_root_.YMFlow.M2.Sigma.Stmt N ε K) →
    (_root_.YMFlow.M2.YFlow.Stmt N ε K) → (_root_.YMFlow.M2.FVariance.Stmt N ε K) →
    _root_.YMFlow.M2.GY.Stmt N ε K := by
  intro N ε K _ hS _ hFV θ hθ q Fd hq vbar hsh Cx hCx
  obtain ⟨⟨v₀, V₀, hv₀, hvb⟩, hsig, hconv, -⟩ := hS θ hθ q Fd hq vbar hsh
  obtain ⟨-, -, ⟨cl, hcl⟩, ⟨cl', hcl'⟩⟩ := hconv
  obtain ⟨Bc, -, hBc⟩ := abs_bound_of_tendsto hcl
  obtain ⟨Bc', hBc'0, hBc'⟩ := abs_bound_of_tendsto hcl'
  obtain ⟨l1, hl1⟩ := hsh.2.2.1 1 (by norm_num)
  obtain ⟨l2, hl2⟩ := hsh.2.2.1 2 le_rfl
  obtain ⟨A1, -, hA1⟩ := abs_bound_of_tendsto hl1
  obtain ⟨A2, -, hA2⟩ := abs_bound_of_tendsto hl2
  obtain ⟨Cc, hCc⟩ := hsh.2.2.2 Cx hCx
  obtain ⟨Cf, β₁f, hFv⟩ := hFV.2 θ hθ Cx hCx
  set Λ : ℝ := 1 + (A1 + A2 + |Cc|) / v₀ with hΛ
  set C : ℝ := 128 * Λ ^ 3 + 6 * Λ ^ 2 + 4 * Λ * Bc' with hC
  set βn : ℝ := 8 * Λ + 2 * (C + (Bc + Λ) + (Bc' + 2 * Λ ^ 2)) with hβn
  refine ⟨C, max β₁f (4 * max βn 1), ?_⟩
  intro βss hβss δ j βbar hex β hβ M hM F hF m hmM
  have hβss1 : β₁f ≤ βss := (le_max_left _ _).trans hβss
  have hβss2 : 4 * max βn 1 ≤ βss := (le_max_right _ _).trans hβss
  obtain ⟨hm, hHS, -, -, hvar, hcgm, -⟩ := hFv βss hβss1 δ j βbar hex β hβ M hM F hF m hmM
  obtain ⟨hMd, -⟩ := hFv βss hβss1 δ j βbar hex β hβ M hM F hF M le_rfl
  obtain ⟨-, -, hhi, hss, -⟩ := hex.2.2 β hβ M hM F hF
  have hfl : βss / 4 ≤ F.βs m :=
    floor_le F hMd hhi hss (by linarith [le_max_right βn 1]) hmM
  have hβm : βn ≤ F.βs m := by linarith [le_max_left βn 1]
  have hβm0 : 0 < F.βs m := by linarith [le_max_right βn 1]
  obtain ⟨_, -, hcov⟩ := hCc βss δ j βbar hex β hβ M hM F hF m hmM
  have hcov' := cov_form hcov
  have hv0 := (hvb m).1
  have hv0p : 0 < vbar m 0 := hv₀.trans_le hv0
  have hcgm' : (F.cgmStar m hm).toReal = (covM F m hm plaqRhoZ plaqRhoZ)⁻¹ := by
    rw [hcgm, ENNReal.toReal_ofReal (inv_nonneg.mpr hvar.le)]
  obtain ⟨h1, h2, h3⟩ := level (s := sSeq N K.b Fd.a m) (s' := sSeq'Th N K.b θ Fd.a m)
    hv₀ hv0 hvar hβm0 (hA1 m) (hA2 m) (hBc m) (hBc' m) rfl rfl hcov' hΛ hC hβm
  refine ⟨hm, ⟨hHS, by rw [hsig m]; exact Real.sqrt_pos.mpr hv0p, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hcgm]; exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hvar)
  · rw [hcgm]; exact ENNReal.ofReal_lt_top
  · unfold Flow.gInv Flow.ySeqTh
    rw [hsig m, hcgm', zpow_neg, zpow_ofNat, ← inv_pow]
    exact h1
  · unfold Flow.gInv
    rw [hsig m, hcgm']
    exact h2
  · unfold Flow.gInv
    rw [hsig m, hcgm']
    exact h3

end YMFlow.M2.Proofs.GY
