module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.XiCov.Quad
public import YMFlow.Lib.SUChart.SUChart01

/-!
# t.xi.cov, helper: Step 1, the lower bound (e.lowercorr) (05:230-239)

`v̄_{m,0} = quadCov m F_0 F_R = d/2 · γ_m(R)²` with `γ_m(R) ≥ 1/(4π²R⁴)` by the cone bound of l.maxwell;
(e.covexp) with `q = 0` for `(F_0, F_R)` and `(F_0, F_0)`; the floor `β₁` absorbs the errors; the absolute
floor `a` comes from `β_M ≤ 2h_M < 2(κ log(1/δ) + 2κ log b)` (ExitAtTh).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.XiCov

open YMFlow YMFlow.Lib.OneStep MeasureTheory Filter

variable {N : ℕ} {ε : ℝ}

/-- The smooth gauge invariant local function `ρ(U(p + je₄))` of the links of `plaqJ j`. -/
private theorem plaq_local (j : ℕ) :
    DependsOn (plaqFn (N := N) j) (↑(linkOf (plaqJ j)) : Set (Link ℤ)) ∧
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (plaqFn (N := N) j) (linkOf (plaqJ j)) ∧ GaugeInv (plaqFn (N := N) j) :=
  ⟨dependsOn_wilsonCoverTerm _, isCk_wil _, gauge_wilsonCoverTerm _⟩

/-- The cone bound of l.maxwell at `x = R e₄`: `γ_m(R) ≥ 1/(4π²R⁴)` for `R ≥ R_*`. -/
private theorem gamma_lower {K : Construction N ε} (hC : M2.MaxwellCone.Cone N ε K) :
    ∃ Rs : ℝ, 0 < Rs ∧ ∀ (R : ℕ), Rs ≤ R → ∀ m : ℕ,
      1 / (4 * Real.pi ^ 2 * (R : ℝ) ^ 4) ≤
        curlCov (covKernel (Kseq K.params m).transInv) (plaqJ 0) (plaqJ R) := by
  obtain ⟨εs, Rs, hεs, -, hRs, hcone⟩ := hC
  refine ⟨Rs, hRs, fun R hR m => ?_⟩
  have hx := hcone m R hR 0 ((R : ℤ) • unit (3 : Dir)) (fun i hi => ?_) ?_
  · have e0 : plaqJ 0 = ((0 : Pt ℤ), plane12) := by simp [plaqJ]
    have eR : plaqJ R = ((0 : Pt ℤ) + (R : ℤ) • unit (3 : Dir), plane12) := by simp [plaqJ]
    rw [e0, eR]
    exact hx
  · have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    simp [unit, hi]
    positivity
  · have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    simp [unit]
    positivity

/-- `dim Lie(SU(N)) > 0`. -/
private theorem finrank_pos' (K : Construction N ε) : (0 : ℝ) < (Module.finrank ℝ (Lie N) : ℝ) := by
  have h2 := K.two_le_N
  rw [YMFlow.Lib.SUChart.finrank_lie]
  have : 4 ≤ N ^ 2 := by nlinarith
  exact_mod_cast (by omega : 0 < N ^ 2 - 1)

/-- **The leading coefficient**: `v̄_{m,0} = quadCov m F_0 F_R ≥ v > 0`, uniformly in `m`. -/
theorem quadCov_lower {K : Construction N ε}
    (hH : ∀ m k, ((Kseq K.params m).transInv k).IsHermitian) (hC : M2.MaxwellCone.Cone N ε K) :
    ∃ Rs : ℝ, 0 < Rs ∧ ∀ (R : ℕ), Rs ≤ R → ∃ v : ℝ, 0 < v ∧ ∀ m : ℕ,
      v ≤ K.quadCov m (plaqFn 0) (plaqFn R) (linkOf (plaqJ 0)) (linkOf (plaqJ R)) := by
  obtain ⟨Rs, hRs, hg⟩ := gamma_lower hC
  refine ⟨Rs, hRs, fun R hR => ?_⟩
  have hRpos : (0 : ℝ) < R := hRs.trans_le hR
  set g : ℝ := 1 / (4 * Real.pi ^ 2 * (R : ℝ) ^ 4) with hgdef
  have hg0 : 0 < g := by rw [hgdef]; positivity
  have hd := finrank_pos' K
  refine ⟨(Module.finrank ℝ (Lie N) : ℝ) / 2 * g ^ 2, by positivity, fun m => ?_⟩
  have hsym := curlCov_symm (covKernel_symm_of_herm (hH m)) (plaqJ 0) (plaqJ R)
  rw [plaqFn_eq_wil, plaqFn_eq_wil, quadCov_wil, hsym, mul_assoc, ← sq]
  have h1 := hg R hR m
  have h2 : g ^ 2 ≤ curlCov (covKernel (Kseq K.params m).transInv) (plaqJ 0) (plaqJ R) ^ 2 :=
    pow_le_pow_left₀ hg0.le h1 2
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- A convergent real sequence is bounded above. -/
private theorem bdd_of_tendsto {u : ℕ → ℝ} {l : ℝ} (hu : Tendsto u atTop (nhds l)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ m, u m ≤ V := by
  obtain ⟨V, hV⟩ := (Metric.isBounded_range_of_tendsto u hu).bddAbove
  exact ⟨|V|, abs_nonneg V, fun m => (hV (Set.mem_range_self m)).trans (le_abs_self V)⟩

/-- The bound (e.covexp) with `q = 0` in the form used: `|β² cov - v̄₀| ≤ C β⁻¹`. -/
private theorem covBound_zero {K : Construction N ε} {θ δ : ℝ} {j : ℕ} {βbar : ℝ}
    {F F' : Field ℤ (SU N) → ℝ} {vbar : ℕ → ℕ → ℝ} {C : ℝ}
    (h : K.CovBoundTh θ δ j βbar F F' 0 vbar C) {β : ℝ} (hβ : βbar ≤ β) {M : ℕ}
    (hM : K.IsExitLevelTh θ δ β M) {Fl : Flow K} (hF : Fl.IsExitFlowTh θ j β M) :
    ∃ hm : Fl.Def M, |Fl.βs M ^ 2 * covM Fl M hm F F' - vbar M 0| ≤ C * (Fl.βs M)⁻¹ := by
  obtain ⟨hm, -, hb⟩ := h β hβ M hM Fl hF M le_rfl
  refine ⟨hm, ?_⟩
  simpa using hb

/-- The real inequalities of Step 1: with `x = β_M`, `y = cov_M[F_0,F_R]`, `w = var_M[F_0]`. -/
private theorem step1_num {x y w u u' v V C C' c : ℝ} (hx1 : 1 ≤ x) (hv : 0 < v)
    (hxC : 2 * |C| / v ≤ x) (hy : |x ^ 2 * y - u| ≤ C * x⁻¹) (hu : v ≤ u)
    (hw : |x ^ 2 * w - u'| ≤ C' * x⁻¹) (hu' : u' ≤ V) (hV : 0 ≤ V) (hc0 : 0 ≤ c)
    (hc1 : c ≤ v / 2) (hc2 : c ≤ v / 2 / (V + |C'| + 1)) :
    c * w ≤ y ∧ c * (x ^ 2)⁻¹ ≤ y := by
  have hx : 0 < x := lt_of_lt_of_le one_pos hx1
  have hx2 : 0 < x ^ 2 := by positivity
  have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
  have e1 : C * x⁻¹ ≤ v / 2 := by
    have h1 : C * x⁻¹ ≤ |C| * x⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : |C| * x⁻¹ ≤ v / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx]
      rw [div_le_iff₀ hv] at hxC
      linarith
    linarith
  have e2 : C' * x⁻¹ ≤ |C'| := by
    have h1 : C' * x⁻¹ ≤ |C'| * x⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)
    have h2 : |C'| * x⁻¹ ≤ |C'| := mul_le_of_le_one_right (abs_nonneg C') hinv
    linarith
  have hy2 : v / 2 ≤ x ^ 2 * y := by
    have := (abs_le.1 hy).1
    linarith
  have hw2 : x ^ 2 * w ≤ V + |C'| := by
    have := (abs_le.1 hw).2
    linarith
  have hA : 0 < V + |C'| + 1 := by positivity
  have hc3 : c * (V + |C'| + 1) ≤ v / 2 := by rwa [le_div_iff₀ hA] at hc2
  constructor
  · refine le_of_mul_le_mul_left ?_ hx2
    calc x ^ 2 * (c * w) = c * (x ^ 2 * w) := by ring
      _ ≤ c * (V + |C'|) := mul_le_mul_of_nonneg_left hw2 hc0
      _ ≤ c * (V + |C'| + 1) := mul_le_mul_of_nonneg_left (by linarith) hc0
      _ ≤ x ^ 2 * y := by linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ hx2]
    linarith

/-- The absolute floor: `β_M < 2 max(H, 1)` gives `c β_M^{-2} ≥ c/(4 max(H,1)²)`. -/
private theorem floor_num {x c H : ℝ} (hx : 0 < x) (hxH : x < 2 * H) (hc : 0 ≤ c) :
    c / (4 * max H 1 ^ 2) ≤ c * (x ^ 2)⁻¹ := by
  have hm : x ≤ 2 * max H 1 := hxH.le.trans (by linarith [le_max_left H 1])
  have hm1 : 0 < max H 1 := lt_of_lt_of_le one_pos (le_max_right H 1)
  have h2 : x ^ 2 ≤ 4 * max H 1 ^ 2 := by nlinarith
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) hc

/-- **Step 1** (05:230-239): for `R ≥ R_*` there are `0 < c < 1` and a floor `β₁` with (e.lowercorr) at the
exit level, and, for given exit data, an absolute floor `a > 0` of `cov_M[F_0, F_R]`. -/
theorem step1 {K : Construction N ε} (hCE : M2.CovExp.Stmt N ε K) (hMC : M2.MaxwellCone.Stmt N ε K)
    (hH : ∀ m k, ((Kseq K.params m).transInv k).IsHermitian) {θ : ℝ} (hθ : K.IsTwoLoopNumber θ)
    {Cx : ℝ} (hCx : 0 < Cx) :
    ∃ Rs : ℝ, 0 < Rs ∧ ∀ R : ℕ, Rs ≤ R →
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss →
      ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ), K.ExitAtTh θ Cx βss δ j βbar →
      ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
        ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∃ hM : F.Def M,
          (c * covM F M hM (plaqFn 0) (plaqFn 0) ≤ covM F M hM (plaqFn 0) (plaqFn R) ∧
            c * F.βs M ^ (-2 : ℤ) ≤ covM F M hM (plaqFn 0) (plaqFn R)) ∧
          a ≤ covM F M hM (plaqFn 0) (plaqFn R) := by
  obtain ⟨-, -, hcone, -⟩ := hMC
  obtain ⟨-, hex, -⟩ := hCE θ hθ
  obtain ⟨Rs, hRs, hq⟩ := quadCov_lower hH hcone
  refine ⟨Rs, hRs, fun R hR => ?_⟩
  obtain ⟨v, hv, hvm⟩ := hq R hR
  obtain ⟨d0, g0, k0⟩ := plaq_local (N := N) 0
  obtain ⟨dR, gR, kR⟩ := plaq_local (N := N) R
  obtain ⟨vb, -, hv0, -, hvC⟩ := hex 0 _ _ _ _ d0 g0 k0 dR gR kR
  obtain ⟨vb', -, -, hlim', hvC'⟩ := hex 0 _ _ _ _ d0 g0 k0 d0 g0 k0
  obtain ⟨l', hl'⟩ := hlim' 0 le_rfl
  obtain ⟨V, hV0, hV⟩ := bdd_of_tendsto hl'
  obtain ⟨C, hC⟩ := hvC Cx hCx
  obtain ⟨C', hC'⟩ := hvC' Cx hCx
  set c : ℝ := min (1 / 2) (min (v / 2) (v / 2 / (V + |C'| + 1))) with hcdef
  have hA : 0 < V + |C'| + 1 := by positivity
  have hc0 : 0 < c := lt_min one_half_pos (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ v / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : c ≤ v / 2 / (V + |C'| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hc3 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨c, hc0, hc3, max 1 (2 * |C| / v), fun βss hss δ j βbar hX => ?_⟩
  set H : ℝ := kappa N * Real.log (1 / δ) + 2 * kappa N * Real.log K.b with hH
  refine ⟨c / (4 * max H 1 ^ 2), by positivity, fun β hβ M hlev F hF => ?_⟩
  obtain ⟨⟨-, hh2⟩, -, hhi, hβM, -, -⟩ := hX.2.2 β hβ M hlev F hF
  obtain ⟨hM, hb⟩ := covBound_zero (hC βss δ j βbar hX) hβ hlev hF
  obtain ⟨_, hb'⟩ := covBound_zero (hC' βss δ j βbar hX) hβ hlev hF
  have hx1 : 1 ≤ F.βs M := ((le_max_left _ _).trans hss).trans hβM
  have hxC : 2 * |C| / v ≤ F.βs M := ((le_max_right _ _).trans hss).trans hβM
  have hz : F.βs M ^ (-2 : ℤ) = (F.βs M ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [hv0 M] at hb
  obtain ⟨h1, h2⟩ := step1_num hx1 hv hxC hb (hvm M) hb' (hV M) hV0 hc0.le hc1 hc2
  refine ⟨hM, ⟨h1, hz ▸ h2⟩, ?_⟩
  have hxpos : 0 < F.βs M := lt_of_lt_of_le one_pos hx1
  exact (floor_num hxpos (by linarith) hc0.le).trans h2

end YMFlow.M2.Proofs.XiCov
