module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.OneStep.OneStep06

/-!
# Corollary c.clock (01:155-162; proof 05:164-168)

For a two-loop number `θ` and the constant `C_x` of c.exit: x.normalising identifies every normalising pair
with the pair of formulas (e.normalising) of a flow `Fd` of order `q ≥ 2` and the coefficients `v̄` of the
plaquette (x.covexp); x.gy compares `1/g_m` with `y_m` (`|1/g_m - y_m| ≤ Cβ_m^{-2}`,
`β_m/2 ≤ 1/g_m ≤ 2β_m`); the conclusion (e.clock) of `ExitAtTh` bounds `Φ(y_m) - (Φ(β) - mκ log b)`. Dividing
by `κ` gives the first assertion (`clock_identity`, `phi_compare`). The bounds of `g_M` come from
`β_M/2 ≤ 1/g_M ≤ 2β_M`, `β_M ≥ β_**` and `β_M ≤ 2h_M < 2κ(log(1/δ) + 2 log b)` of `ExitAtTh`.
`ObservedUpTo` is p.composed's `ObservedAll`.
-/

public section

namespace YMFlow.M2.Proofs.Clock

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `|log x - log y| ≤ |x - y| / c` for `x, y ≥ c > 0`. -/
private theorem abs_log_sub_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have hx0 : 0 < x := hc.trans_le hx
  have hy0 : 0 < y := hc.trans_le hy
  have h1 : Real.log x - Real.log y ≤ (x - y) / y := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rwa [div_sub_one hy0.ne'] at this
  have h2 : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rwa [div_sub_one hx0.ne'] at this
  have hxy : (x - y) / y ≤ |x - y| / c :=
    (div_le_div_of_nonneg_right (le_abs_self _) hy0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hy)
  have hyx : (y - x) / x ≤ |x - y| / c := by
    rw [abs_sub_comm]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hx0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hx)
  exact abs_sub_le_iff.2 ⟨h1.trans hxy, h2.trans hyx⟩

/-- **The comparison of `Φ(1/g_m)` with `Φ(y_m)`** (05:165, "the replacement of $y_m$ by $g_m^{-1}$ changes
the left side by $O(\beta_m^{-2})$"): with `b = β_m ≥ 4|C₁| + 1`, `b/2 ≤ x ≤ 2b`, `|x - y| ≤ C₁ b^{-2}`,
`y > 0` and `|Φ(y) - T| ≤ C_x/y`, `|Φ(x) - T| ≤ 2(|C₁| + 4|θ|κ|C₁| + 4C_x)/x`. -/
private theorem phi_compare {θ x y b C₁ Cx T : ℝ} (hb : 4 * |C₁| + 1 ≤ b) (hxl : b / 2 ≤ x)
    (hxu : x ≤ 2 * b) (hxy : |x - y| ≤ C₁ * b ^ (-2 : ℤ)) (hy : 0 < y)
    (hΦ : |exitPhiTh N θ y - T| ≤ Cx / y) (hCx : 0 < Cx) :
    |exitPhiTh N θ x - T| ≤ 2 * (|C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx) / x := by
  have hκ : 0 ≤ kappa N := by unfold kappa; positivity
  have hC₁ := abs_nonneg C₁
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  -- `|x - y| ≤ |C₁|/b ≤ b/4`
  have hxy' : |x - y| ≤ |C₁| / b := by
    refine hxy.trans ?_
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left hC₁ hb0 (by nlinarith)
  have hCb : |C₁| / b ≤ |C₁| := div_le_self hC₁ hb1
  have hyl : b / 4 ≤ y := by
    have := (abs_sub_le_iff.1 (hxy'.trans hCb)).1
    linarith
  have hb4 : 0 < b / 4 := by positivity
  have hlog : |Real.log x - Real.log y| ≤ |x - y| / (b / 4) :=
    abs_log_sub_le hb4 (by linarith) hyl
  have hlog' : |Real.log x - Real.log y| ≤ 4 * |C₁| / b := by
    refine hlog.trans ?_
    have e : |x - y| / (b / 4) = 4 * |x - y| / b := by field_simp
    rw [e]
    have : |x - y| ≤ |C₁| := hxy'.trans hCb
    exact div_le_div_of_nonneg_right (by linarith) hb0.le
  have hdiff : exitPhiTh N θ x - exitPhiTh N θ y =
      (x - y) - θ * kappa N * (Real.log x - Real.log y) := by
    unfold exitPhiTh; ring
  have hphi : |exitPhiTh N θ x - exitPhiTh N θ y| ≤ |C₁| / b + |θ| * kappa N * (4 * |C₁| / b) := by
    rw [hdiff]
    refine (abs_sub _ _).trans (add_le_add hxy' ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hlog' (by positivity)
  have hCy : Cx / y ≤ 4 * Cx / b := by
    rw [div_le_div_iff₀ hy hb0]
    nlinarith
  have htot : |exitPhiTh N θ x - T| ≤ (|C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx) / b := by
    calc |exitPhiTh N θ x - T|
        ≤ |exitPhiTh N θ x - exitPhiTh N θ y| + |exitPhiTh N θ y - T| := abs_sub_le _ _ _
      _ ≤ |C₁| / b + |θ| * kappa N * (4 * |C₁| / b) + 4 * Cx / b :=
          add_le_add hphi (hΦ.trans hCy)
      _ = (|C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx) / b := by ring
  refine htot.trans ?_
  rw [div_le_div_iff₀ hb0 hx0]
  have : 0 ≤ |C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx := by positivity
  nlinarith

/-- **The left side of the clock** (05:165, "we divide (e.clock) by κ and use $m\log b=\log\ell_m$ and
$\beta/\kappa-\nf{51}{121}\log\beta=\log(R_e/\delta)$"): for `x > 0`, `δ, β > 0`,
`1/(κ g) - θ log(1/g) - log(R_e/(δ b^m)) = (Φ(x) - (Φ(β) - mκ log b))/κ` with `g = 1/x`. -/
private theorem clock_identity (hN : 2 ≤ N) {θ δ β x : ℝ} {bb : ℝ} (hbb : 0 < bb) (m : ℕ)
    (hδ : 0 < δ) (hβ : 0 < β) :
    1 / (kappa N * (1 / x)) - θ * Real.log (1 / (1 / x)) -
        Real.log (exitRadiusTh N θ δ β / (δ * bb ^ m)) =
      (exitPhiTh N θ x - (exitPhiTh N θ β - m * kappa N * Real.log bb)) / kappa N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hκ : 0 < kappa N := by unfold kappa; positivity
  have hexp : oneLoopExponent N β = β / kappa N := by
    unfold oneLoopExponent kappa
    have : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    field_simp
  have hR : exitRadiusTh N θ δ β / (δ * bb ^ m) =
      β ^ (-θ) * Real.exp (oneLoopExponent N β) / bb ^ m := by
    unfold exitRadiusTh
    field_simp
  have hlogR : Real.log (exitRadiusTh N θ δ β / (δ * bb ^ m)) =
      -θ * Real.log β + β / kappa N - m * Real.log bb := by
    rw [hR, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hβ, Real.log_exp, Real.log_pow, hexp]
  rw [hlogR, one_div_one_div]
  unfold exitPhiTh
  field_simp
  ring

/-- **`β_m ≥ β_**/4` for `m ≤ M`** (the field `U_M` is defined, so `β_k ≥ h_k/2 ≥ h_M/2` for `k < M`, and
`β_M ≤ 2h_M`, `β_M ≥ β_**` by c.exit). -/
private theorem beta_lower (F : Flow K) {M : ℕ} (hM : F.Def M) {βss : ℝ} (hss : 0 ≤ βss)
    (hup : F.βs M ≤ 2 * hseq N K.b K.βstar F.n M) (hge : βss ≤ F.βs M) {m : ℕ} (hm : m ≤ M) :
    βss / 4 ≤ F.βs m := by
  rcases hm.lt_or_eq with hlt | rfl
  · have hk := (hM.2 m hlt).1
    have hκ : 0 < kappa N * Real.log K.b := by
      have h2 := K.kappaSqLog_pos
      have hN : (2 : ℝ) ≤ N := by exact_mod_cast K.two_le_N
      have hk0 : 0 < kappa N := by unfold kappa; positivity
      have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
      exact mul_pos hk0 (Real.log_pos hb)
    have hh : hseq N K.b K.βstar F.n m =
        hseq N K.b K.βstar F.n M + kappa N * Real.log K.b * ((M : ℝ) - m) := by
      unfold hseq; ring
    have hMm : (0 : ℝ) ≤ (M : ℝ) - m := by
      have : (m : ℝ) ≤ M := by exact_mod_cast hlt.le
      linarith
    have := mul_nonneg hκ.le hMm
    linarith
  · linarith

/-- **The first assertion at one level** (05:165): x.gy at `m` (`|1/g_m - y_m| ≤ C₁β_m^{-2}`,
`β_m/2 ≤ 1/g_m ≤ 2β_m`), (e.clock) for `y_m` and `β_m ≥ 4|C₁| + 1` give the bound of the clock with
`C = 2(|C₁| + 4|θ|κ|C₁| + 4C_x)/κ`. -/
private theorem clock_bound {θ δ β Cx C₁ x y bm : ℝ} {m : ℕ} (hδ : 0 < δ) (hβ : 0 < β) (hCx : 0 < Cx)
    (hb : 4 * |C₁| + 1 ≤ bm) (hxl : bm / 2 ≤ x) (hxu : x ≤ 2 * bm)
    (hxy : |x - y| ≤ C₁ * bm ^ (-2 : ℤ)) (hy : 0 < y)
    (hΦ : |exitPhiTh N θ y - (exitPhiTh N θ β - m * kappa N * Real.log K.b)| ≤ Cx / y) :
    |1 / (kappa N * (1 / x)) - θ * Real.log (1 / (1 / x)) -
        Real.log (exitRadiusTh N θ δ β / (δ * (K.b : ℝ) ^ m))| ≤
      2 * (|C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx) / kappa N * (1 / x) := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast K.two_le_N
  have hκ : 0 < kappa N := by unfold kappa; positivity
  have hbb : (0 : ℝ) < K.b := by exact_mod_cast K.b_pos
  rw [clock_identity K.two_le_N hbb m hδ hβ, abs_div, abs_of_pos hκ]
  have h := phi_compare hb hxl hxu hxy hy hΦ hCx
  rw [div_le_iff₀ hκ]
  calc |exitPhiTh N θ x - (exitPhiTh N θ β - m * kappa N * Real.log K.b)|
      ≤ 2 * (|C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx) / x := h
    _ = 2 * (|C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx) / kappa N * (1 / x) * kappa N := by
        field_simp

/-- **`ClockAtTh` at one exit data** for a pair `(cs, cs')` for which x.gy holds (the pair of formulas):
the first assertion by `clock_bound`, the bounds of `g_M` by x.gy at `M` and the bounds of `β_M` and `h_M`
of `ExitAtTh`, `ObservedUpTo` by p.composed. -/
private theorem clockAt_pair {θ Cx βss δ βbar C₁ : ℝ} {j q : ℕ} (Fd : M2.PertFlow K q) (hq : 2 ≤ q)
    {cs cs' : ℕ → ℝ} (hX : K.ExitAtTh θ Cx βss δ j βbar) (hCx : 0 < Cx)
    (hss : 4 * (4 * |C₁| + 1) ≤ βss)
    (hG : ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
      ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : F.Def m,
        (IsHSLaw (F.law m hm) ∧ 0 < K.sigma m ∧ 0 < F.cgmStar m hm ∧ F.cgmStar m hm < ⊤) ∧
        |F.gInv cs cs' m hm - F.ySeqTh θ Fd.a m| ≤ C₁ * F.βs m ^ (-2 : ℤ) ∧
        F.βs m / 2 ≤ F.gInv cs cs' m hm ∧ F.gInv cs cs' m hm ≤ 2 * F.βs m)
    (hObs : M2.ObservedAll K) (hN : K.IsNormalisingTh θ δ j cs cs') :
    K.ClockAtTh θ δ j βbar cs cs' := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast K.two_le_N
  have hκ : 0 < kappa N := by unfold kappa; positivity
  have hss0 : 0 < βss := by have := abs_nonneg C₁; linarith
  set X := max (4 * (kappa N * Real.log (1 / δ) + 2 * kappa N * Real.log K.b)) 1 with hXdef
  have hX1 : 1 ≤ X := le_max_right _ _
  refine ⟨hX.1, hN, 2 * (|C₁| + 4 * |θ| * kappa N * |C₁| + 4 * Cx) / kappa N, 1 / X,
    max (2 / βss) (1 / X), by positivity, by positivity, le_max_right _ _, ?_⟩
  intro β hβ M hM F hF
  obtain ⟨⟨-, hhM⟩, -, hβu, hβss, -, hy⟩ := hX.2.2 β hβ M hM F hF
  have hyF := hy q Fd.c Fd.Cj Fd.a Fd.W hq Fd.isFlow
  have hGF := hG β hβ M hM F hF
  have hdef : ∀ m, m ≤ M → F.Def m := fun m hm => (hGF m hm).fst
  have hβ0 : 0 < β := hX.1.2.1.trans_le hβ
  have hlow : ∀ m, m ≤ M → βss / 4 ≤ F.βs m := fun m hm =>
    beta_lower F (hdef M le_rfl) hss0.le hβu hβss hm
  refine ⟨hdef, hObs F M hdef, fun m hm => ?_, fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨_, ⟨-, hσ, hc0, hct⟩, -, hlo, -⟩ := hGF m hm
    have := hlow m hm
    exact ⟨hσ, hc0, hct, by linarith⟩
  · obtain ⟨_, -, hxy, hlo, hhi⟩ := hGF m hm
    have hbm := hlow m hm
    have hmM : (m : ℝ) ≤ M + F.βs M / Cx := by
      have : (m : ℝ) ≤ M := by exact_mod_cast hm
      have : 0 ≤ F.βs M / Cx := div_nonneg (by linarith) hCx.le
      linarith
    obtain ⟨hy0, hΦ⟩ := hyF m hmM
    exact clock_bound hX.1.1 hβ0 hCx (by linarith) hlo hhi hxy hy0 hΦ
  · obtain ⟨_, -, -, hlo, hhi⟩ := hGF M le_rfl
    have hbm := hlow M le_rfl
    have hx0 : 0 < F.gInv cs cs' M (hdef M le_rfl) := by linarith
    have hxX : F.gInv cs cs' M (hdef M le_rfl) ≤ X := by
      refine le_trans ?_ (le_max_left _ _)
      linarith
    exact one_div_le_one_div_of_le hx0 hxX
  · obtain ⟨_, -, -, hlo, -⟩ := hGF M le_rfl
    refine le_trans ?_ (le_max_left _ _)
    have hx : βss / 2 ≤ F.gInv cs cs' M (hdef M le_rfl) := by linarith
    calc F.gm cs cs' M (hdef M le_rfl) = 1 / F.gInv cs cs' M (hdef M le_rfl) := rfl
      _ ≤ 1 / (βss / 2) := one_div_le_one_div_of_le (by positivity) hx
      _ = 2 / βss := by field_simp

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Exit.Stmt N ε K) → (_root_.YMFlow.M2.GY.Stmt N ε K) →
    (_root_.YMFlow.M2.TheoremB.Stmt N ε K) → (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) →
    (_root_.YMFlow.M2.Normalising.Stmt N ε K) → (_root_.YMFlow.M2.Composed.Stmt N ε K) →
    (_root_.YMFlow.M2.CovExp.Stmt N ε K) → _root_.YMFlow.M2.Clock.Stmt N ε K := by
  intro N ε K _ hGY _ _ hNorm hComp hCov θ hθ Cx hCx
  obtain ⟨⟨q, c', Cj, a, W, hq, hF⟩, -⟩ := id hθ
  obtain ⟨Fd, -⟩ := M2.PertFlow.nonempty_of hF
  have hdep : DependsOn (plaqRhoZ (N := N)) (M2.plaqSupport : Set (Link ℤ)) :=
    YMFlow.Lib.OneStep.dependsOn_wilsonCoverTerm (plaqJ 0)
  have hck : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (plaqRhoZ (N := N)) M2.plaqSupport :=
    YMFlow.Lib.OneStep.isCk_wil (plaqJ 0)
  have hgi : GaugeInv (plaqRhoZ (N := N)) := YMFlow.Lib.OneStep.gauge_wilsonCoverTerm (plaqJ 0)
  obtain ⟨vbar, hv⟩ :=
    (hCov θ hθ).2.1 2 plaqRhoZ plaqRhoZ M2.plaqSupport M2.plaqSupport hdep hck hgi hdep hck hgi
  obtain ⟨β₁N, hNf⟩ := hNorm θ hθ q Fd hq vbar hv Cx hCx
  obtain ⟨C₁, β₁G, hGf⟩ := hGY θ hθ q Fd hq vbar hv Cx hCx
  refine ⟨max (max β₁N β₁G) (4 * (4 * |C₁| + 1)), fun βss hss δ j βbar hX cs cs' hN => ?_⟩
  have h1 : β₁N ≤ βss := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hss
  have h2 : β₁G ≤ βss := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hss
  obtain ⟨rfl, rfl⟩ := hNf βss h1 δ j βbar hX cs cs' hN
  exact clockAt_pair Fd hq hX hCx (le_trans (le_max_right _ _) hss) (hGf βss h2 δ j βbar hX)
    hComp.2.2 hN

end YMFlow.M2.Proofs.Clock
