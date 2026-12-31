module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.Laplace.Laplace02
public import YMFlow.Lib.OneStep.XM1
public import YMFlow.M2.Proofs.TheoremC.Bounds

/-!
# Theorem t.flow (01:144-151; proof 05:160-162)

For a flow `Fd` of p.perturbative and the shared coefficients `v̄` of the plaquette (x.covexp), the pair
`(c_m, c'_m)` of (e.normalising) gives Theorem C above the floor `max β₁(x.gy) C_Y 1 3κ log b`: (e.gy) for
`m` and `m + 1` with (e.yflow) give (e.flow) (`flow_step`), and (e.gy) at `m = 0` gives
`|g_0^{-1} - β| ≤ Cβ^{-2}`. The normalising property of the pair (part of `FlowAtTh`) is (e.gy) at a fixed
`m` with (e.yflow) summed from `y_0 = β` (`ysum`). The root form takes the flow of order two of
p.perturbative, the coefficients of x.covexp for the plaquette and the convergence of x.sigma.
-/

public section

namespace YMFlow.M2.Proofs.TheoremC

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- (e.rough): `β_k - (5/4)κ log b ≤ β_{k+1} ≤ β_k` when `U_{k+1}` is defined (`ε ≤ 1/4`). -/
private theorem beta_step (F : Flow K) {k : ℕ} (h : F.Def (k + 1)) :
    F.βs k - 5 / 4 * (kappa N * Real.log K.b) ≤ F.βs (k + 1) ∧ F.βs (k + 1) ≤ F.βs k := by
  have hr := abs_le.1 (F.rough k h)
  have hA := YMFlow.Lib.Laplace.kappa_log_pos K
  have hε : ε * kappa N * Real.log K.b ≤ 1 / 4 * (kappa N * Real.log K.b) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right K.ε_le hA.le
  constructor <;> linarith [hr.1, hr.2]

/-- `β_k ≥ β_0 - (5/4)kκ log b` when `U_k` is defined. -/
private theorem beta_lower (F : Flow K) : ∀ k, F.Def k →
    F.βs 0 - k * (5 / 4 * (kappa N * Real.log K.b)) ≤ F.βs k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have h1 := (beta_step F h).1
    have h2 := ih h.prev
    push_cast
    linarith

/-- `y_0 = β_0` (`s_0 = s'_0 = 0`). -/
private theorem ySeqTh_zero (F : Flow K) (θ : ℝ) (a : ℕ → ℕ → ℝ) : F.ySeqTh θ a 0 = F.βs 0 := by
  simp [Flow.ySeqTh, sSeq, sSeq'Th]

/-- The facts of c.exit at one flow: the levels up to `M` are defined and `β_m ≥ β_**` for `m ≤ M`. -/
private theorem exit_facts {θ Cx βss δ : ℝ} {j : ℕ} {βbar : ℝ} (hX : K.ExitAtTh θ Cx βss δ j βbar)
    (h0 : 0 ≤ βss) {β : ℝ} (hβ : βbar ≤ β) {M : ℕ} (hM : K.IsExitLevelTh θ δ β M) {F : Flow K}
    (hF : F.IsExitFlowTh θ j β M) :
    ∃ _ : ∀ m, m ≤ M → F.Def m, ∀ m, m ≤ M → βss ≤ F.βs m := by
  obtain ⟨-, -, -, hss, hD, -⟩ := hX.2.2 β hβ M hM F hF
  have hdef : ∀ m, m ≤ M → F.Def m := fun m hm => hD m (by
    have : 0 ≤ F.βs M / Cx := div_nonneg (h0.trans hss) hX.2.1.le
    have : (m : ℝ) ≤ M := by exact_mod_cast hm
    linarith)
  exact ⟨hdef, fun m hm => hss.trans (YMFlow.Lib.OneStep.beta_anti F hdef hm)⟩

/-- The conclusion of x.gy at one flow, for the pair `cs`, `cs'`. -/
private def GYAt (θ CG : ℝ) (cs cs' : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (F : Flow K) (M : ℕ) : Prop :=
  ∀ m, m ≤ M → ∃ hm : F.Def m,
    (IsHSLaw (F.law m hm) ∧ 0 < K.sigma m ∧ 0 < F.cgmStar m hm ∧ F.cgmStar m hm < ⊤) ∧
    |F.gInv cs cs' m hm - F.ySeqTh θ a m| ≤ CG * F.βs m ^ (-2 : ℤ) ∧
    F.βs m / 2 ≤ F.gInv cs cs' m hm ∧ F.gInv cs cs' m hm ≤ 2 * F.βs m

/-- The conclusion of x.yflow for the numbers `a`. -/
private def YFlowAt (K : Construction N ε) (θ CY : ℝ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → CY ≤ F.βs m →
    F.βs m / 2 ≤ F.ySeqTh θ a m ∧ F.ySeqTh θ a m ≤ 2 * F.βs m ∧
    |F.ySeqTh θ a (m + 1) - F.ySeqTh θ a m + kappa N * Real.log K.b +
        θ * kappa N ^ 2 * Real.log K.b / F.ySeqTh θ a m| ≤ CY / F.ySeqTh θ a m ^ 2

/-- The floor of Theorem C over `β_**`. -/
private noncomputable def floor0 (K : Construction N ε) (CY : ℝ) : ℝ :=
  max CY (max 1 (3 * (kappa N * Real.log K.b)))

/-- (e.flow) at one flow and one level `m < M`. -/
private theorem flow_at {θ CY CG : ℝ} (hCY : 0 < CY) {cs cs' : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (hY : YFlowAt K θ CY a) {F : Flow K} {M : ℕ} (hdef : ∀ m, m ≤ M → F.Def m)
    (hlow : ∀ m, m ≤ M → floor0 K CY ≤ F.βs m) (hG : GYAt θ CG cs cs' a F M) (m : ℕ) (hm : m < M) :
    |F.gInv cs cs' (m + 1) (hdef (m + 1) hm) - F.gInv cs cs' m (hdef m hm.le) +
        kappa N * Real.log K.b + θ * kappa N ^ 2 * Real.log K.b * F.gm cs cs' m (hdef m hm.le)| ≤
      (4 * (4 * CY + 5 * |CG| + 4 * |θ * kappa N ^ 2 * Real.log K.b| * |CG|) + 1) *
        F.gm cs cs' m (hdef m hm.le) ^ 2 := by
  obtain ⟨_, -, hG0, hlo, hhi⟩ := hG m hm.le
  obtain ⟨_, -, hG1, -, -⟩ := hG (m + 1) hm
  have hl := hlow m hm.le
  unfold floor0 at hl
  have hCYm : CY ≤ F.βs m := le_trans (le_max_left _ _) hl
  have h1 : 1 ≤ F.βs m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have h3 : 3 * (kappa N * Real.log K.b) ≤ F.βs m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl
  obtain ⟨hyl, -, hYb⟩ := hY F m (hdef (m + 1) hm) hCYm
  have hb1 : F.βs m / 2 ≤ F.βs (m + 1) := by
    have := (beta_step F (hdef (m + 1) hm)).1
    have := YMFlow.Lib.Laplace.kappa_log_pos K
    linarith
  unfold Flow.gm
  exact flow_step hCY h1 hb1 hyl hYb hG0 hG1 hlo hhi

/-- The normalising bound at one flow and a fixed level `m`. -/
private theorem norm_at {θ CY CG C β : ℝ} {cs cs' : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {m : ℕ}
    (hC : ∀ (β : ℝ) (y : ℕ → ℝ), 1 ≤ β → y 0 = β →
      (∀ k < m, β / 4 ≤ y k ∧
        |y (k + 1) - y k + kappa N * Real.log K.b + θ * kappa N ^ 2 * Real.log K.b / y k| ≤
          CY / y k ^ 2) →
        |y m - (β - m * (kappa N * Real.log K.b) - m * (θ * kappa N ^ 2 * Real.log K.b) / β)| ≤
          C / β ^ 2)
    (hY : YFlowAt K θ CY a) {F : Flow K} {M : ℕ} (hdef : ∀ m, m ≤ M → F.Def m)
    (hlow : ∀ m, m ≤ M → CY ≤ F.βs m) (hmM : m ≤ M) (hβ0 : F.βs 0 = β) (hβ1 : 1 ≤ β)
    (hβm : 5 / 2 * m * (kappa N * Real.log K.b) ≤ β)
    (hGb : |F.gInv cs cs' m (hdef m hmM) - F.ySeqTh θ a m| ≤ CG * F.βs m ^ (-2 : ℤ)) :
    |F.gInv cs cs' m (hdef m hmM) - (β - m * kappa N * Real.log K.b -
        θ * (m * kappa N ^ 2 * Real.log K.b) / β)| ≤ (C + 4 * |CG|) * β ^ (-2 : ℤ) := by
  have hA := YMFlow.Lib.Laplace.kappa_log_pos K
  have hhalf : ∀ k, k ≤ m → β / 2 ≤ F.βs k := by
    intro k hk
    have := beta_lower F k (hdef k (hk.trans hmM))
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    rw [hβ0] at this
    nlinarith
  have hy := hC β (F.ySeqTh θ a) hβ1 (by rw [ySeqTh_zero, hβ0]) fun k hk => by
    obtain ⟨hyl, -, hYb⟩ := hY F k (hdef (k + 1) (by omega)) (hlow k (by omega))
    exact ⟨by linarith [hhalf k hk.le], hYb⟩
  have hβp : 0 < β := by linarith
  have hGb' : |F.gInv cs cs' m (hdef m hmM) - F.ySeqTh θ a m| ≤ 4 * |CG| / β ^ 2 := by
    refine hGb.trans ?_
    rw [zpow_neg_two]
    have := one_div_sq_le (by linarith : 0 < β / 2) (hhalf m le_rfl)
    calc CG * (1 / F.βs m ^ 2) ≤ |CG| * (1 / (β / 2) ^ 2) :=
          mul_le_mul (le_abs_self _) this (by positivity) (abs_nonneg _)
      _ = 4 * |CG| / β ^ 2 := by field_simp; ring
  have e : β - m * kappa N * Real.log K.b - θ * (m * kappa N ^ 2 * Real.log K.b) / β =
      β - m * (kappa N * Real.log K.b) - m * (θ * kappa N ^ 2 * Real.log K.b) / β := by ring
  rw [e, zpow_neg_two]
  calc _ ≤ |F.gInv cs cs' m (hdef m hmM) - F.ySeqTh θ a m| +
        |F.ySeqTh θ a m - (β - m * (kappa N * Real.log K.b) -
          m * (θ * kappa N ^ 2 * Real.log K.b) / β)| := abs_sub_le _ _ _
    _ ≤ 4 * |CG| / β ^ 2 + C / β ^ 2 := add_le_add hGb' hy
    _ = (C + 4 * |CG|) * (1 / β ^ 2) := by ring

/-- **The pair of formulas gives Theorem C** at one exit data above the floor. -/
private theorem flowAt_pair {θ CY CG Cx βss δ : ℝ} {j : ℕ} {βbar : ℝ} (hCY : 0 < CY)
    {cs cs' : ℕ → ℝ} {a : ℕ → ℕ → ℝ} (hComp : M2.Composed.Stmt N ε K) (hK : K.KmDomain)
    (hY : YFlowAt K θ CY a) (hss : floor0 K CY ≤ βss) (hX : K.ExitAtTh θ Cx βss δ j βbar)
    (hG : ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
      ∀ F : Flow K, F.IsExitFlowTh θ j β M → GYAt θ CG cs cs' a F M) :
    K.FlowAtTh θ δ j βbar cs cs' := by
  have hA := YMFlow.Lib.Laplace.kappa_log_pos K
  have hfl : CY ≤ βss ∧ 1 ≤ βss := by
    unfold floor0 at hss
    exact ⟨le_trans (le_max_left _ _) hss,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hss⟩
  have h0 : 0 ≤ βss := by linarith
  refine ⟨hX.1, ⟨⟨βbar, hX.1⟩, hK, fun m => ?_⟩, ?_⟩
  · -- the normalising property at the level `m`
    obtain ⟨C, -, hC⟩ := ysum (kappa N * Real.log K.b) (θ * kappa N ^ 2 * Real.log K.b) CY hA.le
      hCY.le m
    refine ⟨C + 4 * |CG|, max βbar (max 1 (5 / 2 * m * (kappa N * Real.log K.b))),
      fun β hβ M hM hmM F hF => ?_⟩
    have hβb : βbar ≤ β := le_trans (le_max_left _ _) hβ
    have hβ1 : 1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hβm : 5 / 2 * m * (kappa N * Real.log K.b) ≤ β :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
    obtain ⟨hdef, hlow⟩ := exit_facts hX h0 hβb hM hF
    obtain ⟨hm, hdom, hGb, -, -⟩ := hG β hβb M hM F hF m hmM
    exact ⟨hm, hdom, norm_at hC hY hdef (fun k hk => hfl.1.trans (hlow k hk)) hmM hF.2.1 hβ1 hβm
      hGb⟩
  · -- the bounds at every exit flow
    refine ⟨4 * (4 * CY + 5 * |CG| + 4 * |θ * kappa N ^ 2 * Real.log K.b| * |CG|) + 1,
      by positivity, fun β hβ M hM F hF => ?_⟩
    obtain ⟨hdef, hlow⟩ := exit_facts hX h0 hβ hM hF
    have hlow' : ∀ m, m ≤ M → floor0 K CY ≤ F.βs m := fun m hm => hss.trans (hlow m hm)
    refine ⟨hdef, hComp.2.2 F M hdef, fun m hm => ?_, ?_, flow_at hCY hY hdef hlow' (hG β hβ M hM F hF)⟩
    · obtain ⟨_, ⟨-, hs, hc0, hct⟩, -, hlo, -⟩ := hG β hβ M hM F hF m hm
      exact ⟨hs, hc0, hct, by linarith [hlow m hm]⟩
    · obtain ⟨_, -, hb, -, -⟩ := hG β hβ M hM F hF 0 (Nat.zero_le M)
      rw [ySeqTh_zero, hF.2.1] at hb
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by rw [zpow_neg_two]; positivity))
      have := abs_nonneg (θ * kappa N ^ 2 * Real.log K.b)
      have := abs_nonneg CG
      nlinarith [le_abs_self CG, mul_nonneg this (abs_nonneg CG)]

/-- **`PairPart`**: the pair of formulas (e.normalising) gives Theorem C above a floor. -/
theorem pairPart (hGY : M2.GY.Stmt N ε K) (hYF : M2.YFlow.Stmt N ε K)
    (hComp : M2.Composed.Stmt N ε K) : M2.TheoremC.PairPart N ε K := by
  intro θ hθ q Fd hq vbar hv Cx hCx
  obtain ⟨CG, β₁G, hG⟩ := hGY θ hθ q Fd hq vbar hv Cx hCx
  obtain ⟨CY, hCY, hY⟩ := hYF θ hθ q Fd hq
  refine ⟨max β₁G (floor0 K CY), fun βss hss δ j βbar hX => ?_⟩
  exact flowAt_pair hCY hComp hv.1.1 hY (le_trans (le_max_right _ _) hss) hX
    (hG βss (le_trans (le_max_left _ _) hss) δ j βbar hX)

/-- **`RootPart`**: the flow of order two of p.perturbative, the coefficients of x.covexp for the
plaquette `ρ(U(p))` (`wilsonCoverTerm` of the plaquette, with its four links), and x.sigma. -/
theorem rootPart (hPair : M2.TheoremC.PairPart N ε K) (hSig : M2.Sigma.Stmt N ε K)
    (hCov : M2.CovExp.Stmt N ε K) (hP : M2.Perturbative.Stmt N ε K) : M2.TheoremC.RootPart N ε K := by
  intro θ hθ
  obtain ⟨Fd⟩ := hP.1 2 (by norm_num)
  have hdep : DependsOn (plaqRhoZ (N := N)) (M2.plaqSupport : Set (Link ℤ)) :=
    YMFlow.Lib.OneStep.dependsOn_wilsonCoverTerm (plaqJ 0)
  have hck : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (plaqRhoZ (N := N)) M2.plaqSupport :=
    YMFlow.Lib.OneStep.isCk_wil (plaqJ 0)
  have hgi : GaugeInv (plaqRhoZ (N := N)) := YMFlow.Lib.OneStep.gauge_wilsonCoverTerm (plaqJ 0)
  obtain ⟨vbar, hv⟩ := (hCov θ hθ).2.1 2 plaqRhoZ plaqRhoZ M2.plaqSupport M2.plaqSupport hdep hck hgi
    hdep hck hgi
  have hconv := (hSig θ hθ 2 Fd le_rfl vbar hv).2.2.1
  intro Cx hCx
  obtain ⟨β₁, h⟩ := hPair θ hθ 2 Fd le_rfl vbar hv Cx hCx
  exact ⟨β₁, fun βss hss δ j βbar hX => ⟨_, _, hconv, h βss hss δ j βbar hX⟩⟩

/-- **Theorem t.flow** (01:144-151). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.GY.Stmt N ε K) → (_root_.YMFlow.M2.YFlow.Stmt N ε K) →
    (_root_.YMFlow.M2.Sigma.Stmt N ε K) → (_root_.YMFlow.M2.CovExp.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.Composed.Stmt N ε K) →
    _root_.YMFlow.M2.TheoremC.Stmt N ε K := by
  intro N ε K hGY hYF hSig hCov hP hComp
  have hPair := pairPart hGY hYF hComp
  exact ⟨hPair, rootPart hPair hSig hCov hP⟩

end YMFlow.M2.Proofs.TheoremC
