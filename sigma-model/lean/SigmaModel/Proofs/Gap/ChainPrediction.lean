module

public import SigmaModel.Statements.Gap.Split
public import SigmaModel.Statements.Del.Reverse
import SigmaModel.Proofs.Gap.ChainPredictionBounds
import SigmaModel.Proofs.Gap.ChainPredictionData
import SigmaModel.Proofs.Gap.ChainPredictionMinimum
import SigmaModel.Proofs.Compact.GridFacts.Partition

/-!
# The predictions of the chain, P2:L2363–2379, L2594–2605, L3766–3774
`GapChainPrediction.Stmt` from `DelMinimumPrediction.Stmt`. All other ingredients are proved:
the grid partition, the regular minimum with its locality, the incoming regularity and the
elementary bounds for one grid. The constants depend on the core only.
-/

public section

open scoped ContDiff

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred Gap Del

namespace GapChainPrediction

/-- The two powers of L in `Del.Rules.Valid` leave room for a constant chosen before L. -/
theorem power_room {C : ℝ} (hC : 1 ≤ C) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    C / L < (L : ℝ)^(-(9/10 : ℝ))/3 ∧ C / (L : ℝ)^2 < (L : ℝ)^(-(9/5 : ℝ))/2 := by
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((3 * C)^10)
  refine ⟨L₀, fun L hL => ?_⟩
  have hL1 : (3 * C)^10 < (L : ℝ) := hL₀.trans_le (by exact_mod_cast hL)
  have hLp : (0 : ℝ) < L := lt_trans (by positivity) hL1
  set x : ℝ := (L : ℝ)^(1/10 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hLp _
  have hx10 : x^10 = L := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
    norm_num
  have hxC : 3 * C < x := lt_of_pow_lt_pow_left₀ 10 hx0.le (by rw [hx10]; exact hL1)
  have h1 : (L : ℝ)^(-(9/10 : ℝ)) = x / L := by
    rw [hx, ← Real.rpow_sub_one hLp.ne']
    norm_num
  have h2 : (L : ℝ)^(-(9/5 : ℝ)) = x^2 / (L : ℝ)^2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hLp.le, ← Real.rpow_natCast (L : ℝ) 2,
      ← Real.rpow_sub hLp]
    norm_num
  constructor
  · rw [h1, div_right_comm]
    exact div_lt_div_of_pos_right (by linarith) hLp
  · rw [h2, div_right_comm]
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-- The change of the strength in one step, P2:L2959–2970. -/
theorem strength_step {γ b b' CL ρ c m : ℝ} (hγ : 0 ≤ γ) (hb : 1 ≤ b) (hCL : 0 ≤ CL)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hm : 0 ≤ m) (i : ℕ)
    (h : |b' - b + γ + γ / (2 * Real.pi * b)| ≤
      CL * (ρ^i + b^(-(3/2 : ℝ)) + Real.exp (-c * m))) : |b' - b| ≤ 2 * γ + 3 * CL := by
  have h1 : ρ^i ≤ 1 := pow_le_one₀ hρ.le hρ1.le
  have h2 : b^(-(3/2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have h3 : Real.exp (-c * m) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h4 : CL * (ρ^i + b^(-(3/2 : ℝ)) + Real.exp (-c * m)) ≤ CL * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) hCL
  have hden : 1 ≤ 2 * Real.pi * b := by nlinarith [Real.pi_gt_three]
  have h5 : γ / (2 * Real.pi * b) ≤ γ := div_le_self hγ hden
  have h6 : 0 ≤ γ / (2 * Real.pi * b) := div_nonneg hγ (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- A rate of the regular minimum: the conclusion of `minimum_bounds` with η displayed. -/
def MinimumRate (n : ℕ) (φ : ℝ → ℝ) (c B a csp agr : ℝ) (L : ℕ) (M₄ M' η : ℝ) : Prop :=
  0 < η ∧ ∃ D τ₀ : ℝ, 0 < D ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ (g : Grid) (I : Incoming g n) (M : ℕ → ℝ) (p : ℝ) (s₀ : ℕ), g.Legal → g.L = L → M 4 = M₄ →
      StepRegular τ csp b M M' p I.U I.K → IsQuadratic c B csp I.K →
      g.PredictionBound φ I.K a B → IncrementMatch true τ 1 agr s₀ I.U I.U →
    ∀ Sstar, g.MinimumFamily φ b τ I Sstar →
      g.CentreJetBound (4 * τ) D η Sstar 1 ∧
      ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ A : Finset g.Y, A.Nonempty →
        (∀ Y ∉ A, V Y = V' Y) → ∀ x, dist (Sstar V x) (Sstar V' x) ≤
          D * Real.exp (-η * Hist.setDistance {g.index x} A)

/-- P2:L2363–2379, L2594–2605, L3766–3774. -/
theorem proof_of (hmin : DelMinimumPrediction.Stmt) : GapChainPrediction.Stmt := by
  classical
  let Good : Cal.RuleCore → ℝ → Prop := fun k =>
    MinimumRate k.n k.φ k.c k.B k.aPred k.csp k.η k.L (k.M 4) k.M'
  let acMax : Cal.RuleCore → ℝ := fun k => if h : ∃ η, Good k η then h.choose else 1
  have hac : ∀ k, 0 < acMax k := fun k => by
    by_cases h : ∃ η, Good k η
    · simp only [acMax, h, dite_true]
      exact h.choose_spec.1
    · simp only [acMax, h, dite_false]
      exact one_pos
  refine ⟨acMax, hac, ?_⟩
  rintro ⟨kn, kL, kφ, kF, kκ, kh, kCL, kcsp, kη, kα, kA, kE, kcK, kM, kM', kp, kc, kB, kaP, kCc,
    kac, kC₁, kcρ, kρ⟩ hn hφ _ hcsp hη _ _ _ _ hc hB haP _ _ _ _
  dsimp only at hn hφ hcsp hη hc hB haP
  obtain ⟨Bq, hBq, Lq, -, hpart⟩ := CompactGridPartition.proof kφ hφ
  obtain ⟨Lm, hLm, hmb⟩ := minimum_bounds hn hφ hc hB haP hcsp hη
  let Cpred := max 1 (max Bq (kB * (2 / kaP * CompactMargins.expMass (kaP / 2))))
  have hCp : 1 ≤ Cpred := le_max_left _ _
  obtain ⟨Lp, hLp⟩ := power_room hCp
  obtain ⟨Lr, -, hmin⟩ := hmin (kn - 1) (by omega) kφ hφ kc kB kaP kcsp hc hB haP hcsp
  refine ⟨max Lm (max Lq (max Lp Lr)), by have := le_max_left Lm (max Lq (max Lp Lr)); omega, ?_⟩
  intro L hL _ core hcore hcL hNoise kpen ζ _ _ _ _
  have hL' : Lm ≤ L ∧ Lq ≤ L ∧ Lp ≤ L ∧ Lr ≤ L := by simpa only [ge_iff_le, max_le_iff] using hL
  have hL10 : 10 ≤ L := hLm.trans hL'.1
  simp only [Cal.RuleCore.starred, Prod.mk.injEq] at hcore
  obtain ⟨rfl, rfl, -, -, rfl, rfl, -, -, -, -, rfl, rfl, rfl⟩ := hcore
  by_cases hpos : 0 < core.M 4 ∧ 0 < core.M' ∧ 0 < core.CL
  swap
  · refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr hv => ?_⟩⟩
    refine absurd ?_ hpos
    subst hr
    obtain ⟨-, -, -, -, -, -, -, v8, v9, -, -, -, -, -, v15, -⟩ := hv
    exact ⟨v8 4, v9, v15⟩
  obtain ⟨hM4, hM', hCL⟩ := hpos
  -- the rate of the minimum, a function of the core without `ac`
  have hgood : ∃ η, Good {core with ac := 1} η := by
    obtain ⟨D, η, τ₀, h1, h2, h3, h4⟩ := hmb L hL'.1 (core.M 4) core.M' hM4 hM'
    subst hcL
    exact ⟨η, h2, D, τ₀, h1, h3, h4⟩
  have hacv : Good {core with ac := 1} (acMax {core with ac := 1}) := by
    have h := hgood.choose_spec
    simpa only [acMax, hgood, dite_true] using h
  obtain ⟨hη₁, D₁, τ₁, hD₁, hτ₁, hmb⟩ := hacv
  obtain ⟨d, hd⟩ : ∃ d, core.n = d + 1 := ⟨core.n - 1, by omega⟩
  rw [show core.n - 1 = d by omega] at hmin
  obtain ⟨D₂, τ₂, hD₂, hτ₂, -, hmin⟩ := hmin L hL'.2.2.2 core.M' core.p core.M
  let γ := stiffGamma core.n L
  have hγ : 0 ≤ γ := by
    have h1 : (3 : ℝ) ≤ core.n := by exact_mod_cast hn
    have h2 : 0 ≤ Real.log L := Real.log_natCast_nonneg L
    have h3 := Real.pi_pos
    exact div_nonneg (mul_nonneg (by linarith) h2) (by linarith)
  let D₃ := 2 * (2 * γ + 3 * core.CL) * (1 + core.B * CompactMargins.expMass core.aPred) +
    2 * core.CL * CompactMargins.expMass core.csp
  have hD₃ : 0 ≤ D₃ := by
    have h1 := CompactMargins.expMass_pos haP
    have h2 := CompactMargins.expMass_pos hcsp
    positivity
  let Cquad := 1 + D₁ + 2 * D₂ + D₃
  have hCq : 1 ≤ Cquad := by simp only [Cquad]; linarith
  have hLR : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  let Λ := (L : ℝ)^(9/10 : ℝ)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hLR _
  refine ⟨min (min τ₁ τ₂) (min 1 (Cquad * Λ)⁻¹), by positivity, fun τ hτ hττ =>
    ⟨1, one_pos, ?_⟩⟩
  have hττ' : (τ ≤ τ₁ ∧ τ ≤ τ₂) ∧ τ ≤ 1 ∧ τ ≤ (Cquad * Λ)⁻¹ := by
    simpa only [le_min_iff] using hττ
  intro r hr hv _ _ _ hrτ _ _ _ hacr
  have hv' := hv
  subst hr
  subst hcL
  obtain ⟨hroom1, hroom2⟩ := hLp _ hL'.2.2.1
  refine ⟨Cpred, Cquad, hCp, hCq, hroom1, hroom2, ?_, ?_⟩
  · rw [hrτ]
    have h1 : τ * (Cquad * Λ) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]
      exact hττ'.2.2
    change Cquad * (τ / 16) * Λ + 2 * (τ / 16) ≤ 2 / 3
    nlinarith [hττ'.2.1]
  intro n L' q a hq q1 q2
  subst hq
  change n = d + 1 at hd
  subst hd
  subst hrτ
  obtain ⟨-, -, -, -, ht, -⟩ := hv
  refine ⟨max 1 (q.t.τ^2)⁻¹, le_max_left _ _, ?_⟩
  intro H hH β R hs D hin hsch i
  obtain ⟨-, -, -, -, -, -, -, hl, ho, hcl, -, -, -⟩ := hin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, v29,
    v30, v31, -⟩ := hv'
  have hHb : H ≤ D.b i.val := hcl.2.2.1 i.val i.isLt.le
  have hb1 : 1 ≤ D.b i.val := (le_max_left _ _).trans (hH.trans hHb)
  have hbτ : (q.t.τ^2)⁻¹ ≤ D.b i.val := (le_max_right _ _).trans (hH.trans hHb)
  have hb0 : 0 < D.b i.val := by linarith
  let g := (q.schedule H β R).grid hs false i
  let I := D.incoming false i
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, o9, -⟩ := ho false i
  obtain ⟨hreg, hinc⟩ := (hl i.castSucc).1 false
  have hrate : ∀ m : ℕ, Real.exp (-acMax {(calRules q a).toRuleCore with ac := 1} * m) ≤
      Real.exp (-q.ac * m) := fun m => by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact neg_le_neg hacr
  refine ⟨fun Y x => ?_, fun Y => ?_, fun V dv hdv hV e => ?_, fun Sstar hS => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨-, -, -, hQ, -⟩ := hpart g o1 hL'.2.1
    refine (abs_of_nonneg (hQ Y x).1).trans_le ((hQ Y x).2.trans ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [q1]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have hθ := (hcl.1.2.2.2 i.val i.isLt).1
    have hstr := strength_step (m := ((q.schedule H β R).sideAt true (i.val+1) : ℝ)) hγ hb1
      hCL.le v30 v31 v29 (Nat.cast_nonneg _) i.val (hcl.2.2.2.1 i)
    refine (matrix_row hφ o1 hL10 haP hB o6 hb0 hcsp hCL.le hθ hstr (D.K false i.succ)
      (hsch false i) Y).trans (div_le_div_of_nonneg_right ?_ hb0.le)
    rw [q2]
    change D₃ ≤ 1 + D₁ + 2 * D₂ + D₃
    linarith
  · refine (predict_gradient o1 haP o6 o7 V hdv hV e).trans ?_
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hLR.le) hdv
    rw [q1]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · intro V hV x m hm hm' J v hv
    refine ((hmb q.t.τ hτ hττ'.1.1 _ hbτ g I q.M q.power q.s₀ o1 rfl rfl hreg o2 o6 hinc Sstar
      hS).1 V hV x m hm hm' J v hv).trans ?_
    refine mul_le_mul ?_ (hrate _) (Real.exp_nonneg _) (by rw [q2]; linarith)
    rw [q2]
    change D₁ ≤ 1 + D₁ + 2 * D₂ + D₃
    linarith
  · intro V hV dv hdv hVe x
    obtain ⟨W, w1, w2, w3, w4, hW⟩ := exists_data I ((D.laws false).centres i) o1 hφ ht hc o2
      o3 o4 o5 o7 o6 hreg hbτ o9
    have h := hmin _ _ _ _ _ _ _ g W rfl w1 (by rw [w2]; exact hττ'.1.2) hW Sstar
      (by rw [w1, w2, w3, w4]; exact hS) V (by rw [w2]; exact hV) dv hdv hVe x
    rw [w1, w4] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg dv))
    rw [q2]
    change D₂ ≤ (1 + D₁ + 2 * D₂ + D₃) / 2
    linarith
  · intro V hV V' hV' A hA hVV x
    refine ((hmb q.t.τ hτ hττ'.1.1 _ hbτ g I q.M q.power q.s₀ o1 rfl rfl hreg o2 o6 hinc Sstar
      hS).2 V hV V' hV' A hA hVV x).trans ?_
    refine mul_le_mul ?_ (hrate _) (Real.exp_nonneg _) (by rw [q2]; linarith)
    rw [q2]
    change D₁ ≤ 1 + D₁ + 2 * D₂ + D₃
    linarith

end GapChainPrediction

end SigmaModel
