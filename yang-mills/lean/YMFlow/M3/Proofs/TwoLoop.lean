module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Statements.Joint
public import YMFlow.M2.Statements.Flow
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# p.twoloop (Proposition 11.10; B:1111-1117)

`ℰ_{bR} - a_{∞,2} - ℰ_R → 0` from l.ends and l.compare at the joint data of x.joint with the given families;
`RℰR' = 2∂_{log R}[t²]ℱ_R = 2∫𝔄_R + O(R⁻¹(log R)³) = -(51/121)κ² + O(R^{-1/2})` from l.annulus and x.table.integral;
then `ψ = ℰ + (51/121)κ² log` has `ψ(bR) - ψ(R) = O(R^{-1/2})` (mean value), and the two limits give
`a_{∞,2} = -(51/121)κ² log b`.
-/

public section

noncomputable section

open Filter Topology MeasureTheory

namespace YMFlow.M3.Proofs.TwoLoop

/-- The error of l.ends and l.compare tends to `0`, for every real `C`. -/
private lemma tendsto_err (C : ℝ) :
    Tendsto (fun R : ℝ => C * R⁻¹ * (1 + Real.log R) ^ C) atTop (𝓝 0) := by
  have hu : Tendsto (fun R : ℝ => 1 + Real.log R) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C 1 one_pos).comp hu).const_mul
    (C * Real.exp 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hinv : R⁻¹ = Real.exp 1 * Real.exp (-1 * (1 + Real.log R)) := by
    rw [← Real.exp_add, show 1 + -1 * (1 + Real.log R) = -Real.log R by ring, Real.exp_neg,
      Real.exp_log hR]
  simp only [Function.comp_apply]
  rw [hinv]
  ring

/-- `R⁻¹(log R)³ ≤ 216R^{-1/2}` for `R ≥ 1`, from `log R ≤ 6R^{1/6}`. -/
private lemma log_cube_le {R : ℝ} (hR : 1 ≤ R) :
    R⁻¹ * Real.log R ^ 3 ≤ 216 * R ^ (-(1 / 2 : ℝ)) := by
  have h0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hR0 : 0 < R := by linarith
  have h1 : Real.log R ≤ 6 * R ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div hR0.le (by norm_num : (0 : ℝ) < 1 / 6)
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  have h2 : Real.log R ^ 3 ≤ (6 * R ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h3 : (6 * R ^ (1 / 6 : ℝ)) ^ 3 = 216 * R ^ (1 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (R ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hR0.le]
    norm_num
  have h4 : R⁻¹ * R ^ (1 / 2 : ℝ) = R ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hR0]
    norm_num
  calc R⁻¹ * Real.log R ^ 3 ≤ R⁻¹ * (216 * R ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (inv_nonneg.2 hR0.le)
    _ = 216 * R ^ (-(1 / 2 : ℝ)) := by rw [← h4]; ring

/-- The combination of the three estimates of l.ends and l.compare. -/
private lemma abs_combo {d0 d1 e eb a C₁ C₂ : ℝ} (h0 : |2 * d0 - eb| ≤ C₁) (h1 : |2 * d1 - (a + e)| ≤ C₁)
    (h2 : |d1 - d0| ≤ C₂) : |eb - a - e| ≤ C₁ + C₁ + 2 * C₂ := by
  rw [abs_le] at *
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The last statement from the first two (11:473): a function with `ℰ(bR) - a - ℰ(R) → 0` and
`|Rℰ'(R) + c| ≤ CR^{-1/2}` has `a = -c log b`. -/
private lemma eq_of_slope {E E' : ℝ → ℝ} {a c b C : ℝ} (hb : 1 < b)
    (hlim : Tendsto (fun R => E (b * R) - a - E R) atTop (𝓝 0))
    (hd : ∀ R : ℝ, 2 < R → HasDerivAt E (E' R) R)
    (hs : ∀ R : ℝ, 2 ≤ R → |R * E' R + c| ≤ C * R ^ (-(1 / 2 : ℝ))) :
    a = -(c * Real.log b) := by
  set ψ : ℝ → ℝ := fun R => E R + c * Real.log R with hψ
  have hdiff : ∀ R : ℝ, 3 ≤ R → ‖ψ (b * R) - ψ R‖ ≤ |C| * (b - 1) * R ^ (-(1 / 2 : ℝ)) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hRb : R ≤ b * R := by nlinarith
    have hder : ∀ x ∈ Set.Icc R (b * R), HasDerivWithinAt ψ (E' x + c * x⁻¹) (Set.Icc R (b * R)) x := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      exact ((hd x (by linarith [hx.1])).add ((Real.hasDerivAt_log hx0.ne').const_mul c)).hasDerivWithinAt
    have hbd : ∀ x ∈ Set.Ico R (b * R), ‖E' x + c * x⁻¹‖ ≤ |C| * R ^ (-(1 / 2 : ℝ)) * R⁻¹ := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hxs := hs x (by linarith [hx.1])
      have he : E' x + c * x⁻¹ = (x * E' x + c) * x⁻¹ := by field_simp
      rw [Real.norm_eq_abs, he, abs_mul, abs_of_pos (inv_pos.2 hx0)]
      have hp : x ^ (-(1 / 2 : ℝ)) ≤ R ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR0 hx.1 (by norm_num)
      have hCx : C * x ^ (-(1 / 2 : ℝ)) ≤ |C| * R ^ (-(1 / 2 : ℝ)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hx0.le _)).trans
          (mul_le_mul_of_nonneg_left hp (abs_nonneg C))
      exact mul_le_mul (hxs.trans hCx) (inv_anti₀ hR0 hx.1) (inv_nonneg.2 hx0.le)
        (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg hR0.le _))
    have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (b * R) ⟨hRb, le_rfl⟩
    calc ‖ψ (b * R) - ψ R‖ ≤ |C| * R ^ (-(1 / 2 : ℝ)) * R⁻¹ * (b * R - R) := this
      _ = |C| * (b - 1) * R ^ (-(1 / 2 : ℝ)) := by field_simp
  have hψlim : Tendsto (fun R => ψ (b * R) - ψ R) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (|C| * (b - 1))
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 3] with R hR using hdiff R hR
  have hconst : Tendsto (fun _ : ℝ => a + c * Real.log b) atTop (𝓝 0) := by
    have h := hψlim.sub hlim
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [hψ]
    rw [Real.log_mul (by linarith) hR.ne']
    ring
  have := tendsto_nhds_unique tendsto_const_nhds hconst
  linarith

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The first identity (B:1112, (e.endpoints)): l.ends and l.compare at the valid joint data of x.joint whose
coarse families are `G`, `S`. -/
private lemma endpoints (hEnds : M3.Ends.Stmt N ε K) (hCmp : M3.Compare.Stmt N ε K)
    (hJoint : M3.Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1)
    (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hG : IsFundSol (Fd.Winf 0).toLocalTerms X G S) :
    Tendsto (fun R => energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ G S (K.b * R) - Fd.ainf 2 -
      energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ G S R) atTop (𝓝 0) := by
  obtain ⟨cg, -, hJ⟩ := hJoint q hq Fd
  obtain ⟨-, -, ⟨So, hSo⟩, hGo, ⟨I, hI⟩, -⟩ := hJ X hX
  obtain ⟨Go, hGo⟩ := hGo So hSo
  let J : JointData N := ⟨So, Go, I, G, S⟩
  have hv : J.Valid K (Fd.Winf 0) X := ⟨hG, hSo, hGo, hI⟩
  obtain ⟨C₁, h₁⟩ := hEnds q hq Fd χ hχ J
  obtain ⟨C₂, h₂⟩ := hCmp q hq Fd χ hχ J
  have hlim := ((tendsto_err C₁).add (tendsto_err C₁)).add ((tendsto_err C₂).const_mul 2)
  simp only [add_zero, mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with R hR
  obtain ⟨-, -, e0, e1⟩ := h₁ X hX hv H R hR
  obtain ⟨-, e2⟩ := h₂ X hX hv H R hR
  rw [Real.norm_eq_abs]
  exact abs_combo e0 e1 e2

/-- The slope (B:1112-1116): l.annulus and x.table.integral, `Rℰ'_R = 2∂_{log R}[t²]ℱ_R`. -/
private lemma slope (hAnn : M3.Annulus.Stmt N ε K) (hTab : M3.Table.Integral.Stmt N) {q : ℕ} (hq : 2 ≤ q)
    (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1) (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
    (hG : IsFundSol (Fd.Winf 0).toLocalTerms X G S) :
    ∃ E' : ℝ → ℝ, (∀ R : ℝ, 2 < R → HasDerivAt (energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ G S) (E' R) R) ∧
      ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |R * E' R + 51 / 121 * kappa N ^ 2| ≤ C * R ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := hAnn q hq Fd χ hχ G S
  obtain ⟨-, hD⟩ := hC X hX hG
  obtain ⟨D, hDd, hDb⟩ := hD H
  set f : ℝ → ℝ := fun r => functionalF (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X χ (Real.exp r)
    (G (Real.exp r)) (nOf X (S (Real.exp r))) 2 with hf
  have hE : ∀ R, 0 < R → energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ G S R = 2 * f (Real.log R) := by
    intro R hR
    simp only [hf, Real.exp_log hR]
    rfl
  refine ⟨fun R => 2 * (D R * R⁻¹), fun R hR => ?_, 2 * |C| * 216, fun R hR => ?_⟩
  · have hR0 : 0 < R := by linarith
    have h1 : HasDerivAt f (D R) (Real.log R) :=
      (hDd R hR.le).hasDerivAt (Ici_mem_nhds (Real.log_lt_log (by norm_num) hR))
    have h2 := (h1.comp R (Real.hasDerivAt_log hR0.ne')).const_mul 2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hR0] with x hx using hE x hx
  · have hR0 : 0 < R := by linarith
    obtain ⟨-, hint⟩ := hTab K.two_le_N X hX χ hχ R hR0
    have hb := hDb R hR
    rw [hint] at hb
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have he : R * (2 * (D R * R⁻¹)) + 51 / 121 * kappa N ^ 2 =
        2 * (D R - -(17 * (N : ℝ) ^ 4 / (96 * Real.pi ^ 4))) := by
      unfold kappa
      field_simp
      ring
    rw [he, abs_mul, abs_two]
    have hl := log_cube_le (by linarith : (1 : ℝ) ≤ R)
    have hnn : 0 ≤ R⁻¹ * Real.log R ^ 3 :=
      mul_nonneg (inv_nonneg.2 hR0.le) (pow_nonneg (Real.log_nonneg (by linarith)) 3)
    have hC' : C * R⁻¹ * Real.log R ^ 3 ≤ |C| * (216 * R ^ (-(1 / 2 : ℝ))) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) hnn).trans
        (mul_le_mul_of_nonneg_left hl (abs_nonneg C))
    nlinarith

/-- The proposition, for a given cutoff (the existence of a cutoff is the only input not among the
hypotheses). -/
private lemma proof_of_cutoff (hcut : ∃ χ : ℝ → ℝ, IsCutoff χ) (hEnds : M3.Ends.Stmt N ε K)
    (hCmp : M3.Compare.Stmt N ε K) (hAnn : M3.Annulus.Stmt N ε K) (hTab : M3.Table.Integral.Stmt N)
    (hKer : M3.Kernels.Stmt N ε K) (hJoint : M3.Joint.Stmt N ε K)
    (hChart : Facts.Haar.ChartStmt N) : M3.TwoLoop.Stmt N ε K := by
  intro q hq Fd
  refine ⟨fun X hX H χ hχ G S hG =>
    ⟨endpoints hEnds hCmp hJoint hq Fd hX H hχ hG, slope hAnn hTab hq Fd hX H hχ hG⟩, ?_⟩
  obtain ⟨χ, hχ⟩ := hcut
  obtain ⟨hdim, ⟨H⟩⟩ := hChart
  have hN := K.two_le_N
  haveI : Nontrivial (Lie N) := Module.finrank_pos_iff.mp (by
    rw [hdim]
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (by omega)))
  obtain ⟨X, hX⟩ := exists_norm_eq (Lie N) zero_le_one
  obtain ⟨G, S, hG⟩ := hKer q (by omega) Fd X hX.le
  obtain ⟨E', hd, C, hs⟩ := slope hAnn hTab hq Fd hX H hχ hG
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (by have := K.three_le_b; omega : 1 < K.b)
  exact eq_of_slope hb (endpoints hEnds hCmp hJoint hq Fd hX H hχ hG) hd hs

/-- A cutoff of Appendix B exists: the cut-off function of M1 (Definition 6.6, `exists_cutoffSpec`) is one
(`1` on `[0,1]`, `0` on `[2,∞) ⊇ [4,∞)`). -/
private lemma exists_cutoff : ∃ χ : ℝ → ℝ, IsCutoff χ := by
  obtain ⟨χ, hc, h01, h1, h2⟩ := exists_cutoffSpec
  exact ⟨χ, hc, fun s _ => h01 s, h1, fun s hs => h2 s (by linarith)⟩

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Ends.Stmt N ε K) →
    (_root_.YMFlow.M3.Compare.Stmt N ε K) → (_root_.YMFlow.M3.Annulus.Stmt N ε K) →
    (_root_.YMFlow.M3.Table.Integral.Stmt N) → (_root_.YMFlow.M3.Kernels.Stmt N ε K) →
    (_root_.YMFlow.M3.Joint.Stmt N ε K) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) → _root_.YMFlow.M3.TwoLoop.Stmt N ε K :=
  fun _ _ _ hEnds hCmp hAnn hTab hKer hJoint _ _ hHaar =>
    proof_of_cutoff exists_cutoff hEnds hCmp hAnn hTab hKer hJoint hHaar.2.2

end YMFlow.M3.Proofs.TwoLoop
