module

public import YMFlow.M456.Statements.Typical
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.M456.Proofs.TheoremD.Norm
public import YMFlow.M456.Proofs.TheoremD.Prob
public import YMFlow.M456.Proofs.TheoremD.Ana
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# Theorem D (t.typical, 13:56-75)

Lemma 13.1 outside the events `𝒜₁` (a plaquette near the cube is large) and `𝒜₂` (a second derivative of
`H_m - S_m` on the cube is large), and Schur's test. The near plaquettes are those with
`c dist(x,p)/2 ≤ log α`; the threshold for `𝒜₂` is `1/(4n(s+1)⁴ + 1)`, with `s` the side of the cube and
`n = N² - 1`. The estimates hold for every `α ≥ 3`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.TheoremD

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The constants of the inputs, uniform in the flow and the level. -/
structure Inputs (K : Construction N ε) (cL CL cT CT R C0 C4 : ℝ) : Prop where
  cL_pos : 0 < cL
  cT_pos : 0 < cT
  R_nonneg : 0 ≤ R
  C0_pos : 0 < C0
  loc : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
    (e : Link (Torus (F.side m))),
    ∑ f, matOpNorm (M456.blockOf (formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U) e f) ≤
      CL + CL * F.βs m * ∑ p : Plaq (Torus (F.side m)),
        Real.exp (-(cL * (M456.plaqVertDist e.1 p : ℝ))) * absSU (hol U p)
  tail : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), Tail.Body F m hm cT CT
  symm : ∀ m, (Kseq K.params m).IsSymm ∧ (Kseq K.params m).TransInv
  row : ∀ m, YMFlow.Lib.Misc.RowB (Kseq K.params m) R
  abar : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), |F.abar m hm - F.βs m| ≤ C0
  cgm : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)),
    F.cgm m hm U = vHess (F.energyAt m hm) U
  gap : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ
  coord : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), SmoothEnergy.CoordBody F m hm (lieBasis N) 4 C4

theorem exists_inputs (hL : M456.LocalMatrix.Stmt N ε K) (hTor : M2.TorusMoment.Stmt N ε K)
    (hC : M2.Composed.Stmt N ε K) (hK : M2.KmAll.Stmt N ε K) (hT : Tail.Stmt N ε K)
    (hS : SmoothEnergy.Stmt N ε K) :
    ∃ cL CL cT CT R C0 C4 : ℝ, Inputs K cL CL cT CT R C0 C4 := by
  obtain ⟨-, cL, CL, hcL, hL⟩ := hL
  obtain ⟨cT, CT, hcT, hT⟩ := hT
  obtain ⟨-, -, η, ν, _, hη, -, hν, -, hK, -⟩ := hK
  obtain ⟨_, _, -, -, -, -, hTor, -⟩ := hTor
  obtain ⟨C0, hC0, hTor⟩ := hTor 0
  obtain ⟨C6, hC6⟩ := hS.1 1 le_rfl
  obtain ⟨C4, hC4⟩ := hS.2.1 4 (by norm_num)
  have hcl : ∀ m, InClass η ν (Kseq K.params m) := fun m => (hK m 0).1.2.1
  refine ⟨cL, CL, cT, CT, η⁻¹, C0, C4, hcL, hcT, (inv_pos.2 hη).le, hC0, hL, hT,
    fun m => ⟨(hcl m).1, (hcl m).2.1⟩,
    fun m => YMFlow.Lib.Misc.rowB_of_wnorm hν.le (inv_pos.2 hη).le (hcl m).2.2.1, fun F m hm => ?_,
    fun F m hm U => funext fun B => hC.2.1 F m hm U B, fun F m hm => (hC6 F m hm).1,
    fun F m hm => hC4 (lieBasis N) F m hm⟩
  have := (hTor F m hm).2
  simpa using this

/-- The coefficient of `√α log α` and the constant term of the bound of the rows. -/
theorem loc_le {cL CL cT CT R C0 C4 : ℝ} (I : Inputs K cL CL cT CT R C0 C4) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m)))
    (h : ∀ p, cL / 2 * (M456.plaqVertDist e.1 p : ℝ) ≤ Real.log (F.βs m) →
      absSU (hol U p) ≤ Real.log (F.βs m) / Real.sqrt (F.βs m)) :
    ∑ f, matOpNorm (M456.blockOf (formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U) e f) ≤
      |CL| + |CL| * plaqSum (cL / 2) * (Real.sqrt (F.βs m) * Real.log (F.βs m) + 2) := by
  have hα : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hα0 : 0 < F.βs m := by linarith
  have hlam := Lib.Gaussian.one_le_log hα
  have hr0 : 0 < Real.sqrt (F.βs m) := Real.sqrt_pos.2 hα0
  have hκ : 0 < cL / 2 := half_pos I.cL_pos
  have h1 := sum_plaq_le hκ (div_nonneg (by linarith) hr0.le) U e.1 h
  rw [mul_div_cancel₀ cL (two_ne_zero' ℝ), Real.exp_neg, Real.exp_log hα0] at h1
  set W := ∑ p : Plaq (Torus (F.side m)),
    Real.exp (-(cL * (M456.plaqVertDist e.1 p : ℝ))) * absSU (hol U p) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun p _ =>
    mul_nonneg (Real.exp_pos _).le (YMFlow.Lib.Misc.absSU_nonneg' _)
  have hrr : Real.sqrt (F.βs m) * Real.sqrt (F.βs m) = F.βs m := Real.mul_self_sqrt hα0.le
  have e1 : F.βs m * (Real.log (F.βs m) / Real.sqrt (F.βs m) + 2 * (F.βs m)⁻¹) =
      Real.sqrt (F.βs m) * Real.log (F.βs m) + 2 := by
    have : F.βs m * (Real.log (F.βs m) / Real.sqrt (F.βs m)) =
        Real.sqrt (F.βs m) * Real.log (F.βs m) := by
      rw [mul_div_assoc', div_eq_iff hr0.ne']
      linear_combination -Real.log (F.βs m) * hrr
    rw [mul_add, this, mul_left_comm, mul_inv_cancel₀ hα0.ne', mul_one]
  calc _ ≤ CL + CL * F.βs m * W := I.loc F m hm U e
    _ ≤ |CL| + |CL| * (F.βs m * W) := by
        rw [mul_assoc]
        exact add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    _ ≤ |CL| + |CL| * (F.βs m * (plaqSum (cL / 2) *
          (Real.log (F.βs m) / Real.sqrt (F.βs m) + 2 * (F.βs m)⁻¹))) := by gcongr
    _ = _ := by rw [mul_left_comm (F.βs m), e1, ← mul_assoc]

/-- The threshold for `𝒜₂`. -/
def thr (N s : ℕ) : ℝ := (((s : ℝ) + 1) ^ 4 * 4 * Fintype.card (LieIdx N) + 1)⁻¹

theorem thr_pos (N s : ℕ) : 0 < thr N s := by unfold thr; positivity

/-- The constant in the norm bound. -/
def normC (N : ℕ) (cL CL R C0 : ℝ) : ℝ :=
  (Fintype.card (LieIdx N) * (|CL| + |CL| * plaqSum (cL / 2) * 2) + 1 +
      C0 * (Fintype.card (LieIdx N) * R)) +
    Fintype.card (LieIdx N) * (|CL| * plaqSum (cL / 2)) *
      (Real.sqrt (1 + C0) * (1 + Real.log (1 + C0)))

/-- (e.typicalnorm) divided by `ā_m`, outside `𝒜₁ ∪ 𝒜₂` (13:72-74). -/
theorem norm_le {cL CL cT CT R C0 C4 : ℝ} (I : Inputs K cL CL cT CT R C0 C4) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (h3 : 3 ≤ F.abar m hm) (a : Pt (Torus (F.side m))) (s : ℕ)
    (U : Field (Torus (F.side m)) (SU N))
    (hA1 : ∀ x ∈ torusCube a s, ∀ p, cL / 2 * (M456.plaqVertDist x p : ℝ) ≤ Real.log (F.βs m) →
      absSU (hol U p) ≤ Real.log (F.βs m) / Real.sqrt (F.βs m))
    (hA2 : ∀ i j : LinkIdx (F.side m) N, i.1 ∈ internalLinks (torusCube a s) →
      j.1 ∈ internalLinks (torusCube a s) → |secondD (SmoothEnergy.gap F m hm) U i j| ≤ thr N s) :
    matOpNorm (typMat F m hm (internalLinks (torusCube a s)) U) ≤
      normC N cL CL R C0 * Real.log (F.abar m hm) / Real.sqrt (F.abar m hm) := by
  classical
  have hα : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hlam := Lib.Gaussian.one_le_log hα
  have hS0 := plaqSum_nonneg (half_pos I.cL_pos)
  have hR := I.R_nonneg
  have hC0 := I.C0_pos.le
  have hcard : ((Finset.univ.filter fun i : LinkIdx (F.side m) N =>
      i.1 ∈ internalLinks (torusCube a s)).card : ℝ) ≤ ((s : ℝ) + 1) ^ 4 * 4 * Fintype.card (LieIdx N) := by
    exact_mod_cast card_internal_le a s
  have hthr : ((s : ℝ) + 1) ^ 4 * 4 * Fintype.card (LieIdx N) * thr N s ≤ 1 := by
    unfold thr
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hb := norm_bound (X := Fintype.card (LieIdx N) * (|CL| + |CL| * plaqSum (cL / 2) *
        (Real.sqrt (F.βs m) * Real.log (F.βs m) + 2)) + 1 + C0 * (Fintype.card (LieIdx N) * R))
    (u := Fintype.card (LieIdx N) * (|CL| + |CL| * plaqSum (cL / 2) * 2) + 1 +
      C0 * (Fintype.card (LieIdx N) * R)) (v := Fintype.card (LieIdx N) * (|CL| * plaqSum (cL / 2)))
    h3 hα hC0 (I.abar F m hm) (by positivity) (by positivity) (le_of_eq (by ring))
  refine le_trans ?_ hb
  refine matOpNorm_typMat_le F m hm _ U (I.symm m).1 (I.symm m).2 (I.cgm F m hm U) ?_ fun i hi => ?_
  · have : 0 ≤ F.abar m hm := by linarith
    positivity
  · refine (row_le F m hm U (I.gap F m hm) (I.cgm F m hm U) (by linarith) (I.abar F m hm) (I.row m)
      (thr_pos N s).le hcard hA2 i hi (loc_le I F m hm U i.1 (hA1 _ hi.1))).trans ?_
    have : 0 ≤ (F.abar m hm)⁻¹ := inv_nonneg.2 (by linarith)
    gcongr

/-- The constant of the two probabilities, for the rate `q`. -/
def probC (N : ℕ) (cL CT C0 C4 q D : ℝ) : ℝ :=
  16 * plaqSum (cL / 2) * Real.exp ((1 + |CT|) * Real.log (1 + C0)) *
      Real.exp (q * Real.log (1 + C0) ^ 2 + (4 * D + 1 + |CT|) ^ 2 / q) +
    (16 * (4 * (Fintype.card (LieIdx N) : ℝ) + 1)) ^ 6 * |C4| ^ 4 *
      Real.exp (q * Real.log (1 + C0) ^ 2 + (24 * D) ^ 2 / q)

/-- The probability of `𝒜₁ ∪ 𝒜₂` (13:68-70). -/
theorem prob_le {cL CL cT CT R C0 C4 : ℝ} (I : Inputs K cL CL cT CT R C0 C4) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (h3 : 3 ≤ F.abar m hm) (a : Pt (Torus (F.side m))) (s : ℕ) {D q : ℝ} (hD : 1 ≤ D)
    (hs : (s : ℝ) ≤ F.abar m hm ^ D) (hq : 0 < q) (hq1 : q ≤ 1)
    (hqT : q ≤ cT * min 1 (K.c * Real.exp (-1))) :
    F.law m hm ({U : Field (Torus (F.side m)) (SU N) | ∃ x ∈ torusCube a s, ∃ p,
          cL / 2 * (M456.plaqVertDist x p : ℝ) ≤ Real.log (F.βs m) ∧
          Real.log (F.βs m) / Real.sqrt (F.βs m) < absSU (hol U p)} ∪
        {U | ∃ i j : LinkIdx (F.side m) N, i.1 ∈ internalLinks (torusCube a s) ∧
          j.1 ∈ internalLinks (torusCube a s) ∧
          thr N s < |secondD (SmoothEnergy.gap F m hm) U i j|}) ≤
      ENNReal.ofReal (probC N cL CT C0 C4 q D * Real.exp (-(q / 4 * Real.log (F.abar m hm) ^ 2))) := by
  have hα : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hα0 : 0 < F.βs m := by linarith
  have ha0 : 0 < F.abar m hm := by linarith
  have hlam := Lib.Gaussian.one_le_log hα
  have hl := Lib.Gaussian.one_le_log h3
  have hC0 := I.C0_pos.le
  have hab := I.abar F m hm
  have h1 := (log_le_of_abs_sub_le h3 hα hC0 hab).2
  have h2 := (log_le_of_abs_sub_le hα h3 hC0 (by rwa [abs_sub_comm])).2
  have hκ : 0 < cL / 2 := half_pos I.cL_pos
  have hs1 : (s : ℝ) + 1 ≤ 2 * Real.exp (D * Real.log (F.abar m hm)) := by
    have h5 : (1 : ℝ) ≤ Real.exp (D * Real.log (F.abar m hm)) := Real.one_le_exp (by positivity)
    rw [Real.rpow_def_of_pos ha0, mul_comm] at hs
    linarith
  have hcK : 0 ≤ K.c := (F.adm m hm).W.c_pos.le
  have hexp : q * Real.log (F.βs m) ^ 2 ≤ cT * F.βs m *
      min ((Real.log (F.βs m) / Real.sqrt (F.βs m)) ^ 2)
        (F.tau m hm * (Real.log (F.βs m) / Real.sqrt (F.βs m))) :=
    (mul_le_mul_of_nonneg_right hqT (sq_nonneg _)).trans
      (tail_exponent hα I.cT_pos.le hcK (F.adm m hm).tau_bounds.1)
  have hP1 := prob_A1 F m hm (lam := Real.log (F.βs m)) (I.tail F m hm) hκ
    (div_pos (by linarith) (Real.sqrt_pos.2 hα0)) hexp a s
  have hP2 := prob_A2 F m hm (I.coord F m hm) (thr_pos N s) a s
  have hB1 := prob_A1_le (CT := CT) (Nat.cast_nonneg s) hs1 (plaqSum_nonneg hκ) hq (by linarith) h1 h2
    (by linarith)
  have hB2 := prob_A2_le (C4 := C4) (Nat.cast_nonneg s) hs1 (Nat.cast_nonneg (Fintype.card (LieIdx N)))
    hq hq1 (by linarith) h1 hlam
  rw [Real.rpow_def_of_pos hα0, mul_comm (Real.log (F.βs m)) CT] at hP1
  refine (MeasureTheory.measure_union_le _ _).trans ((add_le_add (hP1.trans (ENNReal.ofReal_le_ofReal hB1))
    (hP2.trans (ENNReal.ofReal_le_ofReal hB2))).trans ?_)
  have hS0 := plaqSum_nonneg hκ
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact le_rfl

/-- Theorem D at one level, with constants uniform in the flow. -/
theorem core {cL CL cT CT R C0 C4 : ℝ} (I : Inputs K cL CL cT CT R C0 C4) (hcK : 0 < K.c) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      3 ≤ F.abar m hm → ∀ (a : Pt (Torus (F.side m))) (s : ℕ), (s : ℝ) ≤ F.abar m hm ^ D →
        MeasurableSet {U | C * Real.log (F.abar m hm) / Real.sqrt (F.abar m hm) <
            matOpNorm (typMat F m hm (internalLinks (torusCube a s)) U)} ∧
        F.law m hm {U | C * Real.log (F.abar m hm) / Real.sqrt (F.abar m hm) <
            matOpNorm (typMat F m hm (internalLinks (torusCube a s)) U)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * Real.log (F.abar m hm) ^ 2))) := by
  set q : ℝ := min 1 (cT * min 1 (K.c * Real.exp (-1))) with hq
  have hq0 : 0 < q :=
    lt_min one_pos (mul_pos I.cT_pos (lt_min one_pos (mul_pos hcK (Real.exp_pos _))))
  refine ⟨q / 4, by positivity, fun D hD => ?_⟩
  have hS0 := plaqSum_nonneg (half_pos I.cL_pos)
  have hR := I.R_nonneg
  have hC0 := I.C0_pos.le
  have hlC : 0 ≤ Real.log (1 + C0) := Real.log_nonneg (by linarith)
  have hn : 0 ≤ normC N cL CL R C0 := by unfold normC; positivity
  have hp : 0 ≤ probC N cL CT C0 C4 q D := by unfold probC; positivity
  refine ⟨normC N cL CL R C0 + probC N cL CT C0 C4 q D + 1, by positivity,
    fun F m hm h3 a s hs => ⟨?_, ?_⟩⟩
  · exact (isOpen_lt continuous_const
      (continuous_matOpNorm_typMat F m hm _ (I.cgm F m hm))).measurableSet
  · refine (measure_mono ?_).trans ((prob_le I F m hm h3 a s hD hs hq0 (min_le_left _ _)
      (min_le_right _ _)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)))
    intro U hU
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_and, not_lt] at hcon
    have hle := norm_le I F m hm h3 a s U hcon.1 hcon.2
    have hl := Lib.Gaussian.one_le_log h3
    have h6 : normC N cL CL R C0 * Real.log (F.abar m hm) / Real.sqrt (F.abar m hm) ≤
        (normC N cL CL R C0 + probC N cL CT C0 C4 q D + 1) * Real.log (F.abar m hm) /
          Real.sqrt (F.abar m hm) := by
      gcongr
      linarith
    exact absurd (lt_of_lt_of_le hU (hle.trans h6)) (lt_irrefl _)

/-- A decreasing sequence with last term at least `3` (Theorem B) is at least `3`. -/
theorem three_le_of_dec {M : ℕ} {f : ∀ m, m ≤ M → ℝ} (h3 : 3 ≤ f M le_rfl)
    (hdec : ∀ m (hm : m < M), f (m + 1) hm < f m hm.le) (m : ℕ) (hm : m ≤ M) : 3 ≤ f m hm := by
  induction hm using Nat.decreasingInduction with
  | self => exact h3
  | of_succ k hk ih => linarith [hdec k hk]

/-- **Theorem D** (t.typical, 01:176-182; proof 13:56-75). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M456.LocalMatrix.Stmt N ε K) → (_root_.YMFlow.M2.TheoremB.Stmt N ε K) → (_root_.YMFlow.M2.Exit.Stmt N ε K) → (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) → (_root_.YMFlow.M2.Composed.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.Tail.Stmt N ε K) → (_root_.YMFlow.SmoothEnergy.Stmt N ε K) → _root_.YMFlow.M456.TheoremD.Stmt N ε K := by
  intro N ε K hL hB _ hTor hC hK hT hS θ hθ Cx hCx
  obtain ⟨cL, CL, cT, CT, R, C0, C4, I⟩ := exists_inputs hL hTor hC hK hT hS
  obtain ⟨c, hc, hcore⟩ := core I K.c_pos
  obtain ⟨β₁, hβ⟩ := hB θ hθ Cx hCx
  refine ⟨β₁, fun βss hss δ j βbar hX => ⟨hX.1, hL.1, c, hc, fun D hD => ?_⟩⟩
  obtain ⟨C, hC0, hcore⟩ := hcore D hD
  obtain ⟨-, _, _, -, -, hM⟩ := hβ βss hss δ j βbar hX
  refine ⟨C, hC0, fun β hβ M hlev F hF => ?_⟩
  obtain ⟨hdef, hobs, -, h3, -, hdec⟩ := hM β hβ M hlev F hF
  have h3' := three_le_of_dec (f := fun m hm => F.abar m (hdef m hm)) h3 fun m hm => (hdec m hm).1
  refine ⟨hdef, hobs, h3', fun m hm a s hs _ => ?_⟩
  have h := hcore F m (hdef m hm) (h3' m hm) a s hs
  unfold typMat at h
  exact h

end YMFlow.M456.Proofs.TheoremD
