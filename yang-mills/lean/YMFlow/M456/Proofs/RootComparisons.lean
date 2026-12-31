module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Statements.Typical
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M456.Proofs.RootComparisons.MatL2
public import YMFlow.M456.Proofs.RootComparisons.DerivL3
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Misc.Misc10

/-!
# x.rootcomparisons (13:219-240): the three comparisons

(e.rootcurl) from the decomposition of the tree gauge (`rootcurl_L3`), (e.rootderivative) from the pointwise
bound of the derivative (`rootderiv_L3`), (e.rootmatrix) from the pointwise decomposition of the block of
`α⁻¹cgm_m(U^♮)` (`mat_L2`); here the constants: `α⁻¹ ≤ α^{-1/2}`, the side bound `e^{-νL/2} ≤ Cα^{-1/2}`
(Statement 2.13), the decay of `K_m` (l.km (ii)) and the sum of the weights of (e.farterms).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456 MeasureTheory

variable {N : ℕ}

private theorem inv_le_rpow {α : ℝ} (h : 1 ≤ α) : α⁻¹ ≤ α ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

private theorem sqrt_mul_sq_rpow {α : ℝ} (h : 0 < α) :
    Real.sqrt α * (α ^ (-(1 / 2 : ℝ))) ^ 2 = α ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_add h]
  congr 1
  push_cast
  ring

/-- `y e^{-ay} ≤ 1/a`. -/
private theorem mul_exp_neg_le {a y : ℝ} (ha : 0 < a) :
    y * Real.exp (-(a * y)) ≤ 1 / a := by
  have h1 : a * y ≤ Real.exp (a * y) := by linarith [Real.add_one_le_exp (a * y)]
  have h2 : a * y * Real.exp (-(a * y)) ≤ 1 := by
    calc a * y * Real.exp (-(a * y)) ≤ Real.exp (a * y) * Real.exp (-(a * y)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ ha]
  linarith

/-- The side bound: `L ≥ e^{(α/2 - A)/κ}` gives `e^{-νL/2} ≤ Cα^{-1/2}` for `α ≥ 1`. -/
private theorem side_exp_le {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 1 ≤ α → ∀ x : ℝ, Real.exp ((α / 2 - A) / κ) ≤ x →
      Real.exp (-(ν * x / 2)) ≤ C * α ^ (-(1 / 2 : ℝ)) := by
  set E := Real.exp (A / κ) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨4 * κ * E / ν, by positivity, fun α hα x hx => ?_⟩
  have hα0 : 0 < α := by linarith
  have h1 : α / (2 * κ) * E⁻¹ ≤ x := by
    have e : Real.exp ((α / 2 - A) / κ) = Real.exp (α / (2 * κ)) * E⁻¹ := by
      rw [hE, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e] at hx
    refine le_trans ?_ hx
    gcongr
    linarith [Real.add_one_le_exp (α / (2 * κ))]
  have hy0 : 0 < ν * (α / (2 * κ) * E⁻¹) / 2 := by positivity
  have hy : ν * (α / (2 * κ) * E⁻¹) / 2 ≤ ν * x / 2 := by gcongr
  have h2 : Real.exp (-(ν * x / 2)) ≤ 1 / (ν * x / 2) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (lt_of_lt_of_le hy0 hy)
      (by linarith [Real.add_one_le_exp (ν * x / 2)])
  have h3 : 1 / (ν * x / 2) ≤ 1 / (ν * (α / (2 * κ) * E⁻¹) / 2) := one_div_le_one_div_of_le hy0 hy
  have e2 : 1 / (ν * (α / (2 * κ) * E⁻¹) / 2) = 4 * κ * E / ν * α⁻¹ := by
    field_simp
    ring
  refine h2.trans (h3.trans ?_)
  rw [e2]
  exact mul_le_mul_of_nonneg_left (inv_le_rpow hα) (by positivity)

/-- Links of `Y_r` have distance at most `2r`. -/
private theorem ldist_le {r : ℕ} {e e' : Link ℤ} (he : InBox r e) (he' : InBox r e') :
    ldist e e' ≤ 2 * r := by
  unfold ldist pdist
  refine Finset.sup_le fun i _ => ?_
  have h1 := he.1 i
  have h2 := he'.1 i
  simp only [Pi.zero_apply, sub_zero] at h1 h2
  change (e.1 i - e'.1 i).natAbs ≤ 2 * r
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  omega

/-- `Σ_k |e'_k - e_k| ≤ 4|e - e'|`. -/
private theorem sum_natAbs_le_ldist (e e' : Link ℤ) :
    (∑ k, ((e'.1 k - e.1 k).natAbs : ℝ)) ≤ 4 * (ldist e e' : ℝ) := by
  have h : ∀ k : Dir, ((e'.1 k - e.1 k).natAbs : ℝ) ≤ ldist e e' := by
    intro k
    have : (e'.1 k - e.1 k).natAbs ≤ ldist e e' := by
      unfold ldist pdist
      rw [← Int.natAbs_neg, neg_sub]
      exact Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - e'.1 i)) (Finset.mem_univ k)
    exact_mod_cast this
  refine (Finset.sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The bound of the kernel times the length of the transport. -/
private theorem kern_mul_sum_le {Ck ν k0 : ℝ} (hν : 0 < ν) (hCk : 0 ≤ Ck) {e e' : Link ℤ}
    (hk : |k0| ≤ Ck * Real.exp (-(3 * ν * (ldist e e' : ℝ)))) :
    |k0| * (∑ k, ((e'.1 k - e.1 k).natAbs : ℝ)) ≤ 4 * Ck / (3 * ν) := by
  have h1 := sum_natAbs_le_ldist e e'
  have h2 := mul_exp_neg_le (a := 3 * ν) (y := (ldist e e' : ℝ)) (by positivity)
  have h3 : 0 ≤ ∑ k, ((e'.1 k - e.1 k).natAbs : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc |k0| * (∑ k, ((e'.1 k - e.1 k).natAbs : ℝ))
      ≤ (Ck * Real.exp (-(3 * ν * (ldist e e' : ℝ)))) * (4 * (ldist e e' : ℝ)) :=
        mul_le_mul hk h1 h3 (mul_nonneg hCk (Real.exp_pos _).le)
    _ = 4 * Ck * ((ldist e e' : ℝ) * Real.exp (-(3 * ν * (ldist e e' : ℝ)))) := by ring
    _ ≤ 4 * Ck * (1 / (3 * ν)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * Ck / (3 * ν) := by ring

/-- The constants of (e.rootmatrix). -/
private theorem mat_arith {α a n CE CL S Sw C6 P0 X k0 D Y sN r : ℝ} (hα : 1 ≤ α) (ha : α⁻¹ ≤ a)
    (hCL : 0 ≤ CL) (hS : 0 ≤ S) (hSw : S ≤ Sw) (hC6 : 0 ≤ C6) (hP00 : 0 ≤ P0) (hP0 : P0 ≤ X * a)
    (hD : 0 ≤ D) (hkD : |k0| * D ≤ Y) (hsN : 0 ≤ sN) (hr : 0 ≤ r) :
    α⁻¹ * (n ^ 4 * |CE|) + α⁻¹ * (CL + CL * α * (S * (C6 * a))) +
        n ^ 2 * (P0 + 2 * |k0| * sN * (D * (C6 * r * a))) ≤
      (n ^ 4 * |CE| + CL + CL * Sw * C6 + n ^ 2 * X + n ^ 2 * 2 * sN * Y * C6) * (1 + r) * a := by
  have hα0 : 0 < α := by linarith
  have ha0 : 0 ≤ a := le_trans (inv_nonneg.2 hα0.le) ha
  have e : α⁻¹ * (CL + CL * α * (S * (C6 * a))) = α⁻¹ * CL + CL * S * C6 * a := by
    field_simp
  rw [e]
  have t1 : α⁻¹ * (n ^ 4 * |CE|) ≤ n ^ 4 * |CE| * a := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha (by positivity)
  have t2 : α⁻¹ * CL ≤ CL * a := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha hCL
  have t3 : CL * S * C6 * a ≤ CL * Sw * C6 * a := by gcongr
  have t4 : n ^ 2 * P0 ≤ n ^ 2 * X * a := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP0 (by positivity)
  have t5 : n ^ 2 * (2 * |k0| * sN * (D * (C6 * r * a))) ≤ n ^ 2 * 2 * sN * Y * C6 * r * a := by
    have : n ^ 2 * (2 * |k0| * sN * (D * (C6 * r * a))) = (n ^ 2 * 2 * sN) * (|k0| * D) * (C6 * r * a) := by
      ring
    rw [this]
    have h := mul_le_mul_of_nonneg_left hkD (by positivity : 0 ≤ n ^ 2 * 2 * sN)
    calc (n ^ 2 * 2 * sN) * (|k0| * D) * (C6 * r * a) ≤ (n ^ 2 * 2 * sN) * Y * (C6 * r * a) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = n ^ 2 * 2 * sN * Y * C6 * r * a := by ring
  have hY : 0 ≤ Y := le_trans (mul_nonneg (abs_nonneg _) hD) hkD
  have hXa : 0 ≤ X * a := le_trans hP00 hP0
  have hSw0 : 0 ≤ Sw := hS.trans hSw
  have hA0 : 0 ≤ (n ^ 4 * |CE| + CL + CL * Sw * C6) * a + n ^ 2 * (X * a) := by positivity
  have hB0 : 0 ≤ n ^ 2 * 2 * sN * Y * C6 * a := by positivity
  rw [mul_add]
  nlinarith [mul_nonneg hA0 hr]

/-- (e.rootcurl) at a level, from the tree decomposition and (e.sixth). -/
private theorem curl_level (hN : 0 < N) (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) (hT : Sixth.TreeClaims N) {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))}
    {α C6 : ℝ} (hα : 0 < α) (hC6 : 0 ≤ C6)
    (hsix : ∀ p : Plaq (Torus L), LpLe μ 6 (fun U => absSU (hol U p)) (C6 * α ^ (-(1 / 2 : ℝ))))
    (z : Pt (Torus L)) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < (L : ℕ)) {e : Link ℤ} (he : InBox r e) :
    LpLe μ 3 (fun U => ‖rootedLink α z r U (linkAt z e) -
        ((rootDecomp z e.1 e.2).map fun s => (s.2 : ℝ) • rootedPlaq α z r U s.1).sum‖)
      (9 * (Cpr N * N) * C6 ^ 2 * (r : ℝ) ^ 2 * α ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨hlen, hs, hdec⟩ := (hT.1 L z r hr hL).2.2.2.2 e he
  have h := rootcurl_L3 hN hconj (μ := μ) (α := α) (by positivity) hsix z r (linkAt z e) (rootDecomp z e.1 e.2)
    (3 * r) hlen hdec fun s hsl => (hs s hsl).2
  refine LpLe.mono_bound h (le_of_eq ?_)
  have e1 := sqrt_mul_sq_rpow hα
  push_cast
  calc Real.sqrt α * (Cpr N * N) * (3 * (r : ℝ) * (C6 * α ^ (-(1 / 2 : ℝ)))) ^ 2
      = 9 * (Cpr N * N) * C6 ^ 2 * (r : ℝ) ^ 2 * (Real.sqrt α * (α ^ (-(1 / 2 : ℝ))) ^ 2) := by ring
    _ = _ := by rw [e1]

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M456.Sixth.Stmt N ε K) →
    (_root_.YMFlow.M456.LocalMatrix.Stmt N ε K) → (_root_.YMFlow.M2.Composed.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.SmoothEnergy.Stmt N ε K) →
    (_root_.YMFlow.Side.Stmt N ε K) → (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Hinv.Stmt N ε K) →
    _root_.YMFlow.M456.RootComparisons.Stmt N ε K := by
  intro N ε K hSix hLM hComp hKm hSE hSide hSU hHinv
  have hN : 0 < N := by have := K.two_le_N; omega
  -- `|gVg⁻¹| = |V|` (Statement 2.8): `U^♮(p)` is conjugate to `U(p)` (13:234)
  have hconj := (hSU K.two_le_N).2.1
  obtain ⟨hTree, hSixB⟩ := hSix
  obtain ⟨-, cL, CL, hcL, hLMb⟩ := hLM
  obtain ⟨hMix, hCoord, -⟩ := hSE
  obtain ⟨CE, hCE⟩ := hCoord 2 (by norm_num)
  obtain ⟨C1, hC1⟩ := hMix 1 le_rfl
  obtain ⟨-, -, c, ν, Ck, hc, -, hν, hCk, hbody, -⟩ := hKm
  have hκ : 0 < kappa N := by unfold kappa; positivity
  obtain ⟨Cs, hCs, hside⟩ := side_exp_le hκ hν (K.βstar + kappa N * Real.log K.b)
  intro θ hθ Cx hCx
  obtain ⟨C6, hC6, hB⟩ := hSixB θ hθ Cx hCx
  set n : ℝ := (Fintype.card (LieIdx N) : ℝ)
  set Sw : ℝ := 16 * Real.exp cL * YMFlow.Lib.Graphs.B1 (cL / 4) ^ 4
  set Ccurl : ℝ := 9 * (Cpr N * N) * C6 ^ 2
  set Cder : ℝ := 17 * (Cpr N * N) * C6
  set Cmat : ℝ := n ^ 4 * |CE| + |CL| + |CL| * Sw * C6 + n ^ 2 * (c⁻¹ * Cs) +
    n ^ 2 * 2 * Real.sqrt N * (4 * Ck / (3 * ν)) * C6
  have hCpr : 0 ≤ Cpr N * N := mul_nonneg Cpr_nonneg (Nat.cast_nonneg N)
  have hSw : 0 ≤ Sw := by
    have := YMFlow.Lib.Graphs.B1_nonneg (cL / 4)
    positivity
  have hCcurl : 0 ≤ Ccurl := by positivity
  have hCder : 0 ≤ Cder := by positivity
  have hCmat : 0 ≤ Cmat := by positivity
  refine ⟨Ccurl + Cder + Cmat + 1, by positivity, fun βss => ?_⟩
  intro δ j βbar hx β hβ M hM Fl hFl m hmM
  obtain ⟨hm, hb1, hb2⟩ := hB βss δ j βbar hx β hβ M hM Fl hFl m hmM
  refine ⟨hm, fun z r hr hL20 => ?_⟩
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  have hL4 : 4 * r < ((Fl.side m : ℕ+) : ℕ) := by omega
  set α := Fl.βs m with hαdef
  have hα1 : 1 ≤ α := by have := YMFlow.Lib.Misc.three_le_beta hm; linarith
  have hα0 : 0 < α := by linarith
  set a := α ^ (-(1 / 2 : ℝ)) with hadef
  have ha0 : 0 < a := Real.rpow_pos_of_pos hα0 _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine ⟨fun e he => ?_, fun e' q b he' hq => ?_, fun e e' he he' => ?_⟩
  · -- (e.rootcurl)
    refine LpLe.mono_bound (curl_level hN hconj hTree hα0 hC6.le hb1 z hr hL4 he) ?_
    have : Ccurl ≤ Ccurl + Cder + Cmat + 1 := by linarith
    gcongr
  · -- (e.rootderivative)
    have h := rootderiv_L3 hN hconj (μ := Fl.law m hm) hTree hr hL4 z hq he' b (B := C6 * a) (B' := C6 * r * a)
      (by positivity) (by positivity) (hb1 _) fun f hf => ((hb2 z r hr hL4).1 f hf).1
    refine LpLe.mono_bound h ?_
    have h1 : Cpr N * N * ((8 * r + 1) * (C6 * a) + 8 * (C6 * r * a)) ≤ Cder * (1 + r) * a := by
      have : Cpr N * N * ((8 * r + 1) * (C6 * a) + 8 * (C6 * r * a)) =
          (Cpr N * N) * C6 * a * (16 * r + 1) := by ring
      rw [this]
      have : Cder * (1 + r) * a = (Cpr N * N) * C6 * a * (17 * (1 + r)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h1.trans ?_
    have : Cder ≤ Ccurl + Cder + Cmat + 1 := by linarith
    gcongr
  · -- (e.rootmatrix)
    have hH : GaugeInv (Fl.energyAt m hm) := (hHinv.2 Fl m hm).2.2.1
    have hLM' : ∀ (U : Field (Torus (Fl.side m)) (SU N)) (e : Link (Torus (Fl.side m))),
        ∑ f, matOpNorm (blockOf (formMat (vHess (Fl.S m hm) U) - Fl.βs m • Fl.Ktransported m U) e f) ≤
          |CL| + |CL| * Fl.βs m * ∑ p : Plaq (Torus (Fl.side m)),
            Real.exp (-(cL * (plaqVertDist e.1 p : ℝ))) * absSU (hol U p) := by
      intro U x
      refine (hLMb Fl m hm U x).trans (add_le_add (le_abs_self _) ?_)
      have h0 : 0 ≤ ∑ p : Plaq (Torus (Fl.side m)),
          Real.exp (-(cL * (plaqVertDist x.1 p : ℝ))) * absSU (hol U p) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hα0.le) h0
    have hcls := (hbody m 0).1.2.1
    have hdec := (hbody m 0).1.2.2.1 e e'
    have hW : YMFlow.Lib.OneStep.WRow (Kseq K.params m) ν c⁻¹ :=
      YMFlow.Lib.OneStep.wrow_of_wnorm (inv_nonneg.2 hc.le) hcls.2.2.1
    have hld := ldist_le he he'
    have hd2 : 2 * ldist e e' ≤ ((Fl.side m : ℕ+) : ℕ) := by omega
    have hper := perKern_linkAt hcls.2.1 hν.le hW z e e' hd2
    have hS := hSide Fl m hm
    have hsd := hside α hα1 (((Fl.side m : ℕ+) : ℕ) : ℝ) (by
      have := hS.2.2.trans hS.2.1
      rwa [sub_sub] at this)
    have hP0 : Real.exp (-(ν * (((Fl.side m : ℕ+) : ℕ) : ℝ) / 2)) * c⁻¹ ≤ c⁻¹ * Cs * a := by
      calc Real.exp (-(ν * (((Fl.side m : ℕ+) : ℕ) : ℝ) / 2)) * c⁻¹ ≤ Cs * a * c⁻¹ :=
            mul_le_mul_of_nonneg_right hsd (inv_nonneg.2 hc.le)
        _ = c⁻¹ * Cs * a := by ring
    have h := mat_L2 hN hconj Fl m hm hH (hC1 Fl m hm).1 (hComp.2.1 Fl m hm) (abs_nonneg CL) hLM' hα1
      (hCE (lieBasis N) Fl m hm) z hL4 he he' (B := C6 * a) (B' := C6 * r * a)
      (P0 := Real.exp (-(ν * (((Fl.side m : ℕ+) : ℕ) : ℝ) / 2)) * c⁻¹) (k0 := Kseq K.params m e e')
      (by positivity) (by positivity) (by positivity) hb1 (fun f hf => ((hb2 z r hr hL4).1 f hf).1) hper
    refine LpLe.mono_bound h ?_
    have hS0 : 0 ≤ ∑ p : Plaq (Torus (Fl.side m)),
        Real.exp (-(cL * (plaqVertDist (linkAt z e).1 p : ℝ))) :=
      Finset.sum_nonneg fun p _ => (Real.exp_pos _).le
    have hD : 0 ≤ ∑ k, ((e'.1 k - e.1 k).natAbs : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine (mat_arith hα1 (inv_le_rpow hα1) (abs_nonneg CL) hS0 (sum_exp_plaqVertDist_le hcL _) hC6.le
      (by positivity) hP0 hD (kern_mul_sum_le hν hCk.le hdec) (Real.sqrt_nonneg _) hr0).trans ?_
    have : Cmat ≤ Ccurl + Cder + Cmat + 1 := by linarith
    gcongr

end YMFlow.M456.Proofs.RootComparisons
