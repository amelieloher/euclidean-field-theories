module

public import YMFlow.Lib.OneStep.XU1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Lib.OneStep.XS1
import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs07
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus08

/-!
# (e.everyfield) for a local block `κ a_X(θ_x exp(sA))` on `ℤ⁴`

The terms `κ a_X(θ_x exp(sA))` of a family `W : LocalTerms N c₀ C_j`, indexed by `(x, X)`, form the
decomposition `locDecomp W κ s` with the supports `X + x`. A term which depends on a link (read from the
term, `DependsOnLink`) has that link in its support, so the sum of (e.everyfield) is at most M1's
`everyFieldSum`, bounded as in M1 `W_sum_le` (on `ℤ⁴` instead of a torus).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ}

/-- A function depends on a link (read from the function) only if the link lies in a set on which it
depends. -/
theorem mem_of_dependsOnLink {F : Field ℤ (Lie N) → ℝ} {T : Set (Link ℤ)} (hF : DependsOn F T)
    {e : Link ℤ} (h : M2.DependsOnLink F e) : e ∈ T := by
  by_contra he
  obtain ⟨A, A', hAA, hne⟩ := h
  exact hne (hF A A' fun f hf => hAA f fun hfe => he (hfe ▸ hf))

/-- The sum (e.everyfield) with the dependence read from the terms is at most M1's sum with the declared
supports. -/
theorem everyFieldSumFam_le (d : Decomp ℤ N) (A : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ) (j : ℕ) :
    M2.everyFieldSumFam d.term A e R j ≤ everyFieldSum d A e R j := by
  classical
  unfold M2.everyFieldSumFam everyFieldSum
  set g : d.ι → ℝ≥0∞ := fun i =>
    ∑' es : Fin j → Link ℤ, dirDerivSup (d.term i) A (Fin.cons e es : Fin (j + 1) → Link ℤ)
  change ∑' i : {i : d.ι // M2.DependsOnLink (d.term i) e ∧
      ∃ f, M2.DependsOnLink (d.term i) f ∧ R ≤ (ldist e f : ℝ)}, g i.1 ≤
    ∑' i : {i : d.ι // e ∈ d.supp i ∧ ∃ f ∈ d.supp i, R ≤ (ldist e f : ℝ)}, g i.1
  rw [Lib.Series.tsum_subtype_ite, Lib.Series.tsum_subtype_ite]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hP : M2.DependsOnLink (d.term i) e ∧ ∃ f, M2.DependsOnLink (d.term i) f ∧ R ≤ (ldist e f : ℝ)
  · obtain ⟨he, f, hf, hR⟩ := hP
    have hdep : DependsOn (d.term i) (d.supp i : Set (Link ℤ)) := d.dep i
    have hQ : e ∈ d.supp i ∧ ∃ f ∈ d.supp i, R ≤ (ldist e f : ℝ) :=
      ⟨mem_of_dependsOnLink hdep he, f, mem_of_dependsOnLink hdep hf, hR⟩
    rw [if_pos ⟨he, f, hf, hR⟩, if_pos hQ]
  · rw [if_neg hP]
    exact bot_le

variable {c0 : ℝ} {Cj : ℕ → ℝ}

/-- The local block: the terms `κ a_X(θ_x exp(sA))`, `t = (x, X)`, with the supports `X + x`. -/
def locDecomp (W : LocalTerms N c0 Cj) (κ s : ℝ) : Decomp ℤ N where
  ι := Pt ℤ × Finset (Link ℤ)
  term t A := κ * W.a t.2 (translate t.1 (expField (s • A)))
  supp t := shiftLinks t.1 t.2
  dep := by
    intro t A A' hA
    show κ * W.a t.2 (translate t.1 (expField (s • A))) = κ * W.a t.2 (translate t.1 (expField (s • A')))
    congr 1
    apply W.dep t.2
    intro e he
    have hm : (e.1 + t.1, e.2) ∈ (shiftLinks t.1 t.2 : Set (Link ℤ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp he))
    simp only [translate, expField, Pi.smul_apply, hA _ hm]

theorem locDecomp_term (W : LocalTerms N c0 Cj) (κ s : ℝ) (t : Pt ℤ × Finset (Link ℤ))
    (A : Field ℤ (Lie N)) :
    (locDecomp W κ s).term t A = κ * W.a t.2 (translate t.1 (expField (s • A))) := rfl

theorem coverTerms_loc (W : LocalTerms N c0 Cj) (κ s : ℝ) :
    Lib.OneStep.CoverTerms (locDecomp W κ s) κ s
      (fun t => fun V : Field ℤ (SU N) => W.a t.2 (fun y => V (Lib.Misc.tl t.1 y)))
      (fun t => shiftLinks t.1 t.2) where
  term i A := rfl
  supp i := rfl
  dep i := Lib.OneStep.dependsOn_comp (W.a i.2) i.2 (W.dep i.2) (shiftLinks i.1 i.2) (Lib.Misc.tl i.1)
    (fun _ hy => Lib.Torus.shiftLinkMap_mem hy)
  smooth i U := Lib.OneStep.contDiffAt_chart_comp (W.a i.2) i.2 (W.dep i.2) (shiftLinks i.1 i.2)
    (Lib.Misc.tl i.1) (fun _ hy => Lib.Torus.shiftLinkMap_mem hy)
    (fun V => (W.smooth i.2 V).of_le (by exact WithTop.coe_le_coe.2 le_top)) U

theorem locDecomp_smoothSlices (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm)
    (W : LocalTerms N c0 Cj) (κ s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 2) (i : (locDecomp W κ s).ι) :
    SmoothSlices 6 ((locDecomp W κ s).term i) :=
  (Lib.OneStep.CoverTerms.smoothSlices (coverTerms_loc W κ s)) hS hC hs0 hs1 i

/-- (e.everyfield) for the local block, in the form of M1 `W_sum_le`. -/
theorem loc_every (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (W : LocalTerms N c0 Cj)
    (κ s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 2) (A : Field ℤ (Lie N)) (e₁ : Link ℤ) (R' : ℝ)
    (hR : 0 ≤ R') {j : ℕ} (hj : j < 6) :
    M2.everyFieldSumFam (locDecomp W κ s).term A e₁ R' j ≤
      ENNReal.ofReal (|κ| * s ^ (j + 1) * Lib.OneStep.CW c0 Cm 0 j R' (Cj (j + 1))) := by
  classical
  refine (everyFieldSumFam_le _ A e₁ R' j).trans ?_
  set P : Pt ℤ × Finset (Link ℤ) → Prop := fun i => e₁ ∈ shiftLinks i.1 i.2 ∧
    ∃ f ∈ shiftLinks i.1 i.2, R' ≤ (ldist e₁ f : ℝ) with hP
  rw [Lib.Series.everyFieldSum_eq (locDecomp W κ s) A e₁ R' j P (fun i => Iff.rfl)]
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  have hp : 0 ≤ (0 : ℝ) + 4 * (j : ℝ) := by positivity
  have h := coverTerms_loc W κ s
  refine ((Lib.OneStep.CoverTerms.sum_le h) hS hC hs0 hs1 (by omega) 0 le_rfl A e₁ P (fun i => sdiam i.2)
    (fun i => Lib.Graphs.sdiam_shiftLinks_le i.1 i.2)
    (fun i => Finset.card_image_le.trans (Lib.Graphs.card_le_sdiam_int i.2))).trans ?_
  set Mx : ℝ := |κ| * s ^ (j + 1) * Lib.OneStep.Mconst 1 Cm j * ((j + 1 : ℕ) : ℝ) with hMx_def
  have hMx : 0 ≤ Mx := by
    have := Lib.OneStep.Mconst_nonneg (κ := 1) hCm j
    positivity
  set Ψ : Finset (Link ℤ) → ℝ≥0∞ := fun Y => if R' ≤ (sdiam Y : ℝ) then
    ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ ((0 : ℝ) + 4 * (j : ℝ))) * cNorm (W.a Y) Y (j + 1)
      else 0 with hΨ
  have hA : ∀ i : Pt ℤ × Finset (Link ℤ),
      (if (P i ∧ e₁ ∈ shiftLinks i.1 i.2) then
        ENNReal.ofReal (Lib.OneStep.Mconst κ Cm j * (1 + ((sdiam i.2 : ℕ) : ℝ)) ^ ((0 : ℝ) + 4 * (j : ℝ)) *
          s ^ (j + 1)) *
          Lib.OneStep.Dsum (fun V : Field ℤ (SU N) => W.a i.2 (fun y => V (Lib.Misc.tl i.1 y)))
            (shiftLinks i.1 i.2) (j + 1) else 0) ≤
      if e₁ ∈ shiftLinks i.1 i.2 then Ψ i.2 else 0 := by
    intro i
    by_cases hq : P i ∧ e₁ ∈ shiftLinks i.1 i.2
    · rw [if_pos hq, if_pos hq.2, hΨ]
      simp only
      have hdiam : R' ≤ (sdiam i.2 : ℝ) := by
        obtain ⟨⟨he, f, hf, hRf⟩, _⟩ := hq
        exact hRf.trans ((Nat.cast_le.2 (Lib.Torus.ldist_le_sdiam he hf)).trans
          (Nat.cast_le.2 (Lib.Graphs.sdiam_shiftLinks_le i.1 i.2)))
      rw [if_pos hdiam]
      refine (mul_le_mul' le_rfl (Lib.OneStep.Dsum_shift_le W i.1 i.2 (j + 1))).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        have := Lib.OneStep.Mconst_nonneg (κ := κ) hCm j
        positivity)]
      congr 2
      rw [hMx_def, Lib.OneStep.Mconst_abs]
      ring
    · rw [if_neg hq]; exact bot_le
  have hc0 := W.c_pos
  calc _ ≤ ∑' i : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks i.1 i.2 then Ψ i.2 else 0) :=
        ENNReal.tsum_le_tsum hA
    _ = ∑' x : Pt ℤ, ∑' Y : Finset (Link ℤ), (if e₁ ∈ shiftLinks x Y then Ψ Y else 0) :=
        ENNReal.tsum_prod' (f := fun i : Pt ℤ × Finset (Link ℤ) =>
          if e₁ ∈ shiftLinks i.1 i.2 then Ψ i.2 else 0)
    _ ≤ ∑' Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y := Lib.OneStep.swap_shift e₁ Ψ
    _ = ∑' Y : Finset (Link ℤ), (if R' ≤ (sdiam Y : ℝ) then (Y.card : ℝ≥0∞) *
        (ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ ((0 : ℝ) + 4 * (j : ℝ))) *
          cNorm (W.a Y) Y (j + 1)) else 0) := by
        refine tsum_congr fun Y => ?_
        simp only [hΨ]
        split_ifs <;> simp
    _ ≤ _ := by
        refine (Lib.OneStep.Ysum_le W.a (j + 1) hc0 hMx hp hR (W.summable (j + 1))).trans (le_of_eq ?_)
        congr 1
        unfold Lib.OneStep.CW
        rw [hMx_def]
        ring

/-- `exp(-c₀R/2) ≤ exp(-(c₀/2)R/(1 + (log β)²))`. -/
theorem exp_half_le {c0 R' β : ℝ} (hc0 : 0 < c0) (hR : 0 ≤ R') :
    Real.exp (-(c0 * R') / 2) ≤ Real.exp (-((c0 / 2) * R') / (1 + Real.log β ^ 2)) := by
  apply Real.exp_le_exp.2
  have h1 : 0 ≤ c0 * R' := mul_nonneg hc0.le hR
  have h2 : (c0 / 2) * R' / (1 + Real.log β ^ 2) ≤ (c0 * R') / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (Real.log β)]
  have e2 : -(c0 * R') / 2 = -((c0 * R') / 2) := by ring
  have e3 : -((c0 / 2) * R') / (1 + Real.log β ^ 2) = -((c0 / 2) * R' / (1 + Real.log β ^ 2)) := by
    ring
  rw [e2, e3]
  linarith

/-- (e.everyfield) for the local block with the constants `c₀/2` and `max 1 (K Σ|CW_j|)`, when
`|κ| s^{j+1} ≤ Kβ` for `j < 6`. -/
theorem loc_everyFam (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (W : LocalTerms N c0 Cj)
    (κ s β K : ℝ) (hβ : 3 ≤ β) (hs0 : 0 < s) (hs1 : s ≤ 2)
    (hκs : ∀ j : ℕ, j < 6 → |κ| * s ^ (j + 1) ≤ K * β) :
    M2.EveryFieldFam (c0 / 2) (max 1 (K * Lib.OneStep.CWtot c0 Cm Cj)) β (locDecomp W κ s).term := by
  refine ⟨locDecomp_smoothSlices hS hC W κ s hs0 hs1, fun A e R hR j hj => ?_⟩
  refine (loc_every hS hC W κ s hs0 hs1 A e R hR hj).trans (ENNReal.ofReal_le_ofReal ?_)
  have hc0 := W.c_pos
  have hβ1 : (1 : ℝ) ≤ β := by linarith
  set C := max 1 (K * Lib.OneStep.CWtot c0 Cm Cj) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCK : K * Lib.OneStep.CWtot c0 Cm Cj ≤ C := le_max_right _ _
  set E := Real.exp (-((c0 / 2) * R) / (1 + Real.log β ^ 2)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  rw [Lib.OneStep.CW_R]
  have hex := exp_half_le (β := β) hc0 hR
  have hCW := Lib.OneStep.CW_le_tot c0 Cm Cj hj
  have hexp0 : 0 ≤ Real.exp (-(c0 * R) / 2) := (Real.exp_pos _).le
  have hbd : Lib.OneStep.CW c0 Cm 0 j 0 (Cj (j + 1)) * Real.exp (-(c0 * R) / 2) ≤ Lib.OneStep.CWtot c0 Cm Cj * E := by
    by_cases hsg : 0 ≤ Lib.OneStep.CW c0 Cm 0 j 0 (Cj (j + 1))
    · exact mul_le_mul hCW hex hexp0 (Lib.OneStep.CWtot_nonneg _ _ _)
    · push Not at hsg
      exact (mul_nonpos_of_nonpos_of_nonneg hsg.le hexp0).trans
        (mul_nonneg (Lib.OneStep.CWtot_nonneg _ _ _) hE0)
  have hk : 0 ≤ |κ| * s ^ (j + 1) := by positivity
  have hβC : β ≤ β ^ C := Lib.Misc.le_rpow_self hβ1 hC1
  calc |κ| * s ^ (j + 1) * (Lib.OneStep.CW c0 Cm 0 j 0 (Cj (j + 1)) * Real.exp (-(c0 * R) / 2))
      ≤ (K * β) * (Lib.OneStep.CWtot c0 Cm Cj * E) :=
        (mul_le_mul_of_nonneg_left hbd hk).trans
          (mul_le_mul_of_nonneg_right (hκs j hj) (mul_nonneg (Lib.OneStep.CWtot_nonneg _ _ _) hE0))
    _ = (K * Lib.OneStep.CWtot c0 Cm Cj) * β * E := by ring
    _ ≤ C * β ^ C * E := by
        have hβ0 : 0 ≤ β := by linarith
        gcongr

end YMFlow.M2.Proofs.Remainder
