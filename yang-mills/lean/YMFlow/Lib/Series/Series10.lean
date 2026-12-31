module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep10
public import YMFlow.Lib.OneStep.OneStep11
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.Series.Series10

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.LaplaceRadius.QLip`
- `YMFlow.M2.Proofs.PertConv.SymLA`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

variable {N : ℕ} {ε : ℝ}

theorem norm_piQ_sq_le (K : Construction N ε) {Lc Lf : ℕ+} (f : Link (Torus Lc))
    (D : Field (Torus Lf) (Lie N)) :
    ‖YMFlow.Lib.Torus.piQ K f D‖ ^ 2 ≤ ∑ g ∈ YMFlow.Lib.Taylor.XB K, ‖D (projLink Lf (g.1 + coarseZ K.b (liftPt f.1), g.2))‖ ^ 2 := by
  set h : Link ℤ → ℝ := fun g => ‖D (projLink Lf (g.1 + coarseZ K.b (liftPt f.1), g.2))‖ with hh
  set S : ℝ := ∑ g ∈ YMFlow.Lib.Taylor.XB K, h g ^ 2 with hS
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : ‖YMFlow.Lib.Torus.piQ K f D‖ ≤ Real.sqrt S := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun g => ?_
    have e : ‖YMFlow.Lib.Torus.piQ K f D g‖ = h g.1 := rfl
    rw [e]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun g => h g ^ 2) (fun _ _ => by positivity) g.2
  have h2 : ‖YMFlow.Lib.Torus.piQ K f D‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Real.sq_sqrt hs] at h2
  exact h2

theorem sum_piQ_sq_le (K : Construction N ε) (Lc : ℕ+) (D : Field (Torus (K.fineSide Lc)) (Lie N)) :
    ∑ f : Link (Torus Lc), ‖YMFlow.Lib.Torus.piQ K f D‖ ^ 2 ≤ 4 * (YMFlow.Lib.Taylor.XB K).card * ∑ e, ‖D e‖ ^ 2 := by
  set S2 : ℝ := ∑ e, ‖D e‖ ^ 2 with hS2
  have hy : ∀ g : Link ℤ, ∑ y : Pt (Torus Lc),
      ‖D (projLink (K.fineSide Lc) (g.1 + coarseZ K.b (liftPt y), g.2))‖ ^ 2 ≤ S2 := by
    intro g
    have := Finset.sum_image (f := fun e => ‖D e‖ ^ 2) (s := Finset.univ) (g := fun y : Pt (Torus Lc) =>
      projLink (K.fineSide Lc) (g.1 + coarseZ K.b (liftPt y), g.2))
      (fun y _ y' _ h => coarse_injective K Lc g h)
    exact this.symm.le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
  calc ∑ f : Link (Torus Lc), ‖YMFlow.Lib.Torus.piQ K f D‖ ^ 2
      ≤ ∑ f : Link (Torus Lc), ∑ g ∈ YMFlow.Lib.Taylor.XB K,
          ‖D (projLink (K.fineSide Lc) (g.1 + coarseZ K.b (liftPt f.1), g.2))‖ ^ 2 :=
        Finset.sum_le_sum fun f _ => norm_piQ_sq_le K f D
    _ = ∑ g ∈ YMFlow.Lib.Taylor.XB K, ∑ i : Dir, ∑ y : Pt (Torus Lc),
          ‖D (projLink (K.fineSide Lc) (g.1 + coarseZ K.b (liftPt y), g.2))‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ _g ∈ YMFlow.Lib.Taylor.XB K, ∑ _i : Dir, S2 :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun _ _ => hy g
    _ = 4 * (YMFlow.Lib.Taylor.XB K).card * S2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

variable {N : ℕ} {ε : ℝ}
variable {K : Construction N ε} {r M : ℝ} (hH : YMFlow.Lib.Torus.HqBound K r M)

include hH in
/-- **The second derivative of the likelihood part is Lipschitz**, uniformly in the torus. -/
theorem chiQ_lip {Lc : ℕ+} (B : Field (Torus Lc) (Lie N)) (hB : ‖B‖ < r)
    {A : Field (Torus (K.fineSide Lc)) (Lie N)} (hA : ‖A‖ < r)
    (D : Field (Torus (K.fineSide Lc)) (Lie N)) :
    |iteratedFDeriv ℝ 2 (YMFlow.Lib.Torus.chiQ K B) A ![D, D] -
      iteratedFDeriv ℝ 2 (YMFlow.Lib.Torus.chiQ K (0 : Field (Torus Lc) (Lie N)))
        (0 : Field (Torus (K.fineSide Lc)) (Lie N)) ![D, D]| ≤
      M * (‖A‖ + ‖B‖) * (4 * (YMFlow.Lib.Taylor.XB K).card * ∑ e, ‖D e‖ ^ 2) := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg A) hA
  have h0 : ‖(0 : Field (Torus (K.fineSide Lc)) (Lie N))‖ < r := by simpa using hr
  have h0' : ‖(0 : Field (Torus Lc) (Lie N))‖ < r := by simpa using hr
  rw [YMFlow.Lib.Torus.chiQ_d2 hH B hB hA D, YMFlow.Lib.Torus.chiQ_d2 hH 0 h0' h0 D, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hM : 0 ≤ M := by
    have := (hH (0 : Dir) 0 (Metric.mem_ball_self hr)).2 0 (Nat.zero_le _)
    exact (norm_nonneg _).trans this
  have hterm : ∀ f : Link (Torus Lc),
      |iteratedFDeriv ℝ 2 (YMFlow.Lib.Torus.Hq K f.2) (YMFlow.Lib.Torus.piQ K f A, B f) ![(YMFlow.Lib.Torus.piQ K f D, 0), (YMFlow.Lib.Torus.piQ K f D, 0)] -
        iteratedFDeriv ℝ 2 (YMFlow.Lib.Torus.Hq K f.2)
          (YMFlow.Lib.Torus.piQ K f (0 : Field (Torus (K.fineSide Lc)) (Lie N)), (0 : Field (Torus Lc) (Lie N)) f)
          ![(YMFlow.Lib.Torus.piQ K f D, 0), (YMFlow.Lib.Torus.piQ K f D, 0)]| ≤ M * (‖A‖ + ‖B‖) * ‖YMFlow.Lib.Torus.piQ K f D‖ ^ 2 := by
    intro f
    have hw : (YMFlow.Lib.Torus.piQ K f A, B f) ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) r :=
      YMFlow.Lib.Torus.norm_pair_lt ((YMFlow.Lib.Torus.norm_piQ_apply_le K f A).trans_lt hA) ((norm_le_pi_norm B f).trans_lt hB)
    have key := YMFlow.Lib.Misc.d2_lip (F := YMFlow.Lib.Torus.Hq K f.2) (r := r) (M := M) (fun a ha => (hH f.2 a ha).1)
      (fun a ha => (hH f.2 a ha).2 3 le_rfl) hw (YMFlow.Lib.Torus.piQ K f D, 0)
    have e0 : (YMFlow.Lib.Torus.piQ K f (0 : Field (Torus (K.fineSide Lc)) (Lie N)),
        (0 : Field (Torus Lc) (Lie N)) f) = 0 := by simp
    rw [e0]
    refine key.trans ?_
    have hw' : ‖(YMFlow.Lib.Torus.piQ K f A, B f)‖ ≤ ‖A‖ + ‖B‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · linarith [YMFlow.Lib.Torus.norm_piQ_apply_le K f A, norm_nonneg B]
      · linarith [norm_le_pi_norm B f, norm_nonneg A]
    have hv : ‖((YMFlow.Lib.Torus.piQ K f D, 0) : YMFlow.Lib.Taylor.Cc K × Lie N)‖ = ‖YMFlow.Lib.Torus.piQ K f D‖ := by
      rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
    rw [hv]
    gcongr
  calc ∑ f : Link (Torus Lc), |_|
      ≤ ∑ f : Link (Torus Lc), M * (‖A‖ + ‖B‖) * ‖YMFlow.Lib.Torus.piQ K f D‖ ^ 2 :=
        Finset.sum_le_sum fun f _ => hterm f
    _ = M * (‖A‖ + ‖B‖) * ∑ f : Link (Torus Lc), ‖YMFlow.Lib.Torus.piQ K f D‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_piQ_sq_le K Lc D)
        (mul_nonneg hM (by positivity))

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The terms of the normalized family at `t`, for one point symmetry. -/
theorem dterm_pulled (a : YMFlow.Lib.OneStep.Fam N) (σ : PointSym) (U V : Field ℤ (SU N)) (t : Pt ℤ × Finset (Link ℤ)) :
    (a (YMFlow.Lib.OneStep.Xs σ t.2) ((σ.toSym : Sym ℤ).pull (translate t.1 V)) -
        a (YMFlow.Lib.OneStep.Xs σ t.2) ((σ.toSym : Sym ℤ).pull (translate t.1 U))) =
      dterm a ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V) (YMFlow.Lib.OneStep.Phi σ t) := by
  unfold dterm
  rw [YMFlow.Lib.OneStep.pull_translate_inv, YMFlow.Lib.OneStep.pull_translate_inv]
  rfl

/-- The normalized family of a local action has the same differences. -/
theorem diff_normLT (W : LocalAction N c Cj) {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    (YMFlow.Lib.OneStep.normLT W.toLocalTerms).diff U V = W.diff U V := by
  have hs : ∀ σ : PointSym, Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dterm W.a ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V) (YMFlow.Lib.OneStep.Phi σ t) :=
    fun σ => (YMFlow.Lib.OneStep.Phi σ).summable_iff.2 (summable_dterm W.toLocalTerms (finDiff_pull σ hUV))
  have hterm : ∀ t : Pt ℤ × Finset (Link ℤ),
      (YMFlow.Lib.OneStep.normLT W.toLocalTerms).a t.2 (translate t.1 V) - (YMFlow.Lib.OneStep.normLT W.toLocalTerms).a t.2 (translate t.1 U) =
        (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym,
          dterm W.a ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V) (YMFlow.Lib.OneStep.Phi σ t) := by
    intro t
    rw [YMFlow.Lib.OneStep.normLT_a]
    unfold normalizeFamily
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← dterm_pulled]
    unfold YMFlow.Lib.OneStep.Xs
    ring
  unfold LocalTerms.diff
  rw [tsum_congr hterm, tsum_mul_left, Summable.tsum_finsetSum fun σ _ => hs σ]
  have h1 : ∀ σ : PointSym, ∑' t, dterm W.a ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V)
      (YMFlow.Lib.OneStep.Phi σ t) = W.diff U V := fun σ => by
    rw [(YMFlow.Lib.OneStep.Phi σ).tsum_eq (dterm W.a ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V))]
    exact W.symm (σ.toSym : Sym ℤ) U V hUV
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by rw [card_pointSym]; norm_num), one_mul]
  rfl

/-- The derivative forms of a local action are invariant under the point symmetries, given that local
actions with the same differences have the same derivatives (x.pertstep `PartInit`, second clause). -/
theorem coverForm_symInv_LA
    (hPI : ∀ (c c' : ℝ) (Cj Cj' : ℕ → ℝ) (W : LocalAction N c Cj) (W' : LocalAction N c' Cj'),
      (∀ U V : Field ℤ (SU N), FinDiff U V → W.diff U V = W'.diff U V) →
        ∀ (l : ℕ) (hl : 1 ≤ l), coverForm W.a l hl = coverForm W'.a l hl)
    (W : LocalAction N c Cj) (l : ℕ) (hl : 1 ≤ l) : (coverForm W.a l hl).SymInv := by
  let W' := YMFlow.Lib.OneStep.toLA (YMFlow.Lib.OneStep.normLT W.toLocalTerms) (by rw [YMFlow.Lib.OneStep.normLT_a]; exact YMFlow.Lib.OneStep.ptSym_normalize _)
    (fun X => by rw [YMFlow.Lib.OneStep.normLT_a]; exact YMFlow.Lib.LatticeSym.normalize_one _ X)
  have h := hPI _ _ _ _ W W' (fun U V h => (diff_normLT W h).symm) l hl
  rw [h]
  exact YMFlow.Lib.OneStep.coverForm_normalize_symInv W.toLocalTerms l hl

end YMFlow.Lib.Series
