module

public import YMFlow.M1.Proofs.ManySteps.Multi
public import YMFlow.M1.Proofs.ManySteps.Vanish
public import YMFlow.M1.Defs.Cstar
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Series.Series03

/-!
# The pull back of a form by a kernel

`pullK K F (f_1..f_l) = Σ_es Π_s K(e_s,f_s) F(es)`; for `K = J_{m,j}` this is `Form.pullJ`. For a form
`F` of finite weighted norm and fields `B_s` of polynomial growth,
`Σ_es F(es)[(K B_s)(e_s)] = Σ_fs (pullK K F)(fs)[B_s(f_s)]`.
-/

@[expose] public section

noncomputable section

open YMFlow
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

/-- The coefficients of the pull back of a form by a kernel. -/
def pullK (K : Kern) {l : ℕ} (F : Form N l) : Form N l := fun fs =>
  ∑' es : Fin l → Link ℤ, (∏ s, K (es s) (fs s)) • F es

theorem pullJ_eq (p : BlockParams) (m j : ℕ) {l : ℕ} (F : Form N l) :
    F.pullJ p m j = pullK (Jmulti p m j) F := rfl

theorem summable_poly_weight {l : ℕ} {ν : ℝ} (hν : 0 < ν) (F : Form N l) (hF : F.onorm ν ≠ ⊤)
    {K : ℝ} (hK : 0 ≤ K) (Q : ℕ) :
    Summable fun es : Fin l → Link ℤ => ‖F es‖ * (K * (1 + (tupleRadius es : ℝ)) ^ Q) ^ l := by
  obtain ⟨K', hK'⟩ := exp_poly_bound hν hK Q l
  refine Summable.of_nonneg_of_le (fun es => mul_nonneg (ContinuousMultilinearMap.opNorm_nonneg _)
    (pow_nonneg (by positivity) _)) (fun es => ?_) ((Lib.Series.summable_of_onorm_ne_top F hF).mul_left K')
  calc ‖F es‖ * (K * (1 + (tupleRadius es : ℝ)) ^ Q) ^ l
      ≤ ‖F es‖ * (K' * Real.exp (ν * tupleRadius es)) :=
        mul_le_mul_of_nonneg_left (hK' _ (Nat.cast_nonneg _)) (ContinuousMultilinearMap.opNorm_nonneg _)
    _ = K' * (Real.exp (ν * tupleRadius es) * ‖F es‖) := by ring

theorem entry_prod_le {K : Kern} {q : ℕ} {R : ℝ} (hK : RowQ K q R) {l : ℕ} (es fs : Fin l → Link ℤ) :
    |∏ s, K (es s) (fs s)| ≤ (R * (1 + (tupleRadius es : ℝ)) ^ q) ^ l := by
  rw [Finset.abs_prod]
  calc ∏ s, |K (es s) (fs s)| ≤ ∏ _s : Fin l, (R * (1 + (tupleRadius es : ℝ)) ^ q) := by
        refine Finset.prod_le_prod (fun s _ => abs_nonneg _) fun s _ => ?_
        refine (hK.entry_le _ _).trans ?_
        have := hK.nonneg
        gcongr
        exact_mod_cast Lib.Laplace.tupleRadius_ge es s
    _ = _ := by simp

theorem pull_summable {K : Kern} {q : ℕ} {R : ℝ} (hK : RowQ K q R) {l : ℕ} {ν : ℝ} (hν : 0 < ν)
    (F : Form N l) (hF : F.onorm ν ≠ ⊤) (fs : Fin l → Link ℤ) :
    Summable fun es : Fin l → Link ℤ => ‖(∏ s, K (es s) (fs s)) • F es‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun es => ?_)
    (summable_poly_weight hν F hF hK.nonneg q)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (entry_prod_le hK es fs) (ContinuousMultilinearMap.opNorm_nonneg _)

theorem row_abs_sum {K : Kern} {q : ℕ} {R CB : ℝ} (hK : RowQ K q R) (B : Field ℤ (Lie N))
    (hCB : 0 ≤ CB) (hB : ∀ f, ‖B f‖ ≤ CB * (1 + (pdist f.1 0 : ℝ)) ^ q) (e : Link ℤ) :
    Summable (fun f => |K e f| * ‖B f‖) ∧
      ∑' f, |K e f| * ‖B f‖ ≤ CB * R * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨hs, hle⟩ := hK e
  have hb : ∀ f, |K e f| * ‖B f‖ ≤ CB * (|K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q) := by
    intro f
    calc |K e f| * ‖B f‖ ≤ |K e f| * (CB * (1 + (pdist f.1 0 : ℝ)) ^ q) := by gcongr; exact hB f
      _ = _ := by ring
  have hsn : Summable (fun f => |K e f| * ‖B f‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hb (hs.mul_left _)
  refine ⟨hsn, ?_⟩
  calc ∑' f, |K e f| * ‖B f‖ ≤ ∑' f, CB * (|K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q) :=
        Summable.tsum_le_tsum hb hsn (hs.mul_left _)
    _ = CB * ∑' f, |K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q := tsum_mul_left
    _ ≤ CB * (R * (1 + (pdist e.1 0 : ℝ)) ^ q) := by gcongr
    _ = _ := by ring

theorem pull_eval {K : Kern} {q : ℕ} {R CB : ℝ} (hK : RowQ K q R) {l : ℕ} {ν : ℝ} (hν : 0 < ν)
    (F : Form N l) (hF : F.onorm ν ≠ ⊤) (B : Fin l → Field ℤ (Lie N)) (hCB : 0 ≤ CB)
    (hB : ∀ s f, ‖B s f‖ ≤ CB * (1 + (pdist f.1 0 : ℝ)) ^ q) :
    ∑' es : Fin l → Link ℤ, F es (fun s => K.act (B s) (es s)) =
      ∑' fs : Fin l → Link ℤ, (pullK K F fs) (fun s => B s (fs s)) := by
  -- the inner expansion
  have hexp : ∀ es : Fin l → Link ℤ,
      Summable (fun fs : Fin l → Link ℤ => ∏ s, (|K (es s) (fs s)| * ‖B s (fs s)‖)) ∧
      F es (fun s => K.act (B s) (es s)) =
        ∑' fs : Fin l → Link ℤ, (∏ s, K (es s) (fs s)) * F es (fun s => B s (fs s)) := by
    intro es
    exact multi_expand (F es) (fun s f => K (es s) f) (fun s f => B s f)
      (fun s => (row_abs_sum hK (B s) hCB (hB s) (es s)).1)
  -- the joint summability
  set h : (Fin l → Link ℤ) × (Fin l → Link ℤ) → ℝ := fun p =>
    ‖F p.1‖ * ∏ s, (|K (p.1 s) (p.2 s)| * ‖B s (p.2 s)‖) with hh
  have hh0 : 0 ≤ h := fun p => mul_nonneg (ContinuousMultilinearMap.opNorm_nonneg _)
    (Finset.prod_nonneg fun s _ => by positivity)
  have hhs : Summable h := by
    have hsfs : ∀ es : Fin l → Link ℤ, Summable fun fs : Fin l → Link ℤ => h (es, fs) := fun es =>
      ((hexp es).1.mul_left ‖F es‖).congr fun fs => rfl
    refine (summable_prod_of_nonneg hh0).2 ⟨hsfs, ?_⟩
    refine Summable.of_nonneg_of_le (fun es => tsum_nonneg fun fs => hh0 (es, fs)) (fun es => ?_)
      (summable_poly_weight hν F hF (mul_nonneg hCB hK.nonneg) q)
    simp only [hh]
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (ContinuousMultilinearMap.opNorm_nonneg _)
    have hsx : ∀ s, Summable fun f => |(|K (es s) f| * ‖B s f‖)| := fun s =>
      ((row_abs_sum hK (B s) hCB (hB s) (es s)).1).congr fun f =>
        (abs_of_nonneg (by positivity)).symm
    have hps := (pi_prod_tsum l (fun s f => |K (es s) f| * ‖B s f‖) hsx).2
    rw [← hps]
    calc ∏ s, ∑' f, |K (es s) f| * ‖B s f‖
        ≤ ∏ _s : Fin l, (CB * R * (1 + (tupleRadius es : ℝ)) ^ q) := by
          refine Finset.prod_le_prod (fun s _ => tsum_nonneg fun f => by positivity) fun s _ => ?_
          refine (row_abs_sum hK (B s) hCB (hB s) (es s)).2.trans ?_
          have := hK.nonneg
          gcongr
          exact_mod_cast Lib.Laplace.tupleRadius_ge es s
      _ = _ := by simp
  have hg : Summable (Function.uncurry fun (es fs : Fin l → Link ℤ) =>
      (∏ s, K (es s) (fs s)) * F es (fun s => B s (fs s))) := by
    refine Summable.of_norm_bounded hhs fun p => ?_
    simp only [Function.uncurry, hh, Real.norm_eq_abs, abs_mul]
    rw [Finset.abs_prod]
    calc (∏ s, |K (p.1 s) (p.2 s)|) * |F p.1 (fun s => B s (p.2 s))|
        ≤ (∏ s, |K (p.1 s) (p.2 s)|) * (‖F p.1‖ * ∏ s, ‖B s (p.2 s)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          rw [← Real.norm_eq_abs]
          exact (F p.1).le_opNorm _
      _ = ‖F p.1‖ * ∏ s, (|K (p.1 s) (p.2 s)| * ‖B s (p.2 s)‖) := by
          rw [Finset.prod_mul_distrib]; ring
  calc ∑' es : Fin l → Link ℤ, F es (fun s => K.act (B s) (es s))
      = ∑' es : Fin l → Link ℤ, ∑' fs : Fin l → Link ℤ,
          (∏ s, K (es s) (fs s)) * F es (fun s => B s (fs s)) := tsum_congr fun es => (hexp es).2
    _ = ∑' fs : Fin l → Link ℤ, ∑' es : Fin l → Link ℤ,
          (∏ s, K (es s) (fs s)) * F es (fun s => B s (fs s)) := (Summable.tsum_comm hg).symm
    _ = _ := by
        refine tsum_congr fun fs => ?_
        unfold pullK
        rw [cmlm_tsum_apply (pull_summable hK hν F hF fs)]
        refine tsum_congr fun es => ?_
        rw [smul_apply, smul_eq_mul]

end YMFlow.M1.ManySteps
