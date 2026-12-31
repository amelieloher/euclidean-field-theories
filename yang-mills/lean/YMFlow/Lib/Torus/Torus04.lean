module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.Heat
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Torus.Torus04

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Vertices.TorusSum`
- `YMFlow.M3.Proofs.Spin.FourB`
- `YMFlow.M2.Proofs.HeatOps.PerBase`
- `YMFlow.M2.Proofs.Image.PartOne`
- `YMFlow.M2.Proofs.LaplaceRadius.QPart`
- `YMFlow.M2.Proofs.Vertices.GSmooth`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}
variable {c : ℝ} {Cj : ℕ → ℝ}

theorem Wf_one (x : Pt (Torus L)) (A : Field (Torus L) (Lie N)) :
    YMFlow.Lib.SUChart.W_DerivNorm L x (expField ((0 : ℝ) • A)) = 1 := by
  funext e
  simp [YMFlow.Lib.SUChart.W_DerivNorm, translate, periodic, expField, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Filter Topology
open YMFlow
variable {ι : Type*}

theorem norm_prod_Ld_le (d : Dir → ℝ) {m : ℕ} (v : Fin m → Dir → ℝ) :
    ‖∏ j, (Ld d (v j) : ℂ)‖ ≤ (4 * ‖d‖) ^ m * ∏ j, ‖v j‖ := by
  rw [norm_prod]
  calc ∏ j, ‖(Ld d (v j) : ℂ)‖ ≤ ∏ j, (4 * ‖d‖ * ‖v j‖) :=
        Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => by
          rw [Complex.norm_real]
          exact ((Ld d).le_opNorm (v j)).trans (mul_le_mul_of_nonneg_right (norm_Ld_le d) (norm_nonneg _))
    _ = (4 * ‖d‖) ^ m * ∏ j, ‖v j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_Ld_apply_le (d k : Dir → ℝ) : ‖(Ld d k : ℂ)‖ ≤ 4 * ‖d‖ * ‖k‖ := by
  rw [Complex.norm_real]
  exact ((Ld d).le_opNorm k).trans (mul_le_mul_of_nonneg_right (norm_Ld_le d) (norm_nonneg _))

/-- The moment terms `c_iΠ_j(v_j·d_i)(k·d_i)^n` are summable. -/
theorem summable_mom (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    {m : ℕ} (v : Fin m → Dir → ℝ) (n : ℕ) (k : Dir → ℝ) :
    Summable fun i => c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n := by
  refine Summable.of_norm_bounded (((summable_w c d hc (m + n)).mul_right ((∏ j, ‖v j‖) * ‖k‖ ^ n))) fun i => ?_
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖c i‖ * ‖∏ j, (Ld (d i) (v j) : ℂ)‖ * ‖(Ld (d i) k : ℂ)‖ ^ n
      ≤ ‖c i‖ * ((4 * ‖d i‖) ^ m * ∏ j, ‖v j‖) * (4 * ‖d i‖ * ‖k‖) ^ n := by
        gcongr
        · exact norm_prod_Ld_le _ _
        · exact norm_Ld_apply_le _ _
    _ = ‖c i‖ * (4 * ‖d i‖) ^ (m + n) * ((∏ j, ‖v j‖) * ‖k‖ ^ n) := by ring

theorem ph_sub_Rq (z : ℂ) (x : ℝ) (q : ℕ) :
    ph z x - z * Rq q (-x) = ∑ n ∈ Finset.range q, ((-Complex.I) ^ n / (n.factorial : ℂ)) * (z * (x : ℂ) ^ n) := by
  unfold ph Rq
  have h : Complex.I * ((-x : ℝ) : ℂ) = -(Complex.I * x) := by push_cast; ring
  rw [h, mul_sub, mul_comm (Complex.exp _) z, sub_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show -(Complex.I * x) = (-Complex.I) * x by ring, mul_pow]
  ring

/-- The Taylor polynomial of order `q` of the `m`-th derivative of `g`, as moments. -/
theorem tsum_taylor (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    {m : ℕ} (v : Fin m → Dir → ℝ) (q : ℕ) (k : Dir → ℝ) :
    ∑' i, (∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * (ph (c i) (Ld (d i) k) - c i * Rq q (-(Ld (d i) k)))) =
      ∑ n ∈ Finset.range q, ((-Complex.I) ^ m * ((-Complex.I) ^ n / (n.factorial : ℂ))) *
        ∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n := by
  have h1 : ∀ i, (∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * (ph (c i) (Ld (d i) k) -
      c i * Rq q (-(Ld (d i) k)))) = ∑ n ∈ Finset.range q, ((-Complex.I) ^ m *
        ((-Complex.I) ^ n / (n.factorial : ℂ))) * (c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n) := by
    intro i
    rw [ph_sub_Rq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp only [h1]
  rw [Summable.tsum_finsetSum fun n _ => (summable_mom c d hc v n k).mul_left _]
  exact Finset.sum_congr rfl fun n _ => tsum_mul_left

theorem norm_remterm_le (c : ι → ℂ) (d : ι → Dir → ℝ) {m : ℕ} (v : Fin m → Dir → ℝ) (q : ℕ)
    (k : Dir → ℝ) (i : ι) :
    ‖(∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * (c i * Rq q (-(Ld (d i) k))))‖ ≤
      ‖c i‖ * (4 * ‖d i‖) ^ (m + q) * ((∏ j, ‖v j‖) * ‖k‖ ^ q) := by
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  have hR : ‖Rq q (-(Ld (d i) k))‖ ≤ (4 * ‖d i‖ * ‖k‖) ^ q := by
    refine (norm_Rq_le q _).trans (pow_le_pow_left₀ (abs_nonneg _) ?_ q)
    rw [abs_neg, ← Real.norm_eq_abs]
    exact ((Ld (d i)).le_opNorm k).trans (mul_le_mul_of_nonneg_right (norm_Ld_le _) (norm_nonneg _))
  calc ‖∏ j, (Ld (d i) (v j) : ℂ)‖ * (‖c i‖ * ‖Rq q (-(Ld (d i) k))‖)
      ≤ ((4 * ‖d i‖) ^ m * ∏ j, ‖v j‖) * (‖c i‖ * (4 * ‖d i‖ * ‖k‖) ^ q) := by
        gcongr
        exact norm_prod_Ld_le _ _
    _ = ‖c i‖ * (4 * ‖d i‖) ^ (m + q) * ((∏ j, ‖v j‖) * ‖k‖ ^ q) := by ring

theorem summable_remterm (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    {m : ℕ} (v : Fin m → Dir → ℝ) (q : ℕ) (k : Dir → ℝ) :
    Summable fun i => ‖(∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * (c i * Rq q (-(Ld (d i) k))))‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_remterm_le c d v q k)
    ((summable_w c d hc (m + q)).mul_right ((∏ j, ‖v j‖) * ‖k‖ ^ q))

theorem summable_norm_term (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (m : ℕ) (k : Dir → ℝ) :
    Summable fun i => ‖iteratedFDeriv ℝ m (fun k => ph (c i) (Ld (d i) k)) k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_iteratedFDeriv_term_le _ _ _ _)
    (summable_w c d hc m)

/-- **`‖D^m(g - Q)(k)‖ ≤ B|k|^{p-m}`**. -/
theorem symbol_bound (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (Q : (Dir → ℝ) → ℂ) (hQs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) (p : ℕ)
    (hQ : ∀ m < p, ∀ (k : Dir → ℝ) (v : Fin m → Dir → ℝ), iteratedFDeriv ℝ m Q k v =
      ∑' i, (∏ j, (Ld (d i) (v j) : ℂ)) *
        ((-Complex.I) ^ m * (ph (c i) (Ld (d i) k) - c i * Rq (p - m) (-(Ld (d i) k)))))
    (hQ' : ∀ m, p ≤ m → ∀ k, iteratedFDeriv ℝ m Q k = 0) (m : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun k => gS c d k - Q k) k‖ ≤
      (∑' i, ‖c i‖ * (4 * ‖d i‖) ^ max m p) * ‖k‖ ^ (p - m) := by
  have hsub : iteratedFDeriv ℝ m (fun k => gS c d k - Q k) k =
      iteratedFDeriv ℝ m (gS c d) k - iteratedFDeriv ℝ m Q k :=
    iteratedFDeriv_sub_apply ((contDiff_gS c d hc).contDiffAt.of_le (YMFlow.Lib.Taylor.le_smooth m))
      (hQs.contDiffAt.of_le (YMFlow.Lib.Taylor.le_smooth m))
  rw [hsub]
  have hw : ∀ M, 0 ≤ ∑' i, ‖c i‖ * (4 * ‖d i‖) ^ M := fun M => tsum_nonneg fun _ => by positivity
  rcases lt_or_ge m p with hmp | hmp
  · rw [max_eq_right hmp.le]
    refine ContinuousMultilinearMap.opNorm_le_bound (by have := hw p; positivity) fun v => ?_
    rw [sub_apply, iteratedFDeriv_gS_apply c d hc, hQ m hmp k v]
    have hA : Summable fun i => (∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * ph (c i) (Ld (d i) k)) := by
      refine Summable.of_norm_bounded ((summable_w c d hc m).mul_right (∏ j, ‖v j‖)) fun i => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, norm_ph]
      calc ‖∏ j, (Ld (d i) (v j) : ℂ)‖ * ‖c i‖ ≤ ((4 * ‖d i‖) ^ m * ∏ j, ‖v j‖) * ‖c i‖ :=
            mul_le_mul_of_nonneg_right (norm_prod_Ld_le _ _) (norm_nonneg _)
        _ = ‖c i‖ * (4 * ‖d i‖) ^ m * ∏ j, ‖v j‖ := by ring
    have hC := (summable_remterm c d hc v (p - m) k).of_norm
    have hB : Summable fun i => (∏ j, (Ld (d i) (v j) : ℂ)) *
        ((-Complex.I) ^ m * (ph (c i) (Ld (d i) k) - c i * Rq (p - m) (-(Ld (d i) k)))) :=
      (hA.sub hC).congr fun i => by ring
    rw [← hA.tsum_sub hB]
    rw [tsum_congr fun i => show (∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * ph (c i) (Ld (d i) k)) -
        (∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * (ph (c i) (Ld (d i) k) -
          c i * Rq (p - m) (-(Ld (d i) k)))) =
        (∏ j, (Ld (d i) (v j) : ℂ)) * ((-Complex.I) ^ m * (c i * Rq (p - m) (-(Ld (d i) k)))) by ring]
    have hmq : m + (p - m) = p := Nat.add_sub_cancel' hmp.le
    refine (norm_tsum_le_tsum_norm (summable_remterm c d hc v (p - m) k)).trans ?_
    refine (Summable.tsum_le_tsum (fun i => norm_remterm_le c d v (p - m) k i)
      (summable_remterm c d hc v (p - m) k)
      ((summable_w c d hc (m + (p - m))).mul_right _)).trans (le_of_eq ?_)
    rw [tsum_mul_right, hmq]
    ring
  · rw [hQ' m hmp k, sub_zero, max_eq_left hmp, Nat.sub_eq_zero_of_le hmp, pow_zero, mul_one,
      iteratedFDeriv_gS c d hc]
    exact (norm_tsum_le_tsum_norm (summable_norm_term c d hc m k)).trans
      (Summable.tsum_le_tsum (fun _ => norm_iteratedFDeriv_term_le _ _ _ _) (summable_norm_term c d hc m k)
        (summable_w c d hc m))

theorem Ld_neg (d w : Dir → ℝ) : Ld (-d) w = -Ld d w := by
  simp [Ld_apply, Finset.sum_neg_distrib]

theorem Ld_smul (d w : Dir → ℝ) (s : ℝ) : Ld d (s • w) = s * Ld d w := by
  rw [map_smul, smul_eq_mul]

/-- The moments of odd order of coefficients which are even under an involution `d ↦ -d` vanish. -/
theorem odd_mom_zero (c : ι → ℂ) (d : ι → Dir → ℝ) (σ : ι ≃ ι) (hσc : ∀ i, c (σ i) = c i)
    (hσd : ∀ i, d (σ i) = -d i) {m : ℕ} (v : Fin m → Dir → ℝ) (n : ℕ) (k : Dir → ℝ) (hodd : Odd (m + n)) :
    ∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n = 0 := by
  have h1 : ∀ i, c (σ i) * (∏ j, (Ld (d (σ i)) (v j) : ℂ)) * (Ld (d (σ i)) k : ℂ) ^ n =
      -(c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n) := by
    intro i
    have hm : ((-1 : ℂ)) ^ m * (-1) ^ n = -1 := by rw [← pow_add]; exact hodd.neg_one_pow
    rw [hσc, hσd]
    simp only [Ld_neg, Complex.ofReal_neg, Finset.prod_neg, neg_pow (Ld (d i) k : ℂ), Finset.card_univ,
      Fintype.card_fin]
    linear_combination (c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n) * hm
  have h2 : ∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n =
      -∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ n := by
    rw [← tsum_neg, ← σ.tsum_eq]
    exact tsum_congr h1
  linear_combination h2 / 2

theorem norm_iteratedFDeriv_gS_le (c : ι → ℂ) (d : ι → Dir → ℝ)
    (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M) (m : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (gS c d) k‖ ≤ ∑' i, ‖c i‖ * (4 * ‖d i‖) ^ m := by
  rw [iteratedFDeriv_gS c d hc]
  exact (norm_tsum_le_tsum_norm (summable_norm_term c d hc m k)).trans
    (Summable.tsum_le_tsum (fun _ => norm_iteratedFDeriv_term_le _ _ _ _) (summable_norm_term c d hc m k)
      (summable_w c d hc m))

theorem mom_zero (c : ι → ℂ) (d : ι → Dir → ℝ) (k : Dir → ℝ) (v : Fin 0 → Dir → ℝ) :
    ∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ 0 = ∑' i, c i := by
  simp

/-- `p = 2`: `Q` constant, the first moment vanishes. -/
theorem symbol_bound1 (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (σ : ι ≃ ι) (hσc : ∀ i, c (σ i) = c i) (hσd : ∀ i, d (σ i) = -d i) (A : ℂ) (hA : ∑' i, c i = A)
    (m : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun k => gS c d k - A) k‖ ≤ (∑' i, ‖c i‖ * (4 * ‖d i‖) ^ max m 2) * ‖k‖ ^ (2 - m) := by
  refine symbol_bound c d hc (fun _ => A) contDiff_const 2 (fun m hm k v => ?_) (fun m hm k => ?_) m k
  · rw [tsum_taylor c d hc v]
    interval_cases m
    · rw [iteratedFDeriv_zero_apply, show 2 - 0 = 1 + 1 from rfl, Finset.sum_range_succ,
        Finset.sum_range_one, mom_zero, odd_mom_zero c d σ hσc hσd v 1 k (by decide), hA]
      simp
    · rw [iteratedFDeriv_const_of_ne (by decide), show 2 - 1 = 0 + 1 from rfl, Finset.sum_range_one,
        odd_mom_zero c d σ hσc hσd v 0 k (by decide)]
      simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    rfl

theorem contDiff_esq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) esq := by
  unfold esq
  fun_prop

theorem iteratedFDeriv_esq_apply (m : ℕ) (k : Dir → ℝ) (v : Fin m → Dir → ℝ) :
    iteratedFDeriv ℝ m esq k v = ∑ a, (∏ j, v j a) * ((Nat.descFactorial 2 m : ℝ) * k a ^ (2 - m)) := by
  have h : esq = ∑ a : Dir, (fun x : ℝ => x ^ 2) ∘ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) a := by
    funext k
    simp [esq, Finset.sum_apply]
  have hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  rw [h, iteratedFDeriv_sum_apply (fun a _ => ((hp.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) a).contDiff).contDiffAt).of_le (YMFlow.Lib.Taylor.le_smooth m)), sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) a).iteratedFDeriv_comp_right hp k (YMFlow.Lib.Taylor.le_smooth m),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [smul_eq_mul]

theorem iteratedFDeriv_Q0_apply (δ : ℝ) (m : ℕ) (k : Dir → ℝ) (v : Fin m → Dir → ℝ) :
    iteratedFDeriv ℝ m (fun k => ((δ * esq k : ℝ) : ℂ)) k v =
      ((δ * ∑ a, (∏ j, v j a) * ((Nat.descFactorial 2 m : ℝ) * k a ^ (2 - m)) : ℝ) : ℂ) := by
  have h : (fun k => ((δ * esq k : ℝ) : ℂ)) = (δ • Complex.ofRealCLM) ∘ esq := by
    funext k
    simp [Complex.real_smul]
  rw [h, (δ • Complex.ofRealCLM).iteratedFDeriv_comp_left contDiff_esq.contDiffAt (YMFlow.Lib.Taylor.le_smooth m),
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, iteratedFDeriv_esq_apply]
  simp [Complex.real_smul, Finset.mul_sum]

theorem contDiff_Q0 (δ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun k => ((δ * esq k : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_esq)

/-- `p = 4`: `Q = δ|k|²`, the moments of order `0, 1, 3` vanish and that of order `2` is `-2δ v·w`. -/
theorem symbol_bound0 (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (σ : ι ≃ ι) (hσc : ∀ i, c (σ i) = c i) (hσd : ∀ i, d (σ i) = -d i) (δ : ℝ) (h0 : ∑' i, c i = 0)
    (hB : ∀ v w : Dir → ℝ, ∑' i, c i * (Ld (d i) v : ℂ) * (Ld (d i) w : ℂ) =
      ((-2 * δ * ∑ a, v a * w a : ℝ) : ℂ)) (m : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun k => gS c d k - ((δ * esq k : ℝ) : ℂ)) k‖ ≤
      (∑' i, ‖c i‖ * (4 * ‖d i‖) ^ max m 4) * ‖k‖ ^ (4 - m) := by
  refine symbol_bound c d hc _ (contDiff_Q0 δ) 4 (fun m hm k v => ?_) (fun m hm k => ?_) m k
  · rw [tsum_taylor c d hc v, iteratedFDeriv_Q0_apply]
    interval_cases m
    · rw [show 4 - 0 = 0 + 1 + 1 + 1 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [mom_zero, h0, odd_mom_zero c d σ hσc hσd v 1 k (by decide),
        odd_mom_zero c d σ hσc hσd v 3 k (by decide)]
      have h2 : ∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ 2 =
          ((-2 * δ * ∑ a, k a * k a : ℝ) : ℂ) := by
        rw [← hB k k]
        exact tsum_congr fun i => by simp; ring
      rw [h2]
      simp [Nat.factorial, sq]
      ring
    · rw [show 4 - 1 = 0 + 1 + 1 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [odd_mom_zero c d σ hσc hσd v 0 k (by decide), odd_mom_zero c d σ hσc hσd v 2 k (by decide)]
      have h2 : ∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ 1 =
          ((-2 * δ * ∑ a, v 0 a * k a : ℝ) : ℂ) := by
        rw [← hB (v 0) k]
        exact tsum_congr fun i => by simp
      rw [h2]
      simp [Finset.mul_sum]
      ring_nf
    · rw [show 4 - 2 = 0 + 1 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [odd_mom_zero c d σ hσc hσd v 1 k (by decide)]
      have h2 : ∑' i, c i * (∏ j, (Ld (d i) (v j) : ℂ)) * (Ld (d i) k : ℂ) ^ 0 =
          ((-2 * δ * ∑ a, v 0 a * v 1 a : ℝ) : ℂ) := by
        rw [← hB (v 0) (v 1)]
        exact tsum_congr fun i => by simp [Fin.prod_univ_two]; ring
      rw [h2]
      simp [Finset.mul_sum, Fin.prod_univ_two]
      ring_nf
    · rw [show 4 - 3 = 0 + 1 from rfl, Finset.sum_range_one, odd_mom_zero c d σ hσc hσd v 0 k (by decide)]
      simp
  · ext v
    rw [iteratedFDeriv_Q0_apply]
    simp [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : 2 < m)]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem smul_add_injective (p : Pt ℤ) (L : ℕ+) : Injective fun v : Pt ℤ => p + (L : ℤ) • v := by
  intro v w h
  funext k
  have := congrFun h k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (PNat.ne_zero L)) this

/-- The sum over the periods of a kernel with exponential decay. -/
theorem per_tsum_le {Γ : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ} (hc : 0 < c₀)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) (L : ℕ+) (e e' : Link ℤ) :
    ∑' v : Pt ℤ, ‖Γ e (e'.1 + (L : ℤ) • v, e'.2)‖ₑ ≤ ENNReal.ofReal (C₀ * YMFlow.Lib.Misc.Sp c₀) := by
  have hC : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hΓ e e)) (Real.exp_pos _)
  calc ∑' v : Pt ℤ, ‖Γ e (e'.1 + (L : ℤ) • v, e'.2)‖ₑ
      ≤ ∑' v : Pt ℤ, ENNReal.ofReal C₀ * ENNReal.ofReal (Real.exp (-(c₀ * (pdist e.1 (e'.1 + (L : ℤ) • v) : ℝ)))) :=
        ENNReal.tsum_le_tsum fun v => by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (hΓ _ _)
    _ = ENNReal.ofReal C₀ * ∑' v : Pt ℤ, (fun q : Pt ℤ => ENNReal.ofReal (Real.exp (-(c₀ * (pdist e.1 q : ℝ)))))
          (e'.1 + (L : ℤ) • v) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C₀ * ∑' q : Pt ℤ, ENNReal.ofReal (Real.exp (-(c₀ * (pdist e.1 q : ℝ)))) :=
        mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (smul_add_injective e'.1 L) _) _
    _ = ENNReal.ofReal (C₀ * YMFlow.Lib.Misc.Sp c₀) := by rw [YMFlow.Lib.Series.tsum_ofReal_exp_pt hc, ← ENNReal.ofReal_mul hC]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem invB_magField (b : ℕ) (i : Dir) (X : Lie N) (s : ℝ) :
    invB b i (magField X s) = YMFlow.Lib.Misc.magA X s (s * ((coarseZ b (unit i) : Pt ℤ) 0 : ℝ)) := by
  funext e
  obtain ⟨z, j⟩ := e
  rw [invB, invSym_pull]
  simp only [magField, YMFlow.Lib.Misc.magA]
  by_cases hj : j = 1
  · subst hj
    have h1 : (unit (1 : Dir) : Pt ℤ) 0 = 0 := YMFlow.Lib.Misc.unit_apply_ne (by decide)
    simp only [if_true, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, h1, sub_zero, YMFlow.Lib.SUChart.expSU_inv,
      Int.cast_add, Int.cast_neg]
    congr 2; ring
  · simp [hj]

theorem coarseZ_unit_mul (b : ℕ) (i : Dir) :
    ((coarseZ b (unit i) : Pt ℤ) 0 : ℝ) * ((coarseZ b (unit i) : Pt ℤ) 1 : ℝ) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [coarseZ, YMFlow.Lib.Misc.unit_apply_ne (show (1 : Dir) ≠ 0 by decide)]
  · simp [coarseZ, YMFlow.Lib.Misc.unit_apply_ne (Ne.symm h)]

theorem q_magA (K : Construction N ε) (X : Lie N) (s a : ℝ) (hs : absSU (expSU (s • X)) ≤ K.δ₀)
    (i : Dir) : K.q i (YMFlow.Lib.Misc.magA X s a) =
      K.q i (magField X s) * (expSU ((a * ((coarseZ K.b (unit i) : Pt ℤ) 1 : ℝ)) • X))⁻¹ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hδ := K.δ₀_pos.le
  have h := q_gauge K (magField X s) (YMFlow.Lib.SUChart.gaugeG X a 0) i
    (by rw [YMFlow.Lib.Misc.magField_eq]; exact YMFlow.Lib.Misc.hol_magA_le hN X s 0 _ hδ hs)
    (by rw [YMFlow.Lib.SUChart.gaugeAct_magField]; exact YMFlow.Lib.Misc.hol_magA_le hN X s a _ hδ hs)
  rw [YMFlow.Lib.SUChart.gaugeAct_magField] at h
  rw [h]
  simp [YMFlow.Lib.SUChart.gaugeG, YMFlow.Lib.SUChart.expSU_zero']

theorem q_magField_sq (K : Construction N ε) (X : Lie N) (s : ℝ) (hs : absSU (expSU (s • X)) ≤ K.δ₀)
    (i : Dir) : K.q i (magField X s) * K.q i (magField X s) = 1 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hδ := K.δ₀_pos.le
  have h := q_inv K (magField X s) i (by rw [YMFlow.Lib.Misc.magField_eq]; exact YMFlow.Lib.Misc.hol_magA_le hN X s 0 _ hδ hs)
    (by rw [invB_magField]; exact YMFlow.Lib.Misc.hol_magA_le hN X s _ _ hδ hs)
  rw [invB_magField, q_magA K X s _ hs i, mul_assoc, coarseZ_unit_mul, mul_zero,
    YMFlow.Lib.SUChart.expSU_smul_zero, inv_one, mul_one] at h
  rw [← mul_inv_cancel (K.q i (magField X s))]
  exact congrArg _ h

/-- The variables of the chart at the flat field which give `M_s` on the ball. -/
def aS (ρ : ℕ) (X : Lie N) (s : ℝ) : ballLinks ρ → Lie N := fun f =>
  if f.1.2 = 1 then (s * (f.1.1 0 : ℝ)) • X else 0

theorem norm_aS_le (ρ : ℕ) (X : Lie N) (hX : ‖X‖ = 1) (s : ℝ) : ‖aS ρ X s‖ ≤ |s| * ρ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun f => ?_
  have hf := f.2
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hf
  have h0 : |(f.1.1 0 : ℝ)| ≤ ρ := by
    obtain ⟨h1, h2⟩ := hf.1 0
    rw [abs_le]
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  unfold aS
  split_ifs
  · rw [norm_smul, hX, mul_one, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg s)
  · rw [norm_zero]; positivity

theorem q_expMul_aS (K : Construction N ε) (X : Lie N) (s : ℝ) (i : Dir) :
    K.q i (expMul (extendZero (ballLinks (K.R₀ * K.b)) (aS _ X s)) 1) = K.q i (magField X s) := by
  apply K.q_local i
  intro f hf
  have hB := YMFlow.Lib.Misc.mem_ballLinks_of_ldist f i _ hf
  simp only [expMul, extendZero, hB, dite_true, aS, magField, Pi.one_apply, mul_one]
  split_ifs <;> simp [YMFlow.Lib.SUChart.expSU_zero']

theorem exists_close (K : Construction N ε) : ∃ η > 0, ∀ X : Lie N, ‖X‖ = 1 → ∀ s : ℝ, |s| < η →
    ∀ (i : Dir) (a c : Fin N), ‖(K.q i (magField X s) : Matrix (Fin N) (Fin N) ℂ) a c -
      (1 : Matrix (Fin N) (Fin N) ℂ) a c‖ < 1 / N := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨δ₁, hδ₁, hsm⟩ := K.q_smooth
  set B := ballLinks (K.R₀ * K.b)
  have hc : ∀ i, ContinuousAt (chartSU (K.q i) B 1) 0 := fun i =>
    (hsm i 1 (fun p _ => by
      simp only [hol, Pi.one_apply, inv_one, mul_one]
      rw [YMFlow.Lib.SUChart.absSU_one' hN]; linarith [K.δ₀_pos])).continuousAt
  have hc' : ContinuousAt (fun a i => chartSU (K.q i) B 1 a) 0 := continuousAt_pi.2 hc
  have h0 : (fun i => chartSU (K.q i) B 1 0) = fun _ a c => (1 : Matrix (Fin N) (Fin N) ℂ) a c := by
    funext i a c
    have : expMul (extendZero B (0 : B → Lie N)) 1 = 1 := by
      funext e; simp [expMul, extendZero, YMFlow.Lib.SUChart.expSU_zero']
    simp only [chartSU, this, YMFlow.Lib.Misc.q_one]
    rfl
  have hNpos : (0 : ℝ) < 1 / N := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                     positivity
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hc' (1 / N) hNpos
  have hρ : (0 : ℝ) < (K.R₀ * K.b : ℕ) + 1 := by positivity
  refine ⟨η / ((K.R₀ * K.b : ℕ) + 1), by positivity, fun X hX s hs i a c => ?_⟩
  have hnorm : ‖aS (K.R₀ * K.b) X s‖ < η := by
    refine (norm_aS_le _ X hX s).trans_lt ?_
    rw [lt_div_iff₀ hρ] at hs
    have : |s| * ((K.R₀ * K.b : ℕ) : ℝ) ≤ |s| * (((K.R₀ * K.b : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
    linarith
  have h1 := hη' (x := aS (K.R₀ * K.b) X s) (by rwa [dist_zero_right])
  rw [h0, dist_eq_norm] at h1
  set F := (fun i => chartSU (K.q i) B 1 (aS (K.R₀ * K.b) X s)) -
    fun (_ : Dir) (a c : Fin N) => (1 : Matrix (Fin N) (Fin N) ℂ) a c with hF
  have h2 : ‖F i a c‖ < 1 / N :=
    ((norm_le_pi_norm (F i a) c).trans ((norm_le_pi_norm (F i) a).trans
      (norm_le_pi_norm F i))).trans_lt h1
  have h3 : F i a c = (K.q i (magField X s) : Matrix (Fin N) (Fin N) ℂ) a c -
      (1 : Matrix (Fin N) (Fin N) ℂ) a c := by
    simp only [hF, Pi.sub_apply, chartSU]
    rw [q_expMul_aS]
  rwa [h3] at h2

/-- A matrix with `A² = 1` whose entries are within `1/N` of those of `1` is `1`: with `D = A - 1`,
`D² = -2D`, so `2‖D‖ ≤ N‖D‖²` for the largest entry `‖D‖ < 1/N`. -/
theorem eq_one_of_mul_self (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 1)
    (hclose : ∀ a c, ‖A a c - (1 : Matrix (Fin N) (Fin N) ℂ) a c‖ < 1 / N) : A = 1 := by
  set D : Matrix (Fin N) (Fin N) ℂ := A - 1 with hD
  have hDD : ∀ a c, (D * D) a c = -2 * D a c := by
    intro a c
    have : D * D = (-2 : ℂ) • D := by
      rw [hD, sub_mul, mul_sub, mul_sub, hA, mul_one, one_mul, mul_one]
      ext a c
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [this, Matrix.smul_apply, smul_eq_mul]
  set E : Fin N → Fin N → ℂ := fun a c => D a c with hE
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : ‖E‖ < 1 / N := (pi_norm_lt_iff (by positivity)).2 fun a =>
    (pi_norm_lt_iff (by positivity)).2 fun c => hclose a c
  have hle : ∀ a c, ‖D a c‖ ≤ ‖E‖ := fun a c =>
    (norm_le_pi_norm (E a) c).trans (norm_le_pi_norm E a)
  have hentry : ∀ a c, 2 * ‖D a c‖ ≤ N * ‖E‖ ^ 2 := by
    intro a c
    have h2 : ‖(D * D) a c‖ ≤ N * ‖E‖ ^ 2 := by
      rw [Matrix.mul_apply]
      calc ‖∑ k, D a k * D k c‖ ≤ ∑ k, ‖D a k * D k c‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin N, ‖E‖ ^ 2 := Finset.sum_le_sum fun k _ => by
            rw [norm_mul, sq]
            exact mul_le_mul (hle a k) (hle k c) (norm_nonneg _) (norm_nonneg _)
        _ = N * ‖E‖ ^ 2 := by simp
    rw [hDD, norm_mul] at h2
    have : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [this] at h2
    exact h2
  have h2m : 2 * ‖E‖ ≤ N * ‖E‖ ^ 2 := by
    have : ‖E‖ ≤ N * ‖E‖ ^ 2 / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
        have := hentry a c
        show ‖D a c‖ ≤ _
        linarith
    linarith
  have hNE : (N : ℝ) * ‖E‖ < 1 := by
    rw [lt_div_iff₀ hNr] at hlt; linarith
  have hm0 : ‖E‖ = 0 := by nlinarith [norm_nonneg E]
  have hE0 : E = 0 := norm_eq_zero.1 hm0
  ext a c
  have := congrFun (congrFun hE0 a) c
  simp only [hE, hD, Matrix.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- **Part (i).** -/
theorem part_one (K : Construction N ε) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ t : ℝ, |t| ≤ t₀ →
    ∀ (y : Pt ℤ) (i : Dir),
      K.q i (translate (coarseZ K.b y) (magField X (t / (K.b : ℝ) ^ 2))) = magField X t (y, i) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hb : (0 : ℝ) < K.b := by have := K.three_le_b; exact_mod_cast (by omega : 0 < K.b)
  obtain ⟨η1, hη1, h1⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN K.δ₀_pos
  obtain ⟨η2, hη2, h2⟩ := exists_close K
  refine ⟨min η1 η2 / 2 * (K.b : ℝ) ^ 2, by positivity, fun X hX t ht y i => ?_⟩
  set s := t / (K.b : ℝ) ^ 2 with hs_def
  have hs : |s| < min η1 η2 := by
    rw [hs_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K.b : ℝ) ^ 2),
      div_lt_iff₀ (by positivity)]
    have : 0 < min η1 η2 := lt_min hη1 hη2
    nlinarith [pow_pos hb 2]
  have habs : absSU (expSU (s • X)) ≤ K.δ₀ := by
    refine (h1 _ ?_).le
    rw [norm_smul, hX, mul_one, Real.norm_eq_abs]
    exact hs.trans_le (min_le_left _ _)
  have hQ0 : K.q i (magField X s) = 1 := by
    apply Subtype.ext
    refine eq_one_of_mul_self hN _ ?_ (h2 X hX s (hs.trans_le (min_le_right _ _)) i)
    have := congrArg Subtype.val (q_magField_sq K X s habs i)
    simpa using this
  rw [YMFlow.Lib.Misc.translate_magField, q_magA K X s _ habs i, hQ0, one_mul]
  simp only [magField]
  by_cases hi : i = 1
  · subst hi
    simp only [coarseZ, YMFlow.Lib.Misc.unit_apply_self, if_true, YMFlow.Lib.SUChart.expSU_inv]
    congr 2
    rw [hs_def]
    field_simp
    push_cast
    ring
  · simp [hi, coarseZ, YMFlow.Lib.Misc.unit_apply_ne (Ne.symm hi), YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}

/-- The entries of `exp(β) - q_i(exp c)`. -/
def phiE (K : Construction N ε) (i : Dir) (w : YMFlow.Lib.Taylor.Cc K × Lie N) : Fin N → Fin N → ℂ :=
  fun s t => (YMFlow.Lib.Taylor.expE _) w.2 s t - YMFlow.Lib.Taylor.qhat K i w.1 s t

/-- The real or imaginary part. -/
def comp (z : ℂ) (b : Bool) : ℝ := if b then z.re else z.im

/-- The real components of `phiE`. -/
def ucomp (K : Construction N ε) (i : Dir) (j : YMFlow.Lib.Misc.Idx N) (w : YMFlow.Lib.Taylor.Cc K × Lie N) : ℝ :=
  comp (phiE K i w j.1 j.2.1) j.2.2

/-- `H_i(c, β) = (2N)⁻¹ Σ |exp(β)_{st} - q̂_i(c)_{st}|²`. -/
def Hq (K : Construction N ε) (i : Dir) (w : YMFlow.Lib.Taylor.Cc K × Lie N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ j : YMFlow.Lib.Misc.Idx N, ucomp K i j w ^ 2

theorem sum_comp_sq (z : Fin N → Fin N → ℂ) :
    ∑ j : YMFlow.Lib.Misc.Idx N, comp (z j.1 j.2.1) j.2.2 ^ 2 = ∑ s, ∑ t, ‖z s t‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
  simp only [comp, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The entry `(s, t)` of a matrix, a continuous real linear map (Frobenius norm). -/
def entryL (s t : Fin N) : YMFlow.Lib.SUChart.Mat N →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M s t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem contDiff_expE {n : WithTop ℕ∞} : ContDiff ℝ n (YMFlow.Lib.Taylor.expE (N := N)) := by
  refine contDiff_pi.2 fun s => contDiff_pi.2 fun t => ?_
  exact (entryL s t).contDiff.comp (YMFlow.Lib.SUChart.contDiff_exp_mat.comp (YMFlow.Lib.SUChart.iota N).contDiff)

theorem qhat_contDiffAt (K : Construction N ε) (i : Dir) :
    ContDiffAt ℝ 3 (YMFlow.Lib.Taylor.qhat K i) 0 := by
  obtain ⟨δ₁, hδ, hqs⟩ := K.q_smooth
  have hp : ∀ p ∈ plaqNear ((0 : Pt ℤ), i) (K.R₀ * K.b), absSU (hol (1 : Field ℤ (SU N)) p) < δ₁ := by
    intro p _
    have : hol (1 : Field ℤ (SU N)) p = 1 := by simp [hol]
    rw [this, YMFlow.Lib.SUChart.absSU_one (by have := K.two_le_N; omega)]
    linarith [K.δ₀_pos]
  exact (hqs i 1 hp).of_le (WithTop.coe_le_coe.2 (by exact le_top))

theorem ucomp_contDiffAt (K : Construction N ε) (i : Dir) (j : YMFlow.Lib.Misc.Idx N) :
    ContDiffAt ℝ 3 (ucomp K i j) 0 := by
  have h1 : ContDiffAt ℝ 3 (fun w : YMFlow.Lib.Taylor.Cc K × Lie N => phiE K i w j.1 j.2.1) 0 := by
    have ha : ContDiffAt ℝ 3 (fun w : YMFlow.Lib.Taylor.Cc K × Lie N => (YMFlow.Lib.Taylor.expE _) w.2 j.1 j.2.1) 0 :=
      ((contDiff_apply_apply ℝ ℂ j.1 j.2.1).comp (contDiff_expE.comp contDiff_snd)).contDiffAt
    have hq : ContDiffAt ℝ 3 (fun w : YMFlow.Lib.Taylor.Cc K × Lie N => YMFlow.Lib.Taylor.qhat K i w.1 j.1 j.2.1) 0 := by
      have := (qhat_contDiffAt K i)
      have h2 : ContDiffAt ℝ 3 (fun w : YMFlow.Lib.Taylor.Cc K × Lie N => YMFlow.Lib.Taylor.qhat K i w.1) 0 :=
        ContDiffAt.comp (g := YMFlow.Lib.Taylor.qhat K i) (f := Prod.fst) 0 (by simpa using this) contDiffAt_fst
      exact (contDiff_apply_apply ℝ ℂ j.1 j.2.1).contDiffAt.comp 0 h2
    exact ha.sub hq
  unfold ucomp comp
  split_ifs
  · exact Complex.reCLM.contDiff.contDiffAt.comp 0 h1
  · exact Complex.imCLM.contDiff.contDiffAt.comp 0 h1

theorem Hq_contDiffAt (K : Construction N ε) (i : Dir) : ContDiffAt ℝ 3 (Hq K i) 0 := by
  unfold Hq
  exact contDiffAt_const.mul (ContDiffAt.sum fun j _ => (ucomp_contDiffAt K i j).pow 2)

theorem Hq_zero (K : Construction N ε) (i : Dir) : Hq K i 0 = 0 := by
  have h : ∀ j : YMFlow.Lib.Misc.Idx N, ucomp K i j 0 = 0 := by
    intro j
    have e : phiE K i 0 j.1 j.2.1 = 0 := by
      simp only [phiE, Prod.fst_zero, Prod.snd_zero, YMFlow.Lib.Taylor.qhat_zero, YMFlow.Lib.Taylor.expE, YMFlow.Lib.SUChart.expSU_zero']
      simp
    simp [ucomp, e, comp]
  simp [Hq, h]

theorem Hq_nonneg (K : Construction N ε) (i : Dir) (w : YMFlow.Lib.Taylor.Cc K × Lie N) : 0 ≤ Hq K i w := by
  unfold Hq
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem exists_Hq_bounds (K : Construction N ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Dir), ∀ w ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) r,
      ContDiffAt ℝ 3 (Hq K i) w ∧ ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (Hq K i) w‖ ≤ M := by
  have hon : ∀ i : Dir, ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) ρ,
      ContDiffAt ℝ 3 (Hq K i) w := by
    intro i
    obtain ⟨u, hu, hcu⟩ := (Hq_contDiffAt K i).contDiffOn (m := 3) le_rfl (by simp)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hu
    refine ⟨ρ, hρ, fun w hw => ?_⟩
    exact (hcu w (hball hw)).contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) hball)
  choose ρ hρ hρc using hon
  set r0 : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ with hr0
  have hr0p : 0 < r0 := (Finset.lt_inf'_iff _).2 fun i _ => hρ i
  have hr0le : ∀ i, r0 ≤ ρ i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hc : ∀ i, ∀ w ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) r0, ContDiffAt ℝ 3 (Hq K i) w :=
    fun i w hw => hρc i w (Metric.ball_subset_ball (hr0le i) hw)
  have hcomp : IsCompact (Metric.closedBall (0 : YMFlow.Lib.Taylor.Cc K × Lie N) (r0 / 2)) := isCompact_closedBall _ _
  have hsub : Metric.closedBall (0 : YMFlow.Lib.Taylor.Cc K × Lie N) (r0 / 2) ⊆ Metric.ball 0 r0 :=
    Metric.closedBall_subset_ball (by linarith)
  have hb : ∀ (i : Dir) (k : Fin 4), ∃ C, ∀ w ∈ Metric.closedBall (0 : YMFlow.Lib.Taylor.Cc K × Lie N) (r0 / 2),
      ‖iteratedFDeriv ℝ k (Hq K i) w‖ ≤ C := fun i k =>
    hcomp.exists_bound_of_continuousOn fun w hw =>
      (((hc i w (hsub hw)).iteratedFDeriv_right (m := 0) (i := k)
        (by have := k.isLt; norm_cast; omega)).continuousAt).continuousWithinAt
  choose C hC using hb
  refine ⟨r0 / 2, by linarith, ∑ i, ∑ k, |C i k|, by positivity, fun i w hw => ⟨?_, fun k hk => ?_⟩⟩
  · exact hc i w (Metric.ball_subset_ball (by linarith) hw)
  · have h1 := hC i ⟨k, by omega⟩ w (Metric.ball_subset_closedBall hw)
    refine h1.trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (f := fun k => |C i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨k, by omega⟩ : Fin 4))).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ k, |C i k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- `g̃_i(c, b) = ρ(exp(b) q_i(exp(c))⁻¹)`. -/
def gt (K : Construction N ε) (i : Dir) (p : YMFlow.Lib.Taylor.Cc K × Lie N) : ℝ :=
  rho (expSU p.2 * (K.q i (expMul (extendZero (YMFlow.Lib.Taylor.XB K) p.1) 1))⁻¹)

theorem rho_mul_inv (P Q : SU N) :
    rho (P * Q⁻¹) = 1 - (∑ s, ∑ t, (P : Matrix (Fin N) (Fin N) ℂ) s t *
      (starRingEnd ℂ) ((Q : Matrix (Fin N) (Fin N) ℂ) s t)).re / N := by
  unfold rho
  congr 3

theorem gt_eq (K : Construction N ε) (i : Dir) :
    gt K i = fun p => 1 - Complex.reCLM (∑ s, ∑ t,
      (fun s t => (expSU p.2 : Matrix (Fin N) (Fin N) ℂ) s t : Fin N → Fin N → ℂ) s t *
        Complex.conjCLE (chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 p.1 s t)) / N := by
  funext p
  unfold gt
  rw [rho_mul_inv]
  rfl

/-- `g̃_i` is `C^∞` at `0`. -/
theorem contDiffAt_gt (K : Construction N ε) (i : Dir) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gt K i) 0 := by
  rw [gt_eq]
  have hE : ∀ s t : Fin N, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : YMFlow.Lib.Taylor.Cc K × Lie N => (fun s t => (expSU p.2 : Matrix (Fin N) (Fin N) ℂ) s t :
        Fin N → Fin N → ℂ) s t) 0 := fun s t =>
    ((contDiff_apply_apply ℝ _ s t).comp (YMFlow.Lib.Taylor.contDiff_expEntries.comp contDiff_snd)).contDiffAt
  have hc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : YMFlow.Lib.Taylor.Cc K × Lie N => chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 p.1) 0 :=
    ContDiffAt.comp (g := chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1) (f := Prod.fst) (0 : YMFlow.Lib.Taylor.Cc K × Lie N)
      (YMFlow.Lib.Taylor.contDiffAt_qchart K i) contDiffAt_fst
  have hQ : ∀ s t : Fin N, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : YMFlow.Lib.Taylor.Cc K × Lie N => Complex.conjCLE (chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 p.1 s t)) 0 := by
    intro s t
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : YMFlow.Lib.Taylor.Cc K × Lie N => chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 p.1 s t) 0 :=
      ContDiffAt.comp (g := fun M : Fin N → Fin N → ℂ => M s t) (0 : YMFlow.Lib.Taylor.Cc K × Lie N)
        (contDiff_apply_apply ℝ ℂ s t).contDiffAt hc
    exact ContDiffAt.comp (g := Complex.conjCLE) (0 : YMFlow.Lib.Taylor.Cc K × Lie N)
      Complex.conjCLE.contDiff.contDiffAt h1
  refine contDiffAt_const.sub (ContDiffAt.div_const ?_ _)
  refine Complex.reCLM.contDiff.contDiffAt.comp _ ?_
  exact ContDiffAt.sum fun s _ => ContDiffAt.sum fun t _ => (hE s t).mul (hQ s t)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ} {ε : ℝ}
variable {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co] {Wsp : Type} [NormedAddCommGroup Wsp]
  [NormedSpace ℝ Wsp]

/-- If `g` along the slots `s` is `G` along the vectors `w`, its Taylor kernel at `s` is the derivative of `G`. -/
theorem taylorKernel_of_fac (g : (Fi ⊕ Co → Lie N) → ℝ) (G : Wsp → ℝ) {d : ℕ}
    (hG : ContDiffAt ℝ d G 0) (s : Fin d → MSlot Fi Co N) (w : Fin d → Wsp)
    (hg : ∀ t : Fin d → ℝ, g (∑ i, t i • Pi.single (s i).1 (lieBasis N (s i).2)) = G (∑ i, t i • w i)) :
    taylorKernel g d s = (d.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ d G 0 w := by
  let M : (Fin d → ℝ) →L[ℝ] Wsp := ∑ i, (ContinuousLinearMap.proj i).smulRight (w i)
  have hM : (fun t : Fin d → ℝ => g (∑ i, t i • Pi.single (s i).1 (lieBasis N (s i).2))) = G ∘ M := by
    funext t; rw [hg]; simp [M]
  have hM0 : M 0 = 0 := map_zero M
  unfold taylorKernel
  rw [hM, iteratedFDeriv_comp_clm_of_contDiffAt G M (by rw [hM0]; exact hG), hM0,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  simp [M, Pi.single_apply]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- The coordinates on `ballLinks (R₀b)` read by `gZ K f`. -/
def ellZ (K : Construction N ε) (f : Link ℤ) : (FineZ K.b ⊕ Link ℤ → Lie N) →ₗ[ℝ] YMFlow.Lib.Taylor.Cc K where
  toFun X e := fineFieldZ K.b X (e.1.1 + coarseZ K.b f.1, e.1.2)
  map_add' X Y := by
    funext e; simp only [fineFieldZ, Pi.add_apply]; split_ifs <;> simp
  map_smul' c X := by
    funext e; simp only [fineFieldZ, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem q_eq_chart (K : Construction N ε) (i : Dir) (U : Field ℤ (SU N)) (c : YMFlow.Lib.Taylor.Cc K)
    (h : ∀ e (he : e ∈ YMFlow.Lib.Taylor.XB K), U e = expSU (c ⟨e, he⟩)) :
    K.q i U = K.q i (expMul (extendZero (YMFlow.Lib.Taylor.XB K) c) 1) := by
  apply K.q_local i
  intro e he
  have he' : e ∈ YMFlow.Lib.Taylor.XB K := YMFlow.Lib.Taylor.mem_ballLinks_of_ldist he
  rw [h e he']
  simp [expMul, extendZero, he']

theorem gZ_eq (K : Construction N ε) (f : Link ℤ) (X : FineZ K.b ⊕ Link ℤ → Lie N) :
    gZ K f X = gt K f.2 (ellZ K f X, X (Sum.inr f)) := by
  unfold gZ gt
  rw [q_eq_chart K f.2 _ (ellZ K f X) fun e he => rfl]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ} {ε : ℝ}
variable {Lc Lf : ℕ+}

/-- The coordinates on `ballLinks (R₀b)` read by `gT K f` on a torus. -/
def ellT (K : Construction N ε) (f : Link (Torus Lc)) :
    (FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N) →L[ℝ] YMFlow.Lib.Taylor.Cc K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X e => fineFieldT K.b X (projLink Lf (e.1.1 + coarseZ K.b (liftPt f.1), e.1.2))
      map_add' := fun X Y => by
        funext e; simp only [fineFieldT, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c X => by
        funext e; simp only [fineFieldT, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

theorem ellT_apply (K : Construction N ε) (f : Link (Torus Lc)) (X : FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N)
    (e : YMFlow.Lib.Taylor.XB K) : ellT K f X e = fineFieldT K.b X (projLink Lf (e.1.1 + coarseZ K.b (liftPt f.1), e.1.2)) :=
  rfl

theorem gT_eq (K : Construction N ε) (f : Link (Torus Lc)) (X : FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N) :
    gT K f X = gt K f.2 (ellT K f X, X (Sum.inr f)) := by
  unfold gT gt Construction.qLocal
  rw [q_eq_chart K f.2 _ (ellT K f X) fun e he => rfl]

/-- The pair map of the torus. -/
def pairT (K : Construction N ε) (f : Link (Torus Lc)) :
    (FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N) →L[ℝ] YMFlow.Lib.Taylor.Cc K × Lie N :=
  (ellT K f).prod (ContinuousLinearMap.proj (Sum.inr f))

theorem contDiffAt_gT (K : Construction N ε) (f : Link (Torus Lc)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gT (Lf := Lf) K f) 0 := by
  have h : gT (Lf := Lf) K f = gt K f.2 ∘ pairT K f := funext fun X => gT_eq K f X
  rw [h]
  exact ContDiffAt.comp (0 : FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N)
    (by rw [map_zero]; exact contDiffAt_gt K f.2) (pairT K f).contDiff.contDiffAt

/-- The vector of a slot for `gZ K f`. -/
def vZ (K : Construction N ε) (f : Link ℤ) (p : MSlot (FineZ K.b) (Link ℤ) N) : YMFlow.Lib.Taylor.Cc K × Lie N :=
  (ellZ K f (Pi.single p.1 (lieBasis N p.2)), Pi.single (M := fun _ => Lie N) p.1 (lieBasis N p.2) (Sum.inr f))

/-- The vector of a slot for `gT K f`. -/
def vT (K : Construction N ε) (f : Link (Torus Lc)) (p : MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) :
    YMFlow.Lib.Taylor.Cc K × Lie N :=
  pairT K f (Pi.single p.1 (lieBasis N p.2))

theorem taylorKernel_gZ (K : Construction N ε) (f : Link ℤ) {d : ℕ}
    (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N) :
    taylorKernel (gZ K f) d s = (d.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ d (gt K f.2) 0 (fun i => vZ K f (s i)) := by
  refine taylorKernel_of_fac _ _ ((contDiffAt_gt K f.2).of_le (YMFlow.Lib.Taylor.le_smooth d)) s _ fun t => ?_
  rw [gZ_eq, map_sum]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [vZ, Prod.fst_sum]
  · simp [vZ, Prod.snd_sum, Finset.sum_apply]

theorem taylorKernel_gT (K : Construction N ε) (f : Link (Torus Lc)) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) :
    taylorKernel (gT K f) d s = (d.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ d (gt K f.2) 0 (fun i => vT K f (s i)) := by
  refine taylorKernel_of_fac _ _ ((contDiffAt_gt K f.2).of_le (YMFlow.Lib.Taylor.le_smooth d)) s _ fun t => ?_
  rw [gT_eq]
  show gt K f.2 (pairT K f _) = _
  rw [map_sum]
  simp only [map_smul, vT]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}

theorem summ_add (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (x : Pt (Torus L)) (A : Field (Torus L) (Lie N))
    (s₀ s : ℝ) :
    summ a x X A (s + s₀) = (chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s₀ • A))) ∘ rayL (AX x X A)) s := by
  unfold summ
  simp only [Function.comp_apply, chart, rayL, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply]
  apply hdep
  intro e he
  simp only [YMFlow.Lib.SUChart.W_DerivNorm, translate, periodic, expField, expMul, extendZero, Finset.mem_coe.1 he, dite_true,
    Pi.smul_apply, AX, YMFlow.Lib.SUChart.tau]
  rw [add_comm s s₀, expSU_add_smul]

theorem iteratedFDeriv_summ (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X)
    (x : Pt (Torus L)) (A : Field (Torus L) (Lie N)) (k : ℕ) (s₀ : ℝ) :
    iteratedFDeriv ℝ k (summ a x X A) s₀ =
      (derivX (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s₀ • A))) k).compContinuousLinearMap
        fun _ => rayL (AX x X A) := by
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := summ a x X A) k s₀ 0
  rw [zero_add] at h1
  rw [← h1]
  have hfun : (fun s => summ a x X A (s + s₀)) =
      chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s₀ • A))) ∘ rayL (AX x X A) :=
    funext fun s => summ_add a X hdep x A s₀ s
  rw [hfun, iteratedFDeriv_comp_clm_of_contDiffAt _ _ (by
    rw [map_zero]; exact (hsm _).of_le (YMFlow.Lib.Taylor.le_smooth k)), map_zero]
  rfl

theorem contDiff_summ (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X)
    (x : Pt (Torus L)) (A : Field (Torus L) (Lie N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (summ a x X A) := by
  refine contDiff_iff_contDiffAt.2 fun s₀ => ?_
  have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s₀ • A))) ∘ rayL (AX x X A)) (s₀ - s₀) := by
    rw [sub_self]
    refine ContDiffAt.comp (0 : ℝ) ?_ (rayL (AX x X A)).contDiff.contDiffAt
    rw [map_zero]; exact hsm _
  have h2 := ContDiffAt.comp (f := fun s : ℝ => s - s₀) s₀ hg (contDiffAt_id.sub contDiffAt_const)
  have hfun : summ a x X A = (chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s₀ • A))) ∘ rayL (AX x X A)) ∘
      fun s => s - s₀ := by
    funext s
    rw [Function.comp_apply, ← summ_add a X hdep x A s₀, sub_add_cancel]
  rw [hfun]
  exact h2

theorem norm_iteratedFDeriv_summ_le (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (hdep : DependsOn (a X) (X : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X) (x : Pt (Torus L)) (A : Field (Torus L) (Lie N))
    (k : ℕ) (s₀ : ℝ) (hne : cNorm (a X) X k ≠ ⊤) :
    ‖iteratedFDeriv ℝ k (summ a x X A) s₀‖ ≤ (cNorm (a X) X k).toReal * ‖A‖ ^ k := by
  rw [iteratedFDeriv_summ a X hdep hsm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖derivX (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s₀ • A))) k‖ ≤ (cNorm (a X) X k).toReal := by
    have h := ENNReal.toReal_mono hne
      (((le_iSup (fun U => (‖derivX (a X) X U k‖₊ : ℝ≥0∞)) (YMFlow.Lib.SUChart.W_DerivNorm L x (expField (s₀ • A)))) :
        _ ≤ supDeriv (a X) X k).trans
        (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (k + 1)) => supDeriv (a X) X i) k
          (Finset.mem_range.2 (Nat.lt_succ_self k))))
    simpa using h
  have h2 : ∏ _i : Fin k, ‖rayL (AX x X A)‖ ≤ ‖A‖ ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_rayL_le _).trans (norm_AX_le x X A)) k
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ENNReal.toReal_nonneg

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}
variable {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_iteratedFDeriv_summ_le' (W : LocalTerms N c Cj) (x : Pt (Torus L))
    (A : Field (Torus L) (Lie N)) (k : ℕ) (X : Finset (Link ℤ)) (s₀ : ℝ) :
    ‖iteratedFDeriv ℝ k (summ W.a x X A) s₀‖ ≤ (cNorm (W.a X) X k).toReal * ‖A‖ ^ k :=
  norm_iteratedFDeriv_summ_le W.a X (W.dep X) (W.smooth X) x A k s₀ (cNorm_ne_top W k X)

theorem contDiff_tsum_summ (W : LocalTerms N c Cj) (x : Pt (Torus L)) (A : Field (Torus L) (Lie N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => ∑' X, summ W.a x X A s) :=
  contDiff_tsum (fun X => contDiff_summ W.a X (W.dep X) (W.smooth X) x A)
    (fun k _ => summable_cNorm_mul W A k) (fun k X s _ => norm_iteratedFDeriv_summ_le' W x A k X s)

end YMFlow.Lib.Torus
