module

public import Phi44.Proofs.S7b.Split.Geometry
public import Phi44.Statements.S7b.ConditionalLawBounds
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exponential moments in the local cumulant estimate

The single-site bound and the weighted Jensen estimates from paper line 1341.
-/

open Filter Finset MeasureTheory Real

namespace Phi44.Proofs.Split

public theorem integrable_of_exp_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (hexp : ∀ a : ℝ, Integrable (fun φ => exp (a * ‖φ‖)) μ)
    {f : E → ℝ} (hf : AEStronglyMeasurable f μ) {K a : ℝ}
    (h : ∀ φ, |f φ| ≤ K * exp (a * ‖φ‖)) : Integrable f μ :=
  ((hexp a).const_mul K).mono' hf (Eventually.of_forall fun φ => by simpa only [Real.norm_eq_abs] using h φ)

public theorem localGrowth_continuous {M : ℕ} [NeZero M] (rs N : ℝ) (x : TorusSite M) :
    Continuous (localGrowth rs N x) := by
  unfold localGrowth
  fun_prop

public theorem localGrowth_one_le {M : ℕ} [NeZero M] {rs N : ℝ} (hN : 0 ≤ N + 1)
    (x : TorusSite M) (φ : TorusField M) : 1 ≤ localGrowth rs N x φ := by
  unfold localGrowth
  refine le_trans ?_ (single_le_sum (f := fun u => exp (-rs * torusDist x u + (N + 1) * |φ u|))
    (fun _ _ => (exp_pos _).le) (mem_univ x))
  rw [dist_self, mul_zero, zero_add]
  exact one_le_exp (mul_nonneg hN (abs_nonneg _))

public theorem localGrowth_exp_bound {M : ℕ} [NeZero M] {rs N : ℝ} (hrs : 0 ≤ rs)
    (hN : 0 ≤ N + 1) (x : TorusSite M) (φ : TorusField M) :
    localGrowth rs N x φ ≤ Fintype.card (TorusSite M) * exp ((N + 1) * ‖φ‖) := by
  unfold localGrowth
  calc
    _ ≤ ∑ _ : TorusSite M, exp ((N + 1) * ‖φ‖) := by
      refine sum_le_sum fun u _ => exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm φ u)) hN
      linarith only [h, mul_nonneg hrs (dist_nonneg x u)]
    _ = _ := by simp

private theorem abs_exp_integral {M : ℕ} [NeZero M] {μ : Measure (TorusField M)}
    (hexp : ∀ a : ℝ, Integrable (fun φ => exp (a * ‖φ‖)) μ)
    (u : TorusSite M) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun φ => exp (p * |φ u|)) μ := by
  apply integrable_of_exp_bound hexp (K := 1) (a := p)
  · exact (show Continuous (fun φ : TorusField M => exp (p * |φ u|)) by fun_prop).aestronglyMeasurable
  · intro φ
    rw [abs_of_pos (exp_pos _), one_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by simpa only [← Real.norm_eq_abs] using norm_le_pi_norm φ u) hp)

private theorem abs_exp_mgf {M : ℕ} [NeZero M] {μ : Measure (TorusField M)}
    (hexp : ∀ a : ℝ, Integrable (fun φ => exp (a * ‖φ‖)) μ)
    (u : TorusSite M) (C : ℝ)
    (hmgf : ∀ s : ℝ,
      Integrable (fun φ => exp (s * (φ u - ∫ ψ, ψ u ∂μ))) μ ∧
      ∫ φ, exp (s * (φ u - ∫ ψ, ψ u ∂μ)) ∂μ ≤ exp (C * s ^ 2))
    {p : ℝ} (hp : 0 ≤ p) :
    ∫ φ, exp (p * |φ u|) ∂μ ≤ 2 * exp (C * p ^ 2 + p * |∫ ψ, ψ u ∂μ|) := by
  let m := ∫ ψ, ψ u ∂μ
  let g (s : ℝ) (φ : TorusField M) := exp (s * (φ u - m))
  have hg (s : ℝ) : Integrable (g s) μ := (hmgf s).1
  have bound (s : ℝ) (hs : s ^ 2 = p ^ 2) :
      ∫ φ, g s φ ∂μ ≤ exp (C * p ^ 2) := by
    rw [← hs]
    exact (hmgf s).2
  calc
    _ ≤ ∫ φ, exp (p * |m|) * (g p φ + g (-p) φ) ∂μ := by
      refine integral_mono (abs_exp_integral hexp u hp) (((hg p).add (hg (-p))).const_mul _) fun φ => ?_
      have hh' : exp (p * |φ u|) ≤ exp (p * (|m| + |φ u - m|)) := by
        apply exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (φ u) m) hp]
      refine hh'.trans ?_
      rw [mul_add, mul_add, exp_add]
      by_cases h : 0 ≤ φ u - m
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (by dsimp [g]; positivity)
      · rw [abs_of_neg (lt_of_not_ge h), mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (by dsimp [g]; positivity)
    _ = exp (p * |m|) * ((∫ φ, g p φ ∂μ) + ∫ φ, g (-p) φ ∂μ) := by
      rw [integral_const_mul, integral_add (hg p) (hg (-p))]
    _ ≤ _ := by
      rw [exp_add]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (bound p rfl)
        (bound (-p) (by ring))) (exp_pos (p * |m|)).le]

private theorem weighted_exp_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 < w i) {a B : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hab : a * (∑ i, w i) ≤ B) :
    exp (a * ∑ i, w i * z i) ≤ (∑ i, w i * exp (B * z i)) / ∑ i, w i := by
  let W := ∑ i, w i
  have hW : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  have hsum : ∑ i, w i / W = 1 := by rw [← sum_div, div_self hW.ne']
  have h := convexOn_exp.map_sum_le (t := (univ : Finset ι))
    (w := fun i => w i / W) (p := fun i => B * z i)
    (fun i _ => div_nonneg (hw i).le hW.le) hsum (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have hleft : a * (∑ i, w i * z i) ≤ ∑ i, w i / W * (B * z i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hW]
    calc
      _ = (a * W) * (w i * z i) := by ring
      _ ≤ B * (w i * z i) := mul_le_mul_of_nonneg_right hab (mul_nonneg (hw i).le (hz i))
      _ = _ := by ring
  refine (exp_le_exp.mpr hleft).trans (h.trans_eq ?_)
  rw [sum_div]
  exact sum_congr rfl fun i _ => by ring

/-- A coarse envelope is uniformly bounded away from zero. -/
private theorem coarse_lower {b M : ℕ} [NeZero b] [NeZero M] {c r B : ℝ} (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hrc : r ≤ c / b) (hB : 0 ≤ B)
    (x : TorusSite (b * M)) (ψ : TorusField M) :
    exp (-4 * c) ≤ coarseGrowth b r B x ψ := by
  obtain ⟨y, hy⟩ := near_center x
  have hb : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  have hd : torusDist x (scaleSite b y) ≤ 4 * (b : ℝ) :=
    (torusDist_le_dist1 _ _).trans (by exact_mod_cast hy)
  have hc' := (le_div_iff₀ hb).mp hrc
  unfold coarseGrowth
  refine le_trans (exp_le_exp.mpr ?_) (single_le_sum
    (f := fun z => exp (-r * torusDist x (scaleSite b z) / 2 + B * |ψ z|))
    (fun _ _ => (exp_pos _).le) (mem_univ y))
  nlinarith only [mul_le_mul_of_nonneg_left hd hr, hc', hc, mul_nonneg hB (abs_nonneg (ψ y))]

private theorem weighted_site_moment {b M : ℕ} [NeZero b] [NeZero M]
    {μ : Measure (TorusField (b * M))} (hexp : ∀ a : ℝ, Integrable (fun φ => exp (a * ‖φ‖)) μ)
    (ψ : TorusField M) {c r A C p B ζ : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hrc : r ≤ c / b) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hsmall : p * C * (b : ℝ) ^ (-ζ) * A ≤ B)
    (x u : TorusSite (b * M))
    (hrow : ∑ y : TorusSite M, exp (-c * torusDist u (scaleSite b y) / b) ≤ A)
    (hmgf : ∀ s : ℝ,
      Integrable (fun φ => exp (s * (φ u - ∫ η, η u ∂μ))) μ ∧
      ∫ φ, exp (s * (φ u - ∫ η, η u ∂μ)) ∂μ ≤ exp (C * s ^ 2))
    (hmean : |∫ φ, φ u ∂μ| ≤ 1 + C * (b : ℝ) ^ (-ζ) *
      ∑ y, exp (-c * torusDist u (scaleSite b y) / b) * |ψ y|) :
    ∫ φ, exp (p * |φ u|) ∂μ ≤
      (2 * exp (C * p ^ 2 + p + 4 * c)) * (exp (r * torusDist x u / 2) * coarseGrowth b r B x ψ) := by
  let w (y : TorusSite M) := exp (-c * torusDist u (scaleSite b y) / b)
  let W := ∑ y, w y
  let a := p * C * (b : ℝ) ^ (-ζ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hW : exp (-4 * c) ≤ W := by
    obtain ⟨y, hy⟩ := near_center u
    have hb : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
    have hd : torusDist u (scaleSite b y) ≤ 4 * (b : ℝ) :=
      (torusDist_le_dist1 _ _).trans (by exact_mod_cast hy)
    refine (show exp (-4 * c) ≤ w y from ?_).trans
      (single_le_sum (f := w) (fun _ _ => (exp_pos _).le) (mem_univ y))
    apply exp_le_exp.mpr
    apply (le_div_iff₀ hb).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hd hc]
  have hJ := weighted_exp_le w (fun y => |ψ y|) (fun _ => exp_pos _)
    (fun _ => abs_nonneg _) ((mul_le_mul_of_nonneg_left hrow ha).trans hsmall)
  have hweight (y : TorusSite M) : w y * exp (B * |ψ y|) ≤
      exp (r * torusDist x u / 2) * exp (-r * torusDist x (scaleSite b y) / 2 + B * |ψ y|) := by
    dsimp only [w]
    rw [← exp_add, ← exp_add, exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_right hrc (dist_nonneg u (scaleSite b y))
    have h₂ := mul_le_mul_of_nonneg_left (dist_triangle x u (scaleSite b y)) hr
    have h₃ : 0 ≤ r * torusDist u (scaleSite b y) := mul_nonneg hr (dist_nonneg _ _)
    rw [div_mul_eq_mul_div] at h₁
    rw [neg_mul, neg_div]
    nlinarith only [h₁, h₂, h₃]
  have hsum : ∑ y, w y * exp (B * |ψ y|) ≤
      exp (r * torusDist x u / 2) * coarseGrowth b r B x ψ := by
    rw [coarseGrowth, mul_sum]
    exact sum_le_sum fun y _ => hweight y
  calc
    _ ≤ 2 * exp (C * p ^ 2 + p * |∫ η, η u ∂μ|) := abs_exp_mgf hexp u C hmgf hp
    _ ≤ 2 * exp (C * p ^ 2 + p) * exp (a * ∑ y, w y * |ψ y|) := by
      rw [mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      change C * p ^ 2 + p * |∫ η, η u ∂μ| ≤
        C * p ^ 2 + p + (p * C * (b : ℝ) ^ (-ζ)) *
          (∑ y, exp (-c * torusDist u (scaleSite b y) / b) * |ψ y|)
      linarith only [mul_le_mul_of_nonneg_left hmean hp]
    _ ≤ 2 * exp (C * p ^ 2 + p) * ((∑ y, w y * exp (B * |ψ y|)) / W) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ _ := by
      rw [exp_add (C * p ^ 2 + p) (4 * c), ← mul_assoc 2,
        mul_assoc (2 * exp (C * p ^ 2 + p))]
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ (∑ y, w y * exp (B * |ψ y|)) / exp (-4 * c) :=
          div_le_div_of_nonneg_left
            (sum_nonneg fun y _ => mul_nonneg (show 0 ≤ w y from (exp_pos _).le) (exp_pos _).le) (exp_pos _) hW
        _ ≤ (exp (r * torusDist x u / 2) * coarseGrowth b r B x ψ) / exp (-4 * c) :=
          div_le_div_of_nonneg_right hsum (exp_pos _).le
        _ = _ := by rw [show -4 * c = -(4 * c) by ring, exp_neg, div_inv_eq_mul, mul_comm]

private theorem weighted_pow_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 ≤ z i)
    {q : ℕ} (hq : 1 ≤ q) {A : ℝ} (hA : ∑ i, w i ≤ A) (hW₁ : 1 ≤ ∑ i, w i) :
    (∑ i, w i * z i) ^ q ≤ A ^ q * ∑ i, w i * z i ^ q := by
  let W := ∑ i, w i
  have hW : 0 < W := zero_lt_one.trans_le hW₁
  have hsum : ∑ i, w i / W = 1 := by rw [← sum_div, div_self hW.ne']
  have hJ := (convexOn_rpow (show 1 ≤ (q : ℝ) by exact_mod_cast hq)).map_sum_le
    (t := (univ : Finset ι)) (w := fun i => w i / W) (p := z)
    (fun i _ => div_nonneg (hw i).le hW.le) hsum (fun i _ => hz i)
  simp only [smul_eq_mul, rpow_natCast, div_mul_eq_mul_div, ← sum_div] at hJ
  rw [div_pow] at hJ
  have hP := (div_le_iff₀ (pow_pos hW q)).mp hJ
  have hzsum : 0 ≤ ∑ i, w i * z i ^ q := sum_nonneg fun i _ => by positivity [hw i, hz i]
  calc
    _ ≤ ((∑ i, w i * z i ^ q) / W) * W ^ q := hP
    _ ≤ (∑ i, w i * z i ^ q) * A ^ q :=
      mul_le_mul (div_le_self hzsum hW₁) (pow_le_pow_left₀ hW.le hA q)
        (pow_nonneg hW.le _) hzsum
    _ = _ := mul_comm _ _

/-- Step 1 with a common envelope for the finite collection of centres. -/
public theorem local_envelope_moments {b M l : ℕ} [NeZero b] [NeZero M] (hl : 1 ≤ l)
    {μ : Measure (TorusField (b * M))} [IsProbabilityMeasure μ]
    (hexp : ∀ a : ℝ, Integrable (fun φ => exp (a * ‖φ‖)) μ)
    {c rs r N B C A D ζ : ℝ} (hc : 0 ≤ c) (hrs : 0 < rs) (hr : 0 ≤ r)
    (hrr : r ≤ rs) (hrc : r ≤ c / b) (hN : 0 ≤ N + 1) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (_hA : 0 < A) (hD : 0 < D)
    (hsmall : ((2 * l : ℕ) : ℝ) * (N + 1) * C * (b : ℝ) ^ (-ζ) * A ≤ B)
    (hrow : ∀ u, ∑ y : TorusSite M, exp (-c * torusDist u (scaleSite b y) / b) ≤ A)
    (hfine : ∀ u : TorusSite (b * M), ∑ v, exp (-(rs / 2) * torusDist u v) ≤ D)
    (ψ : TorusField M) (x : Fin l → TorusSite (b * M))
    (hmgf : ∀ (u : TorusSite (b * M)) (s : ℝ),
      Integrable (fun φ => exp (s * (φ u - ∫ η, η u ∂μ))) μ ∧
      ∫ φ, exp (s * (φ u - ∫ η, η u ∂μ)) ∂μ ≤ exp (C * s ^ 2))
    (hmean : ∀ u : TorusSite (b * M), |∫ φ, φ u ∂μ| ≤ 1 + C * (b : ℝ) ^ (-ζ) *
      ∑ y, exp (-c * torusDist u (scaleSite b y) / b) * |ψ y|) :
    let q := 2 * l
    let p : ℝ := q * (N + 1)
    let G (φ : TorusField (b * M)) := ∑ i, localGrowth rs N (x i) φ
    let T := ∑ i, coarseGrowth b r B (x i) ψ
    let K := exp (4 * c) + ((l : ℝ) * D) ^ q * (2 * exp (C * p ^ 2 + p + 4 * c)) * D
    ∃ R : ℝ, 1 ≤ R ∧ R ^ l ≤ K * T ∧
      (∀ k : ℕ, Integrable (fun φ => G φ ^ k) μ) ∧
      ∀ k : ℕ, k ≤ q → ∫ φ, G φ ^ k ∂μ ≤ 2 * R ^ k := by
  classical
  let _ : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
  dsimp only
  let q := 2 * l
  let p : ℝ := q * (N + 1)
  let T := ∑ i, coarseGrowth b r B (x i) ψ
  let G (φ : TorusField (b * M)) := ∑ i, localGrowth rs N (x i) φ
  let L := (l : ℝ) * D
  let J := 2 * exp (C * p ^ 2 + p + 4 * c)
  let w (j : Fin l × TorusSite (b * M)) : ℝ := exp (-rs * torusDist (x j.1) j.2)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hT : exp (-4 * c) ≤ T := by
    refine (coarse_lower hc hr hrc hB (x (Classical.choice inferInstance)) ψ).trans
      (single_le_sum (f := fun i => coarseGrowth b r B (x i) ψ) (fun i _ => ?_) (mem_univ _))
    exact sum_nonneg fun _ _ => (exp_pos _).le
  have hT₁ : 1 ≤ exp (4 * c) * T := by
    rw [show -4 * c = -(4 * c) by ring, exp_neg] at hT
    simpa only [mul_comm T] using (inv_le_iff_one_le_mul₀ (exp_pos _)).mp hT
  have hcont : Continuous G := continuous_finsetSum _ fun i _ => localGrowth_continuous rs N (x i)
  have hG₀ (φ) : 0 ≤ G φ :=
    sum_nonneg fun i _ => (zero_le_one.trans (localGrowth_one_le hN (x i) φ))
  have hGexp (φ) : G φ ≤ (l : ℝ) * Fintype.card (TorusSite (b * M)) * exp ((N + 1) * ‖φ‖) := by
    calc
      _ ≤ ∑ _ : Fin l, Fintype.card (TorusSite (b * M)) * exp ((N + 1) * ‖φ‖) :=
        sum_le_sum fun i _ => localGrowth_exp_bound hrs.le hN (x i) φ
      _ = _ := by simp [mul_assoc]
  have hInt (k : ℕ) : Integrable (fun φ => G φ ^ k) μ := by
    apply integrable_of_exp_bound hexp (hcont.pow k).aestronglyMeasurable
      (K := ((l : ℝ) * Fintype.card (TorusSite (b * M))) ^ k) (a := (k : ℝ) * (N + 1))
    intro φ
    change |G φ ^ k| ≤ _
    rw [abs_of_nonneg (pow_nonneg (hG₀ φ) _)]
    refine (pow_le_pow_left₀ (hG₀ φ) (hGexp φ) _).trans_eq ?_
    rw [mul_pow, ← exp_nat_mul, mul_assoc]
  have hrow' (u : TorusSite (b * M)) : ∑ v, exp (-rs * torusDist u v) ≤ D := by
    refine (sum_le_sum fun v _ => exp_le_exp.mpr ?_).trans (hfine u)
    nlinarith only [mul_nonneg hrs.le (dist_nonneg u v)]
  have hwUpper : ∑ j, w j ≤ L := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : Fin l, D := sum_le_sum fun i _ => hrow' (x i)
      _ = _ := by simp [L]
  have hwLower : 1 ≤ ∑ j, w j := by
    let i : Fin l := Classical.choice inferInstance
    refine (show 1 ≤ w (i, x i) by simp [w, dist_self]).trans
      (single_le_sum (f := w) (fun _ _ => (exp_pos _).le) (mem_univ (i, x i)))
  have hPow (φ) : G φ ^ q ≤ L ^ q *
      ∑ j, w j * exp (p * |φ j.2|) := by
    have h := weighted_pow_le w (fun j => exp ((N + 1) * |φ j.2|))
      (fun _ => exp_pos _) (fun _ => (exp_pos _).le) hq hwUpper hwLower
    have he : G φ = ∑ j, w j * exp ((N + 1) * |φ j.2|) := by
      rw [Fintype.sum_prod_type]
      simp only [G, w, localGrowth, ← exp_add]
    rw [he]
    simpa only [← exp_nat_mul, p, mul_assoc] using h
  let g (j : Fin l × TorusSite (b * M)) (φ : TorusField (b * M)) :=
    w j * exp (p * |φ j.2|)
  have hterm (j) : Integrable (g j) μ :=
    (abs_exp_integral hexp j.2 hp).const_mul _
  have hsumInt : Integrable (fun φ => ∑ j, g j φ) μ :=
    integrable_finsetSum univ fun j _ => hterm j
  have hIntTerm (j : Fin l × TorusSite (b * M)) : ∫ φ, g j φ ∂μ ≤
      (J * coarseGrowth b r B (x j.1) ψ) * exp (-(rs / 2) * torusDist (x j.1) j.2) := by
    have hu := weighted_site_moment hexp ψ hc hr hrc hp hC hsmall (x j.1) j.2
      (hrow j.2) (hmgf j.2) (hmean j.2)
    have hDecay : w j * exp (r * torusDist (x j.1) j.2 / 2) ≤
        exp (-(rs / 2) * torusDist (x j.1) j.2) := by
      dsimp only [w]
      rw [← exp_add, exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_right hrr (dist_nonneg (x j.1) j.2)]
    have hm : 0 ≤ J * coarseGrowth b r B (x j.1) ψ :=
      mul_nonneg (by dsimp [J]; positivity) (sum_nonneg fun _ _ => (exp_pos _).le)
    calc
      _ = w j * ∫ φ, exp (p * |φ j.2|) ∂μ := integral_const_mul _ _
      _ ≤ w j * (J * (exp (r * torusDist (x j.1) j.2 / 2) * coarseGrowth b r B (x j.1) ψ)) :=
        mul_le_mul_of_nonneg_left hu (exp_pos _).le
      _ = (J * coarseGrowth b r B (x j.1) ψ) * (w j * exp (r * torusDist (x j.1) j.2 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDecay hm
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hMom : ∫ φ, G φ ^ q ∂μ ≤ L ^ q * J * D * T := by
    calc
      _ ≤ ∫ φ, L ^ q * ∑ j, g j φ ∂μ :=
        integral_mono (hInt q) (hsumInt.const_mul _) hPow
      _ = L ^ q * ∑ j, ∫ φ, g j φ ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => hterm j)]
      _ ≤ L ^ q * ∑ j : Fin l × TorusSite (b * M), (J * coarseGrowth b r B (x j.1) ψ) *
          exp (-(rs / 2) * torusDist (x j.1) j.2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hIntTerm j) (pow_nonneg hL _)
      _ ≤ L ^ q * ∑ i, (J * coarseGrowth b r B (x i) ψ) * D := by
        rw [Fintype.sum_prod_type]
        simp_rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hfine (x i)) (mul_nonneg hJ
            (sum_nonneg fun _ _ => (exp_pos _).le))) (pow_nonneg hL _)
      _ = _ := by
        dsimp only [T]
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by ring
  let H := (exp (4 * c) + L ^ q * J * D) * T
  have hH : 1 ≤ H := by
    dsimp only [H]
    rw [add_mul]
    exact hT₁.trans (le_add_of_nonneg_right (by
      have : 0 ≤ T := (exp_pos _).le.trans hT
      dsimp [L, J]; positivity))
  let R : ℝ := H ^ ((q : ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow hH (by positivity)
  have hRq : R ^ q = H := by
    dsimp [R]
    rw [← rpow_natCast, ← rpow_mul (zero_le_one.trans hH), inv_mul_cancel₀, rpow_one]
    exact_mod_cast (show q ≠ 0 by omega)
  refine ⟨R, hR, ?_, hInt, ?_⟩
  · have hh : R ^ l ≤ R ^ q := pow_le_pow_right₀ hR (by dsimp [q]; omega)
    rw [hRq] at hh
    exact hh
  intro k hk
  have hGq : ∫ φ, G φ ^ q ∂μ ≤ H := hMom.trans (by
    dsimp only [H]
    rw [add_mul]
    exact le_add_of_nonneg_left (zero_le_one.trans hT₁))
  have hpoint (φ : TorusField (b * M)) :
      G φ ^ k ≤ R ^ k + (R ^ k / R ^ q) * G φ ^ q := by
    have hRp : 0 < R := zero_lt_one.trans_le hR
    have hz : 0 ≤ G φ / R := div_nonneg (hG₀ φ) hRp.le
    have hh : (G φ / R) ^ k ≤ 1 + (G φ / R) ^ q := by
      rcases le_total (G φ / R) 1 with h | h
      · exact (pow_le_one₀ hz h).trans (le_add_of_nonneg_right (pow_nonneg hz _))
      · exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_left zero_le_one)
    rw [div_pow, div_pow, div_le_iff₀ (pow_pos hRp _)] at hh
    convert hh using 1
    ring
  calc
    _ ≤ ∫ φ, R ^ k + (R ^ k / R ^ q) * G φ ^ q ∂μ :=
      integral_mono (hInt k) ((integrable_const _).add ((hInt q).const_mul _)) hpoint
    _ = R ^ k + (R ^ k / R ^ q) * ∫ φ, G φ ^ q ∂μ := by
      rw [integral_add (integrable_const _) ((hInt q).const_mul _), integral_const_mul]
      simp
    _ ≤ _ := by
      have hRp : 0 < R := zero_lt_one.trans_le hR
      rw [← hRq] at hGq
      have hh := mul_le_mul_of_nonneg_left hGq
        (div_nonneg (pow_nonneg hRp.le k) (pow_nonneg hRp.le q))
      rw [div_mul_cancel₀ _ (pow_pos hRp _).ne'] at hh
      rw [two_mul]
      exact add_le_add_right hh _

end Phi44.Proofs.Split
