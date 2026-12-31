module

public import YMFlow.M3.Proofs.FieldEnergyS.HessR
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc14

/-!
# l.fieldenergy, stage A5: the coefficients `hessCoefT`

Near `t = 0` the second derivative of `Φ(·, U^{(t)})` at `Ũ^{(t)}` is the sum of the action part and the coarse terms
(`hess_split`, by the library's `hess_eq`); so `[tⁿ]` of it is the sum of the coefficients (`tc_hess_eq`), and
`|[tⁿ] D²Φ(e, e')(Y, Y')| ≤ C ‖Y‖ ‖Y'‖ (1 + |e|)^{2n+4} e^{-c/2 |e - e'|}` (`abs_tc_hess_le`, `hessCoefT_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

section Split

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- The charts of the coarse terms are `C²` at small `t`. -/
theorem hρ_eventually (e e' : Link ℤ) :
    ∀ᶠ t in 𝓝 0, ∀ f ∈ YMFlow.Lib.Taylor.Fbox e (K.R₀ * K.b) ∪ YMFlow.Lib.Taylor.Fbox e' (K.R₀ * K.b),
      ContDiffAt ℝ 2 (chart (YMFlow.Lib.Taylor.gρ K (magField X t f) f.2) (YMFlow.Lib.Taylor.XB K)
        (translate (coarseZ K.b f.1) (magTilde K.b X t))) 0 := by
  rw [Filter.eventually_all_finset]
  intro f _
  have hR := (YMFlow.Lib.Taylor.contDiffAt_Rρ K f.2 (magA1 X f) 2).eventually (by simp)
  have hcn : Continuous fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N),
      t • YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X))) :
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by fun_prop
  have hcurve := hcn.tendsto' 0 0 (by simp)
  filter_upwards [hcurve.eventually hR] with t ht
  rw [YMFlow.Lib.Taylor.magTilde_eq, show magField X t f = expSU (t • magA1 X f) from
    YMFlow.Lib.Taylor.magField_eq_expMul X t f,
    YMFlow.Lib.Taylor.chart_translate _ _ (YMFlow.Lib.Taylor.dep_gρ K _ f.2), YMFlow.Lib.Taylor.rB_smul]
  have hl : ContDiffAt ℝ 2 (fun w : YMFlow.Lib.Taylor.XB K → Lie N => ((t, (w,
      t • YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X))) :
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)))) 0 :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have h := ht.comp (0 : YMFlow.Lib.Taylor.XB K → Lie N) hl
  exact h

/-- **The split of the second derivative** near `t = 0`. -/
theorem hess_split (e e' : Link ℤ) (Y Y' : Lie N) :
    (fun t => dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magTilde K.b X t) (expMul A (magTilde K.b X t))) 0
      ![e, e'] ![Y, Y']) =ᶠ[𝓝 0] fun t => actionHess W0.toLocalTerms (magTilde K.b X t) e e' Y Y' +
        ∑ f ∈ YMFlow.Lib.Taylor.Fbox e (K.R₀ * K.b) ∪ YMFlow.Lib.Taylor.Fbox e' (K.R₀ * K.b), rhoT K X e e' Y Y' f t := by
  filter_upwards [hρ_eventually K X e e'] with t ht
  rw [YMFlow.Lib.Taylor.hess_eq K W0 _ _ e e' Y Y' ht]
  rfl

/-- **`[tⁿ]` of the second derivative** is the sum of the coefficients. -/
theorem tc_hess_eq (hX : ‖X‖ = 1) (e e' : Link ℤ) (Y Y' : Lie N) (n : ℕ) :
    taylorCoeff n (fun t => dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magTilde K.b X t)
      (expMul A (magTilde K.b X t))) 0 ![e, e'] ![Y, Y']) =
      taylorCoeff n (fun t => actionHess W0.toLocalTerms (magTilde K.b X t) e e' Y Y') +
        ∑ f ∈ YMFlow.Lib.Taylor.Fbox e (K.R₀ * K.b) ∪ YMFlow.Lib.Taylor.Fbox e' (K.R₀ * K.b),
          taylorCoeff n (rhoT K X e e' Y Y' f) := by
  rw [YMFlow.Lib.Misc.taylorCoeff_congr (hess_split K W0 X e e' Y Y') n]
  have h1 := contDiffAt_actionHess K X hX W0 e e' Y Y' n
  have h2 : ContDiffAt ℝ n (fun t => ∑ f ∈ YMFlow.Lib.Taylor.Fbox e (K.R₀ * K.b) ∪
      YMFlow.Lib.Taylor.Fbox e' (K.R₀ * K.b), rhoT K X e e' Y Y' f t) 0 :=
    ContDiffAt.sum fun f _ => contDiffAt_rhoT K X e e' Y Y' f n
  unfold taylorCoeff
  rw [iteratedDeriv_fun_add h1 h2, add_div]
  congr 1
  rw [iteratedDeriv_fun_sum fun f _ => contDiffAt_rhoT K X e e' Y Y' f n, Finset.sum_div]

end Split

section Bound

variable (K : Construction N ε) (X : Lie N)

theorem Fbox_subset (e : Link ℤ) (R : ℕ) :
    YMFlow.Lib.Taylor.Fbox e R ⊆ ballLinks (pdist e.1 0 + R) := by
  intro f hf
  simp only [YMFlow.Lib.Taylor.Fbox, ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true] at hf ⊢
  intro k
  have h1 := hf k
  have h2 := Lib.Series.natAbs_le_pdist_Scaling e.1 k
  omega

theorem abs_sA_le (e : Link ℤ) (R : ℕ) (f : Link ℤ) (hf : f ∈ YMFlow.Lib.Taylor.Fbox e R) :
    |YMFlow.Lib.Critical.sA f| ≤ (pdist e.1 0 : ℝ) + R := by
  have h := Fbox_subset e R hf
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
    and_true] at h
  have h0 := h 0
  have hz : |(f.1 0 : ℝ)| ≤ ((pdist e.1 0 + R : ℕ) : ℝ) := by
    rw [abs_le]
    constructor
    · have := h0.1; exact_mod_cast this
    · have := h0.2; exact_mod_cast this
  unfold YMFlow.Lib.Critical.sA
  split_ifs
  · push_cast at hz; exact hz
  · rw [abs_zero]; positivity

theorem pdist_le_of_ball (e e' : Link ℤ) (p : Pt ℤ) (R : ℕ) (he : ((e.1 - p, e.2) : Link ℤ) ∈ ballLinks R)
    (he' : ((e'.1 - p, e'.2) : Link ℤ) ∈ ballLinks R) : pdist e.1 e'.1 ≤ 2 * R := by
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
    and_true, Pi.sub_apply] at he he'
  rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
  intro k
  have h1 := he k
  have h2 := he' k
  omega

/-- The constant of the coarse part. -/
def CρT (n : ℕ) : ℝ :=
  4 * (2 * ((K.R₀ * K.b : ℕ) : ℝ) + 2) ^ 4 * ((n.factorial : ℝ)⁻¹ * Cρ K X n) *
    ((1 + ((K.R₀ * K.b : ℕ) : ℝ)) * (4 + 3 * (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ))) ^ n *
    Real.exp (c * ((K.R₀ * K.b : ℕ) : ℝ))

theorem CρT_nonneg (n : ℕ) : 0 ≤ CρT (c := c) K X n := by
  unfold CρT
  have := Cρ_nonneg K X n
  positivity

/-- One coarse term, for `f` in the box of `e`. -/
theorem abs_tc_rhoT_le' (hc : 0 < c) (hX : ‖X‖ = 1) (e e' : Link ℤ) (Y Y' : Lie N) (n : ℕ) (f : Link ℤ)
    (hf : f ∈ YMFlow.Lib.Taylor.Fbox e (K.R₀ * K.b)) :
    |taylorCoeff n (rhoT K X e e' Y Y' f)| ≤ (n.factorial : ℝ)⁻¹ * Cρ K X n *
      ((1 + ((K.R₀ * K.b : ℕ) : ℝ)) * (4 + 3 * (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ))) ^ n *
      Real.exp (c * ((K.R₀ * K.b : ℕ) : ℝ)) * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ (2 * n) *
      Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  set R : ℕ := K.R₀ * K.b
  set d : ℝ := (pdist e.1 0 : ℝ)
  set D : ℝ := (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hCρ := Cρ_nonneg K X n
  have h := abs_tc_rhoT_le K X e e' Y Y' f n
  set β := YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y
  set β' := YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'
  set r := YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X)
  have hr0 : 0 ≤ ‖r‖ := norm_nonneg _
  have hs0 : 0 ≤ |YMFlow.Lib.Critical.sA f| := abs_nonneg _
  by_cases hin : ((e.1 - coarseZ K.b f.1, e.2) : Link ℤ) ∈ YMFlow.Lib.Taylor.XB K ∧
      ((e'.1 - coarseZ K.b f.1, e'.2) : Link ℤ) ∈ YMFlow.Lib.Taylor.XB K
  · obtain ⟨he, he'⟩ := hin
    refine h.trans ?_
    have hrB := YMFlow.Lib.Taylor.norm_rB_aT_le K.b hb X hX (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e he
    have hs := abs_sA_le e R f hf
    have hpd : (pdist e.1 e'.1 : ℝ) ≤ 2 * R := by exact_mod_cast pdist_le_of_ball e e' _ R he he'
    have hexp : 1 ≤ Real.exp (c * R) * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hβ : ‖β‖ * ‖β'‖ ≤ ‖Y‖ * ‖Y'‖ :=
      mul_le_mul (YMFlow.Lib.Taylor.norm_rv_le _ _ _ _) (YMFlow.Lib.Taylor.norm_rv_le _ _ _ _) (norm_nonneg _)
        (norm_nonneg _)
    have hQ : (1 + |YMFlow.Lib.Critical.sA f|) * (1 + ‖r‖) ≤ ((1 + R) * (4 + 3 * D)) * (1 + d) ^ 2 := by
      have h1 : 1 + |YMFlow.Lib.Critical.sA f| ≤ (1 + R) * (1 + d) := by nlinarith
      have h2 : 1 + ‖r‖ ≤ (4 + 3 * D) * (1 + d) := by nlinarith
      calc _ ≤ ((1 + R) * (1 + d)) * ((4 + 3 * D) * (1 + d)) :=
            mul_le_mul h1 h2 (by linarith) (by positivity)
        _ = _ := by ring
    have hQn : ((1 + |YMFlow.Lib.Critical.sA f|) * (1 + ‖r‖)) ^ n ≤ ((1 + R) * (4 + 3 * D)) ^ n * (1 + d) ^ (2 * n) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hQ n
    have hY : 0 ≤ ‖Y‖ * ‖Y'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hA : 0 ≤ (n.factorial : ℝ)⁻¹ * Cρ K X n := mul_nonneg (by positivity) hCρ
    have hP : 0 ≤ ((1 + R) * (4 + 3 * D)) ^ n * (1 + d) ^ (2 * n) := by positivity
    have hE : 0 ≤ Real.exp (c * R) * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by positivity
    calc (n.factorial : ℝ)⁻¹ * Cρ K X n * (‖β‖ * ‖β'‖) * ((1 + |YMFlow.Lib.Critical.sA f|) * (1 + ‖r‖)) ^ n
        ≤ (n.factorial : ℝ)⁻¹ * Cρ K X n * (‖Y‖ * ‖Y'‖) * (((1 + R) * (4 + 3 * D)) ^ n * (1 + d) ^ (2 * n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hβ hA) hQn
            (pow_nonneg (mul_nonneg (by linarith) (by linarith)) n) (mul_nonneg hA hY)
      _ ≤ (n.factorial : ℝ)⁻¹ * Cρ K X n * (‖Y‖ * ‖Y'‖) * (((1 + R) * (4 + 3 * D)) ^ n * (1 + d) ^ (2 * n)) *
          (Real.exp (c * R) * Real.exp (-(c / 2 * pdist e.1 e'.1))) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg hA hY) hP) hexp
      _ = _ := by ring
  · have h0 : ‖β‖ * ‖β'‖ = 0 := by
      rcases not_and_or.1 hin with h' | h'
      · rw [show β = 0 from YMFlow.Lib.Taylor.rv_eq_zero _ _ _ _ h', norm_zero, zero_mul]
      · rw [show β' = 0 from YMFlow.Lib.Taylor.rv_eq_zero _ _ _ _ h', norm_zero, mul_zero]
    rw [h0, mul_zero, zero_mul] at h
    refine h.trans ?_
    have hA : 0 ≤ (n.factorial : ℝ)⁻¹ * Cρ K X n := mul_nonneg (by positivity) hCρ
    have hY : 0 ≤ ‖Y‖ * ‖Y'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hP : 0 ≤ ((1 + (R : ℝ)) * (4 + 3 * D)) ^ n := by positivity
    have hE1 : 0 ≤ Real.exp (c * R) := (Real.exp_pos _).le
    have hE2 : 0 ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) := (Real.exp_pos _).le
    have hd2 : 0 ≤ (1 + d) ^ (2 * n) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA hP) hE1) hY) hd2) hE2

/-- **The coarse part.** -/
theorem abs_tc_rho_sum_le (hc : 0 < c) (hX : ‖X‖ = 1) (e e' : Link ℤ) (Y Y' : Lie N) (n : ℕ) :
    |∑ f ∈ YMFlow.Lib.Taylor.Fbox e (K.R₀ * K.b) ∪ YMFlow.Lib.Taylor.Fbox e' (K.R₀ * K.b),
        taylorCoeff n (rhoT K X e e' Y Y' f)| ≤
      CρT (c := c) K X n * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ (2 * n + 4) *
        Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  set R : ℕ := K.R₀ * K.b
  set d : ℝ := (pdist e.1 0 : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  set B : ℝ := (n.factorial : ℝ)⁻¹ * Cρ K X n *
      ((1 + (R : ℝ)) * (4 + 3 * (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ))) ^ n *
      Real.exp (c * (R : ℝ)) * (‖Y‖ * ‖Y'‖) * (1 + d) ^ (2 * n) * Real.exp (-(c / 2 * pdist e.1 e'.1))
  have hB0 : 0 ≤ B := by have := Cρ_nonneg K X n; positivity
  have hsub : ∑ f ∈ YMFlow.Lib.Taylor.Fbox e R ∪ YMFlow.Lib.Taylor.Fbox e' R, taylorCoeff n (rhoT K X e e' Y Y' f) =
      ∑ f ∈ YMFlow.Lib.Taylor.Fbox e R, taylorCoeff n (rhoT K X e e' Y Y' f) := by
    refine (Finset.sum_subset Finset.subset_union_left fun f _ hf => ?_).symm
    have h := abs_tc_rhoT_le K X e e' Y Y' f n
    rw [YMFlow.Lib.Taylor.rv_SB_eq_zero K e f Y hf, norm_zero, zero_mul, mul_zero, zero_mul] at h
    exact abs_nonpos_iff.1 h
  rw [hsub]
  have hcard : ((YMFlow.Lib.Taylor.Fbox e R).card : ℝ) ≤ 4 * (2 * (R : ℝ) + 2) ^ 4 * (1 + d) ^ 4 := by
    have h1 := Finset.card_le_card (Fbox_subset e R)
    rw [YMFlow.Lib.Graphs.card_ballLinks] at h1
    have h2 : ((YMFlow.Lib.Taylor.Fbox e R).card : ℝ) ≤ ((2 * (pdist e.1 0 + R) + 1) ^ 4 * 4 : ℕ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    push_cast
    have h3 : 2 * (d + R) + 1 ≤ (2 * R + 2) * (1 + d) := by nlinarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 4
    rw [mul_pow] at h4
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d + R) + 1) 4]
  calc |∑ f ∈ YMFlow.Lib.Taylor.Fbox e R, taylorCoeff n (rhoT K X e e' Y Y' f)|
      ≤ ∑ f ∈ YMFlow.Lib.Taylor.Fbox e R, |taylorCoeff n (rhoT K X e e' Y Y' f)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ YMFlow.Lib.Taylor.Fbox e R, B := Finset.sum_le_sum fun f hf => abs_tc_rhoT_le' K X hc hX e e' Y Y' n f hf
    _ = (YMFlow.Lib.Taylor.Fbox e R).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (2 * (R : ℝ) + 2) ^ 4 * (1 + d) ^ 4) * B := mul_le_mul_of_nonneg_right hcard hB0
    _ = _ := by simp only [B, CρT]; ring

end Bound

end YMFlow.M3.Proofs.FieldEnergyS
