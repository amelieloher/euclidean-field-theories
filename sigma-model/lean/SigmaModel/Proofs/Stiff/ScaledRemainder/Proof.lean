module

public import SigmaModel.Statements.Stiff.ScaledParts
public import SigmaModel.Proofs.Stiff.ScaledRemainder.Bound
public import SigmaModel.Proofs.Stiff.ScaledRemainder.Moments
import SigmaModel.Proofs.Euclid.Gibbs.Normalize
import SigmaModel.Proofs.Stiff.Inverse.Weights
import SigmaModel.Proofs.Stiff.RegularChartIdentity.Proof
import SigmaModel.Proofs.Stiff.ScaledLaw.Proof

/-!
# `ScaledRemainder` (P2:L2714–2716)

The remainder of the expansion of the scaled potential. A mixed derivative of order `n` of the
error is `b s^n` times the Taylor remainder of order `8 - n` of the same derivative of `𝓑` at
`s y`, with `s = b^(-1/2)`, plus, for one coordinate, the derivative of the terms of degree six
and more of the logarithm of the area. Both are of order `b^(-3)` times a polynomial weight in
`y`, whose moments under the scaled law are bounded by `ScaledLaw`.

The statement is proved here from `PoleCoreJets` (the derivatives of total order eight) and
`PolePolynomials` (the term of degree seven vanishes).
-/

public section

open Finset MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped ContDiff Matrix ENNReal NNReal

namespace SigmaModel.ScaledRemainder

variable {g : Grid} {d : ℕ}

/-- The sum of the moments of the weight of a bound for the derivatives. -/
private theorem mom_weights {μ : Measure (EuclidCoords g.X d)} [IsProbabilityMeasure μ]
    (p₁ : ℝ≥0) (hp₁ : 2 ≤ p₁) {Λ₀ σ κ rate : ℝ} (hΛ₀ : 0 ≤ Λ₀) (hκ : κ ≤ rate)
    (hcoord : ∀ c, Mom μ ((64 * p₁ : ℝ≥0) : ℝ≥0∞) (fun y => y c) Λ₀) (Y : g.Y)
    (hσ : ∑ x : g.X, Real.exp (-κ * siteDist Y (g.index x)) ≤ σ) :
    (∀ x, Mom μ (32 * (p₁ : ℝ≥0∞)) (fun y => weight y x) (1 + d * Λ₀ ^ 2)) ∧
    Mom μ (32 * (p₁ : ℝ≥0∞)) (fun y => siteWeight rate y Y) (1 + σ * (d * Λ₀ ^ 2)) ∧
    Mom μ (16 * (p₁ : ℝ≥0∞)) (fun y => spread κ Y y)
      (d * σ * (Λ₀ * (1 + d * Λ₀ ^ 2))) := by
  have hp : (1 : ℝ≥0∞) ≤ p₁ := by exact_mod_cast le_trans (by norm_num : (1 : ℝ≥0) ≤ 2) hp₁
  have hq : ((64 * p₁ : ℝ≥0) : ℝ≥0∞) = 64 * (p₁ : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    rfl
  have h32 : (1 : ℝ≥0∞) ≤ 32 * p₁ := one_le_mul (by norm_num) hp
  have h16 : (1 : ℝ≥0∞) ≤ 16 * p₁ := one_le_mul (by norm_num) hp
  have hle (a b : ℝ≥0∞) (h : a ≤ b) : a * (p₁ : ℝ≥0∞) ≤ b * p₁ := mul_le_mul_left h _
  have hsq (c : EuclidCoord g.X d) :
      Mom μ (32 * (p₁ : ℝ≥0∞)) (fun y => y c * y c) (Λ₀ * Λ₀) := by
    refine (hcoord c).mul (hcoord c) ?_
    rw [hq, ← mul_assoc]
    exact hle _ _ (by norm_num)
  have hsite (x : g.X) :
      Mom μ (32 * (p₁ : ℝ≥0∞)) (fun y => ‖euclidSite y x‖ ^ 2) (d * Λ₀ ^ 2) := by
    have h := mom_sum (μ := μ) h32 (univ : Finset (Fin d)) fun a _ => hsq (x, a)
    have he : (fun y : EuclidCoords g.X d => ‖euclidSite y x‖ ^ 2) =
        fun y => ∑ a, y (x, a) * y (x, a) := by
      funext y
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl fun a _ => sq _
    rw [he]
    refine h.mono_const (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  have hw (x : g.X) : Mom μ (32 * (p₁ : ℝ≥0∞)) (fun y => weight y x) (1 + d * Λ₀ ^ 2) := by
    have h1 := mom_const (μ := μ) (q := 32 * (p₁ : ℝ≥0∞))
      (zero_lt_one.trans_le h32).ne' (1 : ℝ)
    rw [abs_one] at h1
    exact h1.add (hsite x) h32
  have hσ0 : 0 ≤ σ := (sum_nonneg fun _ _ => Real.exp_nonneg _).trans hσ
  refine ⟨hw, ?_, ?_⟩
  · have h1 := mom_const (μ := μ) (q := 32 * (p₁ : ℝ≥0∞))
      (zero_lt_one.trans_le h32).ne' (1 : ℝ)
    rw [abs_one] at h1
    have h2 := mom_sum (μ := μ) h32 (univ : Finset g.X) fun x _ =>
      (hsite x).const_mul (Real.exp (-rate * siteDist Y (g.index x)))
    refine h1.add (h2.mono_const ?_) h32
    refine le_trans (sum_le_sum fun x _ => ?_)
      ((sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right hσ (by positivity)))
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hκ) (Nat.cast_nonneg _)
  · have hterm (c : EuclidCoord g.X d) : Mom μ (16 * (p₁ : ℝ≥0∞))
        (fun y => |y c| * weight y c.1) (Λ₀ * (1 + d * Λ₀ ^ 2)) := by
      refine ((hcoord c).abs.mono_exp (r := 32 * (p₁ : ℝ≥0∞)) ?_).mul (hw c.1) ?_
      · rw [hq]
        exact hle _ _ (by norm_num)
      · rw [← mul_assoc]
        exact hle _ _ (by norm_num)
    have h := mom_sum (μ := μ) h16 (univ : Finset (EuclidCoord g.X d)) fun c _ =>
      (hterm c).const_mul (Real.exp (-κ * siteDist Y (g.index c.1)))
    refine h.mono_const ?_
    simp only [abs_of_nonneg (Real.exp_nonneg _)]
    rw [← sum_mul, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _)

/-- The powers of the strength in the Taylor remainder of order `8 - n`. -/
private theorem strength_powers {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : n ≤ 8) :
    b * (√b)⁻¹ ^ n * (√b)⁻¹ ^ (8 - n) = b⁻¹ ^ 3 := by
  have h2 : (√b)⁻¹ ^ 2 = b⁻¹ := by rw [inv_pow, Real.sq_sqrt hb.le]
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hn, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, h2,
    pow_succ b⁻¹ 3, mul_left_comm, mul_inv_cancel₀ hb.ne', mul_one]

/-- The radius conditions on the strength, which absorb the losses of the cutoff. -/
private theorem large_strength {τ b : ℝ} (hτ : 0 < τ) (h1 : 1024 * τ⁻¹ ^ 10 ≤ b) {x n : ℝ}
    (hx : x = (√b)⁻¹) (hfar : τ / 32 ≤ x * n) : (τ ^ 8)⁻¹ ≤ n ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h1
  have h2 : x ^ 2 = b⁻¹ := by rw [hx, inv_pow, Real.sq_sqrt hb.le]
  have h3 : (τ / 32) ^ 2 ≤ b⁻¹ * n ^ 2 := by
    rw [← h2, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hfar 2
  rw [inv_mul_eq_div, le_div_iff₀ hb] at h3
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 (sq_nonneg (τ / 32))).trans h3)
  have hτ0 := hτ.ne'
  rw [inv_pow]
  field_simp
  ring

end SigmaModel.ScaledRemainder

namespace SigmaModel

open ScaledRemainder

/-- P2:L2714–2716. The remainder of the expansion, from the derivatives at the pole and the
vanishing of the term of degree seven. -/
theorem ScaledRemainder.proof_of (hJ : PoleCoreJets.Stmt) (hP : PolePolynomials.Stmt) :
    ScaledRemainder.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rate, hrate, hJ⟩ := hJ d hd c B a hc hB ha trunc
  intro csp hcsp
  obtain ⟨L₁, hL₁, hJ⟩ := hJ csp hcsp
  obtain ⟨L₂, _, hP⟩ := hP d hd c B a hc hB ha trunc csp hcsp
  obtain ⟨L₃, _, hlaw⟩ :=
    ScaledLaw.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial csp hcsp
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _),
    fun L hL h8 M hM M' p hM' hp p₁ hp₁ => ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL10 : 10 ≤ L := hL₁.trans hL1
  obtain ⟨C, τ₁, hC, hτ₁, hτ₁1, hJ⟩ := hJ L hL1 h8 M hM
  obtain ⟨_, τ₂, _, hτ₂, _, hP⟩ := hP L hL2 h8 M hM
  have h64 : (2 : ℝ≥0) ≤ 64 * p₁ := hp₁.trans (le_mul_of_one_le_left zero_le (by norm_num))
  obtain ⟨Λ₀, hΛ₀, hlaw⟩ := hlaw L hL3 h8 (64 * p₁) h64
  obtain ⟨K, hK0, harea⟩ := fderiv_areaRest_bound (d := d) trunc
  set σ : ℝ := ((L + 1 : ℕ) : ℝ) ^ 2 * DriftHighPrediction.latticeExpSum (rate / 8) with hσ
  set P₀ : ℝ := 1 + d * Λ₀ ^ 2 with hP₀
  set W₀ : ℝ := 1 + σ * (d * Λ₀ ^ 2) with hW₀
  set Φ₀ : ℝ := d * σ * (Λ₀ * P₀) with hΦ₀
  have hσ0 : 0 ≤ σ := by
    have h : 0 ≤ DriftHighPrediction.latticeExpSum (rate / 8) :=
      tsum_nonneg fun _ => Real.exp_nonneg _
    positivity
  have hP1 : 1 ≤ P₀ := le_add_of_nonneg_right (by positivity)
  have hW1 : 0 ≤ W₀ := by positivity
  have hΦ1 : 0 ≤ Φ₀ := by positivity
  set Λ : ℝ := C * (W₀ * P₀ * (1 + Φ₀) ^ 7) + K * P₀ ^ 4 + 1 with hΛ
  refine ⟨Λ, by positivity, fun Cc ac hCc hac => ?_⟩
  obtain ⟨τ₃, σ₀, hτ₃, hτ₃1, hσ₀, hσ₀1, hlaw⟩ := hlaw M hM M' p hM' hp Cc ac hCc hac
  refine ⟨min τ₁ (min τ₂ τ₃), σ₀, lt_min hτ₁ (lt_min hτ₂ hτ₃),
    (min_le_left _ _).trans_lt hτ₁1, hσ₀, hσ₀1,
    fun tests htests hradii j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨hτ, hτle, hrest⟩ := hradii
  have hτ1 : tests.τ ≤ τ₁ := hτle.trans (min_le_left _ _)
  have hτ2 : tests.τ ≤ τ₂ := hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : tests.τ ≤ τ₃ := hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτlt : tests.τ < 1 := hτ1.trans_lt hτ₁1
  obtain ⟨b₁, hb₁, hlaw⟩ := hlaw tests htests ⟨hτ, hτ3, hrest⟩ j Ader Ch ch hCh hch
  refine ⟨max b₁ (max (1024 * tests.τ⁻¹ ^ 10) ((32 / tests.τ) ^ 7)),
    hb₁.trans (le_max_left _ _), fun g hgL D hφD htD htrD hrD hbD hin P₂ P₄ hrep => ?_⟩
  intro t μ err J C₀ hJC
  have hbb₁ : b₁ ≤ D.b := (le_max_left _ _).trans hbD
  have hb1024 : 1024 * tests.τ⁻¹ ^ 10 ≤ D.b :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hbD
  have hb7 : (32 / tests.τ) ^ 7 ≤ D.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hbD
  have hb1 : 1 ≤ D.b := hb₁.trans hbb₁
  have hb : 0 < D.b := zero_lt_one.trans_le hb1
  obtain ⟨⟨U, γ, hfam, hU0⟩, hmom⟩ := hlaw g hgL D hφD htD htrD hrD hbb₁ hin
  obtain ⟨hleg, hbump, -, hprec, hquad, hreg, hτb, -, -⟩ := id hin
  have hτD : 0 < D.tests.τ := htD ▸ hτ
  have hτDlt : D.tests.τ < 1 := htD ▸ hτlt
  have hU : IsOpen U := hfam.1.1
  have hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.scaledW) (U ×ˢ Set.univ) := hfam.1.2.1
  have : IsProbabilityMeasure μ :=
    (EuclidNormalize.proof d γ 1 (D.scaledW 0) one_pos (hfam.2.1 0 hU0)).2.2.1
  have hT : PoleTerms D := by
    have h := RegularChartIdentity.proof d hd g D c B a csp M' p Cc ac Ch ch vh M Ader j hc
      (hgL ▸ hL10) hin
    exact ⟨h.1, h.2.1, (hP g hgL hleg D hbump htrD hτD (htD ▸ hτ2) hτb hprec hquad M' p hM'
      hreg).1⟩
  have herr : err = errFun D := by
    funext θ y
    simp only [err, t, errFun, hrep]
  rw [herr]
  set s := (√D.b)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hb)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hb1)
  have hs2 : s ^ 2 = D.b⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hb.le]
  have ht3 : t ^ 3 = s ^ 6 := by
    change D.b⁻¹ ^ 3 = s ^ 6
    rw [← hs2, ← pow_mul]
  have hn : 1 ≤ J.length + C₀.length ∧ J.length + C₀.length ≤ 6 ∧ C₀.length ≤ 1 := by
    rcases hJC with ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩
    · simp only [List.length_nil, zero_add]
      omega
    · simp only [List.length_nil, add_zero]
      omega
  obtain ⟨hn1, hn6, hC1⟩ := hn
  -- the block at which the weights are read
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y₁ ∈ (J.map (fun k : g.Y × Fin d => (.inr k.1 : g.X ⊕ g.Y)) ++
      C₀.map fun k : EuclidCoord g.X d => (.inl k.1 : g.X ⊕ g.Y)).map (blockLabel g) := by
    refine List.exists_mem_of_length_pos ?_
    rw [List.length_map, List.length_append, List.length_map, List.length_map]
    omega
  -- the bounds at the pole
  have htop : TopJets D C rate J := by
    intro z C' hlen
    have h := ((hJ g hgL hleg D hbump htrD hτD (htD ▸ hτ1) hτb hprec hquad M' p hM' hreg) z).2
      J C' (by omega) (by omega)
    exact h
  have hfar : ∀ y : EuclidCoords g.X d, ∀ x, D.tests.τ / 32 ≤ s * ‖euclidSite y x‖ →
      (D.tests.τ ^ 8)⁻¹ ≤ ‖euclidSite y x‖ ^ 2 := fun y x h =>
    large_strength hτD (htD ▸ hb1024) hs h
  have hΦ := contDiffOn_core D hb hτD hτDlt hW
  have hO : IsOpen {p : Joint g d | (√D.b) • p.1 ∈ U} :=
    hU.preimage (continuous_fst.const_smul (√D.b))
  have hO0 : ∀ z, ((0, z) : Joint g d) ∈ {p : Joint g d | (√D.b) • p.1 ∈ U} := fun z => by
    simpa using hU0
  have hsmall : (32 / D.tests.τ) ^ 7 * s ^ 2 ≤ 1 := by
    rw [hs2, htD, ← div_eq_mul_inv, div_le_one hb]
    exact hb7
  -- the pointwise bound
  set N := 8 - (J.length + C₀.length) with hN
  set Q := fun y : EuclidCoords g.X d => (C₀.map fun c => weight y c.1).prod with hQ
  set A := fun y : EuclidCoords g.X d => (C₀.map fun c => weight y c.1 ^ 4).prod with hA
  have hpoint (y : EuclidCoords g.X d) : |euclidJet (errFun D) J C₀ 0 y| ≤
      t ^ 3 * (C * (siteWeight rate y Y₁ * Q y * spread (rate / 8) Y₁ y ^ N) + K * A y) := by
    rw [euclidJet_errFun D hb hτD hτDlt hU hU0 hW hT, ← hs]
    refine (abs_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have h := abs_remainder_le D hC.le hrate.le hs0.le hs1 hO hΦ hO0 J C₀ hn1 hn6 htop y
        (hfar y) Y₁ hY₁
      rw [abs_mul, abs_of_nonneg (mul_nonneg hb.le (pow_nonneg hs0.le _))]
      refine (mul_le_mul_of_nonneg_left h (mul_nonneg hb.le (pow_nonneg hs0.le _))).trans_eq ?_
      have hpow : D.b * s ^ (J.length + C₀.length) * s ^ N = t ^ 3 :=
        strength_powers hb (by omega)
      rw [← hN, ← hpow]
      ring
    · have h := abs_dirs_area_le D hτD hτDlt hK0 (harea D.tests.τ s hτD hτDlt hs0 hs1 hsmall
        |> fun h => htrD.symm ▸ h) J C₀ hJC y
      rw [ht3]
      refine h.trans_eq ?_
      simp only [A, weight]
      ring
  -- the moments
  have hcoord (c : EuclidCoord g.X d) :
      Mom μ ((64 * p₁ : ℝ≥0) : ℝ≥0∞) (fun y => y c) Λ₀ :=
    mom_of_memLp (hmom c).1 (hmom c).2
  have hsum : ∑ x : g.X, Real.exp (-(rate / 8) * siteDist Y₁ (g.index x)) ≤ σ := by
    have h := ConditionalInverse.block_exp_sum hleg (rate / 8) (by positivity) Y₁
    rwa [hgL] at h
  obtain ⟨hw, hWm, hΦm⟩ := mom_weights p₁ hp₁ (rate := rate) hΛ₀.le (by linarith) hcoord Y₁ hsum
  have hp : (1 : ℝ≥0∞) ≤ p₁ := by exact_mod_cast le_trans (by norm_num : (1 : ℝ≥0) ≤ 2) hp₁
  have hle (a b : ℝ≥0∞) (h : a ≤ b) : a * (p₁ : ℝ≥0∞) ≤ b * p₁ := mul_le_mul_left h _
  have h32 : (1 : ℝ≥0∞) ≤ 32 * p₁ := one_le_mul (by norm_num) hp
  have hQm : Mom μ (32 * (p₁ : ℝ≥0∞)) Q P₀ ∧ Mom μ (p₁ : ℝ≥0∞) A (P₀ ^ 4) := by
    have h1 (q : ℝ≥0∞) (hq : q ≠ 0) (M₁ : ℝ) (hM₁ : 1 ≤ M₁) :
        Mom μ q (fun _ => (1 : ℝ)) M₁ := (mom_const hq (1 : ℝ)).mono_const (by rwa [abs_one])
    match C₀, hC1 with
    | [], _ =>
      simp only [hQ, hA, List.map_nil, List.prod_nil]
      exact ⟨h1 _ (zero_lt_one.trans_le h32).ne' _ hP1,
        h1 _ (zero_lt_one.trans_le hp).ne' _ (one_le_pow₀ hP1)⟩
    | [c₁], _ =>
      simp only [hQ, hA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      refine ⟨hw c₁.1, (hw c₁.1).pow 4 ?_⟩
      exact hle _ _ (by norm_num)
  have hbound : Mom μ (p₁ : ℝ≥0∞)
      (fun y => t ^ 3 * (C * (siteWeight rate y Y₁ * Q y * spread (rate / 8) Y₁ y ^ N) +
        K * A y)) (Λ * t ^ 3) := by
    have hWQ : Mom μ (2 * (p₁ : ℝ≥0∞)) (fun y => siteWeight rate y Y₁ * Q y) (W₀ * P₀) := by
      refine hWm.mul hQm.1 ?_
      rw [← mul_assoc]
      exact hle _ _ (by norm_num)
    have hΦN : Mom μ (2 * (p₁ : ℝ≥0∞)) (fun y => spread (rate / 8) Y₁ y ^ N) (Φ₀ ^ N) := by
      refine hΦm.pow N ?_
      rw [← mul_assoc]
      refine hle _ _ ?_
      have h : N * 2 ≤ 16 := by omega
      exact_mod_cast h
    have hprod := hWQ.mul hΦN (r := (p₁ : ℝ≥0∞)) le_rfl
    have h := (((hprod.const_mul C).add (hQm.2.const_mul K) hp).const_mul (t ^ 3))
    refine h.mono_const ?_
    have ht0 : 0 ≤ t ^ 3 := pow_nonneg (inv_nonneg.2 hb.le) 3
    rw [abs_of_nonneg ht0, abs_of_nonneg hC.le, abs_of_nonneg hK0, mul_comm Λ]
    refine mul_le_mul_of_nonneg_left ?_ ht0
    have hpow : Φ₀ ^ N ≤ (1 + Φ₀) ^ 7 :=
      (pow_le_pow_left₀ hΦ1 (le_add_of_nonneg_left zero_le_one) N).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right hΦ1) (by omega))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hW1 (zero_le_one.trans hP1))) hC.le
    rw [hΛ]
    linarith
  have hfin : Mom μ (p₁ : ℝ≥0∞) (euclidJet (errFun D) J C₀ 0) (Λ * t ^ 3) :=
    hbound.of_abs_le
      (continuous_euclidJet_errFun D hb hτD hτDlt hU hU0 hW hT J C₀).aestronglyMeasurable hpoint
  exact ⟨hfin.memLp, hfin.toReal_le⟩

end SigmaModel
