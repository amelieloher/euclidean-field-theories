module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Compression
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Grad.CoordinateMoments.Gibbs
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# GradCoordinateMoments: the two moment bounds at one field
P2:L3131–3139. The inputs at one coarse field are bundled in `Inputs`. The mean is cubic in
the local scale, and the second moment is the compressed covariance with an error of fourth
order.
-/

public section

namespace SigmaModel.GradCoordinateMoments

open MeasureTheory Finset Matrix
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped RealInnerProductSpace ENNReal NNReal

variable {g : Grid} {d : ℕ}

/-- Block distance of two fine sites. -/
@[expose] noncomputable def blockDist (g : Grid) (x y : g.X) : ℝ :=
  siteDist (g.index x) (g.index y)

theorem blockDist_nonneg (x y : g.X) : 0 ≤ blockDist g x y := Nat.cast_nonneg _

theorem blockDist_comm (x y : g.X) : blockDist g x y = blockDist g y x := by
  unfold blockDist
  rw [Bg.PathGeometry.dist_comm]

theorem blockDist_triangle (x y z : g.X) :
    blockDist g x z ≤ blockDist g x y + blockDist g y z := by
  unfold blockDist
  exact_mod_cast Bg.PathGeometry.dist_triangle _ _ _

/-- The inputs at one coarse field. -/
structure Inputs (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (α ρ a B S KN KJ KZ KT : ℝ) : Prop where
  field : Field D V E
  legal : g.Legal
  alpha : 0 ≤ α
  rate : 10 * α ≤ ρ
  rateA : 4 * α ≤ a
  one_le_b : 1 ≤ D.b
  nonnegKN : 0 ≤ KN
  nonnegKJ : 0 ≤ KJ
  nonnegKZ : 0 ≤ KZ
  symm : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x
  inverse : g.A D.φ D.incoming.K * g.C D.φ D.incoming.K = 1
  cov : ∀ x y, |g.C D.φ D.incoming.K x y| ≤ KN
  row : ∀ x, ∑ y, |g.A D.φ D.incoming.K x y| * (siteDist x y : ℝ)^2 *
    Real.exp (a * siteDist x y / g.L) ≤ B
  potential : ∃ γ, EuclidPotential (D.W V E) γ
  compressedInv : ∃ N : Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ,
    N * compressed D E = 1 ∧
      ∀ c c', |N c c'| ≤ KN * Real.exp (-ρ * ((siteDist c.1 c'.1 : ℝ) / g.L))
  jet : ∀ c : EuclidCoord g.X d,
    let J := fun z => conditionalJet (conditionalRemainder D V E) V z ![Sum.inl c.1]
      ![(EuclideanSpace.single c.2 1, 0)]
    MemLp J 2 (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) 2 J ≤ KJ * localScale D α V c.1 ^ 3
  moment : ∀ x, MemLp (fun z => euclidSite z x) 2 (euclidLaw D.b (D.W V E)) ∧
    euclidLp (euclidLaw D.b (D.W V E)) 2 (fun z => euclidSite z x) ≤ KZ * localScale D α V x
  chord : ∀ x w, ‖D.pred V w - D.pred V x‖ ≤
    KT * Real.exp (2 * α * blockDist g x w) * localScale D α V x
  sum : ∀ x : g.X, ∑ w, Real.exp (-(ρ / 2) * ((siteDist x w : ℝ) / g.L)) ≤ S

namespace Inputs

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
  {α ρ a B S KN KJ KZ KT : ℝ}

theorem scale_nonneg (h : Inputs D V E α ρ a B S KN KJ KZ KT) (x : g.X) :
    0 ≤ localScale D α V x :=
  add_nonneg (Real.rpow_nonneg (le_trans zero_le_one h.one_le_b) _) (edgeAverage_nonneg _ _ _)

theorem scale_shift (h : Inputs D V E α ρ a B S KN KJ KZ KT) (x w : g.X) :
    localScale D α V w ≤ Real.exp (α * blockDist g x w) * localScale D α V x := by
  unfold localScale
  rw [mul_add]
  refine add_le_add ?_ (edgeAverage_shift h.alpha _ _ _)
  exact le_mul_of_one_le_left (Real.rpow_nonneg (le_trans zero_le_one h.one_le_b) _)
    (Real.one_le_exp (mul_nonneg h.alpha (blockDist_nonneg _ _)))

theorem inv_b_le (h : Inputs D V E α ρ a B S KN KJ KZ KT) (x : g.X) :
    D.b⁻¹ ≤ localScale D α V x ^ 2 := by
  have hb : 0 ≤ D.b := le_trans zero_le_one h.one_le_b
  have h1 : D.b⁻¹ = (D.b ^ (-(1/2 : ℝ)))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_neg_one]
    norm_num
  rw [h1]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hb _)
    (le_add_of_nonneg_right (edgeAverage_nonneg _ _ _)) 2

/-- The exponential sum over all coordinates, with a growth factor in the block distance. -/
theorem sum_decay (h : Inputs D V E α ρ a B S KN KJ KZ KT) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 5) (x : g.X) :
    ∑ c : EuclidCoord g.X d, Real.exp (-ρ * ((siteDist x c.1 : ℝ) / g.L)) *
      Real.exp (κ * α * blockDist g x c.1) ≤ Real.exp (2 * κ * α) * (d * S) := by
  have hterm (w : g.X) : Real.exp (-ρ * ((siteDist x w : ℝ) / g.L)) *
      Real.exp (κ * α * blockDist g x w) ≤
      Real.exp (2 * κ * α) * Real.exp (-(ρ / 2) * ((siteDist x w : ℝ) / g.L)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : blockDist g x w ≤ (siteDist x w : ℝ) / g.L + 2 := by
      have := index_dist_le g h.legal x w
      exact this
    set t := (siteDist x w : ℝ) / g.L with ht
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ0 h.alpha)
    have h3 : κ * α * t ≤ ρ / 2 * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht0
      have := mul_le_mul_of_nonneg_right hκ h.alpha
      linarith [h.rate]
    linarith
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, mul_left_comm (Real.exp (2 * κ * α))]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun w _ => hterm w).trans ?_) (Nat.cast_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum x) (Real.exp_nonneg _)

/-- A sum against the decay of the compressed inverse. -/
theorem sum_le (h : Inputs D V E α ρ a B S KN KJ KZ KT) {κ Q : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 5) (hQ : 0 ≤ Q) (x : g.X) (f m : EuclidCoord g.X d → ℝ)
    (hf : ∀ c, |f c| ≤ KN * Real.exp (-ρ * ((siteDist x c.1 : ℝ) / g.L)))
    (hm : ∀ c, |m c| ≤ Q * Real.exp (κ * α * blockDist g x c.1)) :
    |∑ c, f c * m c| ≤ KN * Q * (Real.exp (2 * κ * α) * (d * S)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (c : EuclidCoord g.X d) : |f c * m c| ≤ KN * Q *
      (Real.exp (-ρ * ((siteDist x c.1 : ℝ) / g.L)) *
        Real.exp (κ * α * blockDist g x c.1)) := by
    rw [abs_mul]
    refine (mul_le_mul (hf c) (hm c) (abs_nonneg _)
      (mul_nonneg h.nonnegKN (Real.exp_nonneg _))).trans_eq ?_
    ring
  refine (sum_le_sum fun c _ => hterm c).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum_decay hκ0 hκ x) (mul_nonneg h.nonnegKN hQ)

/-- The two normal factors give the square of the local scale (P2:L3139). -/
theorem abs_normalError_le (h : Inputs D V E α ρ a B S KN KJ KZ KT)
    (c c' : EuclidCoord g.X d) :
    |normalError D V E (g.C D.φ D.incoming.K) c c'| ≤
      B * Real.exp (8 * α) * KN * KT^2 * localScale D α V c.1 * localScale D α V c'.1 *
        Real.exp (2 * α * blockDist g c.1 c'.1) := by
  set A := g.A D.φ D.incoming.K with hA
  set C := g.C D.φ D.incoming.K with hC
  set x := c.1 with hx
  set y := c'.1 with hy
  set Q := KN * KT^2 * localScale D α V x * localScale D α V y *
    Real.exp (2 * α * blockDist g x y) with hQ
  have hlx := h.scale_nonneg x
  have hly := h.scale_nonneg y
  have hQ0 : 0 ≤ Q := by
    have := h.nonnegKN
    positivity
  have hterm (w : g.X) : |A x w * C w y *
      (⟪frameVec E c, D.pred V w⟫ * ⟪D.pred V w, frameVec E c'⟫)| ≤
      |A x w| * (siteDist x w : ℝ)^2 * Real.exp (a * siteDist x w / g.L) *
        (Real.exp (8 * α) * Q) := by
    by_cases hw : w = x
    · have h0 : ⟪frameVec E c, D.pred V w⟫ = 0 := by
        rw [hw, real_inner_comm]
        exact inner_pred_frameVec h.field c
      rw [h0, zero_mul, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (Real.exp_nonneg _)) (mul_nonneg (Real.exp_nonneg _) hQ0)
    have h1 : |⟪frameVec E c, D.pred V w⟫| ≤
        KT * Real.exp (2 * α * blockDist g x w) * localScale D α V x :=
      (abs_inner_frameVec_pred h.field c w).trans (h.chord x w)
    have h2 : |⟪D.pred V w, frameVec E c'⟫| ≤
        KT * Real.exp (2 * α * blockDist g y w) * localScale D α V y := by
      rw [real_inner_comm]
      exact (abs_inner_frameVec_pred h.field c' w).trans (h.chord y w)
    have hd : (1 : ℝ) ≤ (siteDist x w : ℝ)^2 := by
      have h0 : siteDist x w ≠ 0 :=
        fun e => hw ((Bg.PathGeometry.dist_zero_iff x w).mp e).symm
      have : (1 : ℝ) ≤ siteDist x w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      exact one_le_pow₀ this
    have h3 : Real.exp (2 * α * blockDist g x w) * Real.exp (2 * α * blockDist g y w) ≤
        Real.exp (a * siteDist x w / g.L) * Real.exp (8 * α) *
          Real.exp (2 * α * blockDist g x y) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have t1 : blockDist g y w ≤ blockDist g x y + blockDist g x w := by
        rw [blockDist_comm x y]
        exact blockDist_triangle _ _ _
      have t2 : blockDist g x w ≤ (siteDist x w : ℝ) / g.L + 2 := index_dist_le g h.legal x w
      set t := (siteDist x w : ℝ) / g.L with ht
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have t3 := mul_le_mul_of_nonneg_left t1 (mul_nonneg two_pos.le h.alpha)
      have t4 := mul_le_mul_of_nonneg_left t2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.alpha)
      have t5 := mul_le_mul_of_nonneg_right h.rateA ht0
      rw [mul_div_assoc, ← ht]
      linarith
    rw [abs_mul, abs_mul (A x w), abs_mul (⟪frameVec E c, D.pred V w⟫)]
    have h4 : |⟪frameVec E c, D.pred V w⟫| * |⟪D.pred V w, frameVec E c'⟫| ≤
        KT^2 * localScale D α V x * localScale D α V y *
          (Real.exp (a * siteDist x w / g.L) * Real.exp (8 * α) *
            Real.exp (2 * α * blockDist g x y)) := by
      refine (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans ?_
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h3
        (mul_nonneg (mul_nonneg (sq_nonneg KT) hlx) hly))
      ring
    have h5 := mul_le_mul (mul_le_mul_of_nonneg_left (h.cov w y) (abs_nonneg (A x w))) h4
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) h.nonnegKN)
    refine h5.trans ?_
    have h6 : |A x w| ≤ |A x w| * (siteDist x w : ℝ)^2 :=
      le_mul_of_one_le_right (abs_nonneg _) hd
    refine le_of_eq_of_le (b := |A x w| *
      (Real.exp (a * siteDist x w / g.L) * (Real.exp (8 * α) * Q))) (by rw [hQ]; ring) ?_
    refine (mul_le_mul_of_nonneg_right h6 (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (Real.exp_nonneg _) hQ0))).trans_eq ?_
    ring
  change |∑ w, A x w * C w y *
    (⟪frameVec E c, D.pred V w⟫ * ⟪D.pred V w, frameVec E c'⟫)| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => hterm w).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (h.row x)
    (mul_nonneg (Real.exp_nonneg _) hQ0)).trans_eq ?_
  rw [hQ]
  ring

theorem isProbability (h : Inputs D V E α ρ a B S KN KJ KZ KT) :
    IsProbabilityMeasure (euclidLaw D.b (D.W V E)) := by
  obtain ⟨γ, hW⟩ := h.potential
  exact (EuclidNormalize.proof d γ D.b (D.W V E)
    (lt_of_lt_of_le zero_lt_one h.one_le_b) hW).2.2.1

theorem memLp_coord (h : Inputs D V E α ρ a B S KN KJ KZ KT) (c : EuclidCoord g.X d) :
    MemLp (fun z => z c) 2 (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) 2 (fun z => z c) ≤ KZ * localScale D α V c.1 := by
  obtain ⟨hm, hb⟩ := h.moment c.1
  have hle : ∀ z : EuclidCoords g.X d, ‖z c‖ ≤ ‖euclidSite z c.1‖ :=
    fun z => PiLp.norm_apply_le (euclidSite z c.1) c.2
  have hc : MemLp (fun z => z c) 2 (euclidLaw D.b (D.W V E)) :=
    hm.of_le (measurable_pi_apply c).aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hc, le_trans ?_ hb⟩
  exact ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono hc.aestronglyMeasurable hle)

end Inputs

private theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f h : Ω → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    |∫ z, f z * h z ∂μ| ≤ euclidLp μ 2 f * euclidLp μ 2 h := by
  have e : ∫ z, f z * h z ∂μ = ⟪hf.toLp f, hh.toLp h⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]
  rfl

private theorem abs_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    |∫ z, f z ∂μ| ≤ euclidLp μ 2 f := by
  have h := abs_integral_mul_le hf (memLp_const (1 : ℝ) (μ := μ) (p := 2))
  have h1 : euclidLp μ 2 (fun _ : Ω => (1 : ℝ)) = 1 := by
    unfold euclidLp
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
    simp
  simpa only [mul_one, h1] using h

/-- The mean of the coordinates is cubic in the local scale (P2:L3131). -/
theorem mean_bound {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    {α ρ a B S KN KJ KZ KT : ℝ} (h : Inputs D V E α ρ a B S KN KJ KZ KT) (x : g.X) :
    ‖∫ z, euclidSite z x ∂euclidLaw D.b (D.W V E)‖ ≤
      d * (KN * KJ * (Real.exp (6 * α) * (d * S))) * localScale D α V x ^ 3 := by
  set μ := euclidLaw D.b (D.W V E) with hμ
  have := h.isProbability
  have hb : 0 < D.b := lt_of_lt_of_le zero_lt_one h.one_le_b
  obtain ⟨γ, hW⟩ := h.potential
  obtain ⟨N, hN, hNb⟩ := h.compressedInv
  have hgrad (z c) := grad_W h.field h.symm (hW.2.1.1.differentiable (by simp)) z c
  have hid := (moment_identities hb hW (compressed D E) N hN _ hgrad (fun c => (h.jet c).1)
    (fun c => (h.memLp_coord c).1)).1
  have hl := h.scale_nonneg x
  have hcomp (k : Fin d) : |∫ z, z (x, k) ∂μ| ≤
      KN * KJ * (Real.exp (6 * α) * (d * S)) * localScale D α V x ^ 3 := by
    rw [hid (x, k), abs_neg]
    have hQ : 0 ≤ KJ * localScale D α V x ^ 3 := mul_nonneg h.nonnegKJ (pow_nonneg hl 3)
    refine (h.sum_le (κ := 3) (by norm_num) (by norm_num) hQ x _ _
      (fun c => hNb (x, k) c) (fun c => ?_)).trans_eq (by ring_nf)
    refine (abs_integral_le (h.jet c).1).trans ((h.jet c).2.trans ?_)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.scale_nonneg _)
      (h.scale_shift x c.1) 3) h.nonnegKJ).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hint : Integrable (fun z => euclidSite z x) μ := (h.moment x).1.integrable one_le_two
  set m := ∫ z, euclidSite z x ∂μ with hm
  have hmk (k : Fin d) : m k = ∫ z, z (x, k) ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint).symm
  have hsum : ‖m‖ ≤ ∑ k, |m k| := by
    have hr := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr m
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hr
    conv_lhs => rw [← hr]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ => ?_)
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  refine hsum.trans ((sum_le_sum fun k _ => (le_of_eq_of_le (by rw [hmk]) (hcomp k))).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (d : ℝ)]

/-- The second moment of the coordinates is the compressed covariance, up to fourth order
in the local scale (P2:L3132–3139). -/
theorem coordinate_second {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    {α ρ a B S KN KJ KZ KT : ℝ} (h : Inputs D V E α ρ a B S KN KJ KZ KT)
    (x y : g.X) (k l : Fin d) :
    |(∫ z, z (x, k) * z (y, l) ∂euclidLaw D.b (D.W V E)) -
      D.b⁻¹ * compressedCov E (g.C D.φ D.incoming.K) (x, k) (y, l)| ≤
      KN * (Real.exp (6 * α) * (d * S)) * (B * Real.exp (8 * α) * KN * KT^2 + KJ * KZ) *
        Real.exp (3 * α * blockDist g x y) * localScale D α V x ^ 4 := by
  set μ := euclidLaw D.b (D.W V E) with hμ
  have := h.isProbability
  have hb : 0 < D.b := lt_of_lt_of_le zero_lt_one h.one_le_b
  obtain ⟨γ, hW⟩ := h.potential
  obtain ⟨N, hN, hNb⟩ := h.compressedInv
  have hgrad (z c) := grad_W h.field h.symm (hW.2.1.1.differentiable (by simp)) z c
  have hid := (moment_identities hb hW (compressed D E) N hN _ hgrad (fun c => (h.jet c).1)
    (fun c => (h.memLp_coord c).1)).2 (x, k) (y, l)
  set C := g.C D.φ D.incoming.K with hC
  set lx := localScale D α V x with hlx
  have hl : 0 ≤ lx := h.scale_nonneg x
  set e := Real.exp (3 * α * blockDist g x y) with he
  have he0 : 0 ≤ e := Real.exp_nonneg _
  -- the normal error
  set KR := B * Real.exp (8 * α) * KN * KT^2 with hKR
  have hB : 0 ≤ B := le_trans (sum_nonneg fun w _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _)) (h.row x)
  have hKR0 : 0 ≤ KR :=
    mul_nonneg (mul_nonneg (mul_nonneg hB (Real.exp_nonneg _)) h.nonnegKN) (sq_nonneg _)
  have hR (c : EuclidCoord g.X d) : |normalError D V E C c (y, l)| ≤
      KR * lx^2 * e * Real.exp (3 * α * blockDist g x c.1) := by
    refine (h.abs_normalError_le c (y, l)).trans ?_
    have h1 := h.scale_shift x c.1
    have h2 := h.scale_shift x y
    have h3 : Real.exp (2 * α * blockDist g c.1 y) ≤
        Real.exp (2 * α * blockDist g x c.1) * Real.exp (2 * α * blockDist g x y) := by
      rw [← Real.exp_add, ← mul_add]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le h.alpha))
      rw [blockDist_comm x c.1]
      exact blockDist_triangle _ _ _
    have h4 : localScale D α V c.1 * localScale D α V y * Real.exp (2 * α * blockDist g c.1 y) ≤
        lx^2 * e * Real.exp (3 * α * blockDist g x c.1) := by
      refine (mul_le_mul (mul_le_mul h1 h2 (h.scale_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) hl)) h3 (Real.exp_nonneg _)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hl)
          (mul_nonneg (Real.exp_nonneg _) hl))).trans_eq ?_
      have e1 : Real.exp (3 * α * blockDist g x c.1) =
          Real.exp (α * blockDist g x c.1) * Real.exp (2 * α * blockDist g x c.1) := by
        rw [← Real.exp_add]
        ring_nf
      have e2 : e = Real.exp (α * blockDist g x y) * Real.exp (2 * α * blockDist g x y) := by
        rw [he, ← Real.exp_add]
        ring_nf
      rw [e1, e2, hlx]
      ring
    change KR * localScale D α V c.1 * localScale D α V y *
      Real.exp (2 * α * blockDist g c.1 y) ≤ _
    calc _ = KR * (localScale D α V c.1 * localScale D α V y *
          Real.exp (2 * α * blockDist g c.1 y)) := by ring
      _ ≤ KR * (lx^2 * e * Real.exp (3 * α * blockDist g x c.1)) :=
          mul_le_mul_of_nonneg_left h4 hKR0
      _ = _ := by ring
  have hNR : |(N * normalError D V E C) (x, k) (y, l)| ≤
      KN * (KR * lx^2 * e) * (Real.exp (6 * α) * (d * S)) := by
    rw [mul_apply]
    refine (h.sum_le (κ := 3) (by norm_num) (by norm_num)
      (mul_nonneg (mul_nonneg hKR0 (sq_nonneg _)) he0) x _ _
      (fun c => hNb (x, k) c) (fun c => hR c)).trans_eq (by ring_nf)
  -- the Taylor remainder
  have hT : |∑ w, N (x, k) w * ∫ z, conditionalJet (conditionalRemainder D V E) V z
        ![Sum.inl w.1] ![(EuclideanSpace.single w.2 1, 0)] * z (y, l) ∂μ| ≤
      KN * (KJ * KZ * lx^4 * e) * (Real.exp (6 * α) * (d * S)) := by
    refine (h.sum_le (κ := 3) (by norm_num) (by norm_num)
      (mul_nonneg (mul_nonneg (mul_nonneg h.nonnegKJ h.nonnegKZ) (pow_nonneg hl 4)) he0) x _ _
      (fun c => hNb (x, k) c) (fun c => ?_)).trans_eq (by ring_nf)
    refine (abs_integral_mul_le (h.jet c).1 (h.memLp_coord (y, l)).1).trans ?_
    have h1 : euclidLp μ 2 (fun z => conditionalJet (conditionalRemainder D V E) V z
          ![Sum.inl c.1] ![(EuclideanSpace.single c.2 1, 0)]) ≤
        KJ * (Real.exp (α * blockDist g x c.1) * lx)^3 :=
      (h.jet c).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (h.scale_nonneg _) (h.scale_shift x c.1) 3) h.nonnegKJ)
    have h2 : euclidLp μ 2 (fun z => z (y, l)) ≤
        KZ * (Real.exp (α * blockDist g x y) * lx) :=
      (h.memLp_coord (y, l)).2.trans
        (mul_le_mul_of_nonneg_left (h.scale_shift x y) h.nonnegKZ)
    refine (mul_le_mul h1 h2 ENNReal.toReal_nonneg
      (mul_nonneg h.nonnegKJ (pow_nonneg (mul_nonneg (Real.exp_nonneg _) hl) 3))).trans ?_
    have h3 : Real.exp (α * blockDist g x y) ≤ e := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (blockDist_nonneg _ _))
      linarith [h.alpha]
    have e1 : Real.exp (α * blockDist g x c.1)^3 = Real.exp (3 * α * blockDist g x c.1) := by
      rw [← Real.exp_nat_mul, ← mul_assoc]
      norm_num
    rw [mul_pow, e1]
    calc KJ * (Real.exp (3 * α * blockDist g x c.1) * lx^3) *
          (KZ * (Real.exp (α * blockDist g x y) * lx))
        = KJ * KZ * lx^4 * Real.exp (α * blockDist g x y) *
            Real.exp (3 * α * blockDist g x c.1) := by ring
      _ ≤ KJ * KZ * lx^4 * e * Real.exp (3 * α * blockDist g x c.1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 ?_) (Real.exp_nonneg _)
          exact mul_nonneg (mul_nonneg h.nonnegKJ h.nonnegKZ) (pow_nonneg hl 4)
  have hsplit : (∫ z, z (x, k) * z (y, l) ∂μ) - D.b⁻¹ * compressedCov E C (x, k) (y, l) =
      D.b⁻¹ * (N * normalError D V E C) (x, k) (y, l) -
        ∑ w, N (x, k) w * ∫ z, conditionalJet (conditionalRemainder D V E) V z
          ![Sum.inl w.1] ![(EuclideanSpace.single w.2 1, 0)] * z (y, l) ∂μ := by
    rw [hid, ← inv_sub_compressedCov h.field C h.inverse N hN, Matrix.sub_apply]
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  have h1 : |D.b⁻¹ * (N * normalError D V E C) (x, k) (y, l)| ≤
      lx^2 * (KN * (KR * lx^2 * e) * (Real.exp (6 * α) * (d * S))) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact mul_le_mul (h.inv_b_le x) hNR (abs_nonneg _) (sq_nonneg _)
  exact (add_le_add h1 hT).trans_eq (by ring)

end SigmaModel.GradCoordinateMoments
