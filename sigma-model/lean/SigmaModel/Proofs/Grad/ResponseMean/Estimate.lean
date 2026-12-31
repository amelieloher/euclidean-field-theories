module

public import SigmaModel.Proofs.Grad.ResponseMean.Tools
public import SigmaModel.Proofs.Grad.ResponseMean.Jet
public import SigmaModel.Proofs.Grad.CoordinateMoments.Estimates
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize

/-!
# GradResponseMean: the two estimates at one coarse field
P2:L3169–3178. The mean of the source is of order `l² t`, and the mean of the response solves
`A^E π[r] = -π[∂_z Ẇ] - π[D_zz r]`, which is inverted with the decay of the compressed inverse.
The local scales `l` and edge averages `t` enter as functions with their two shift bounds.
-/

public section

namespace SigmaModel.GradResponseMean

open MeasureTheory Finset Matrix
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.GradCoordinateMoments
open scoped ENNReal NNReal

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

/-- A coordinate has at most the `L²` norm of its site. -/
theorem memLp_coord {μ : Measure (EuclidCoords g.X d)}
    {f : EuclidCoords g.X d → EuclidCoords g.X d} {x : g.X}
    (hf : MemLp (fun z => euclidSite (f z) x) 2 μ) (k : Fin d) :
    MemLp (fun z => f z (x, k)) 2 μ ∧
      euclidLp μ 2 (fun z => f z (x, k)) ≤ euclidLp μ 2 (fun z => euclidSite (f z) x) := by
  have hle : ∀ z, ‖f z (x, k)‖ ≤ ‖euclidSite (f z) x‖ :=
    fun z => PiLp.norm_apply_le (euclidSite (f z) x) k
  have hm : AEStronglyMeasurable (fun z => f z (x, k)) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  have hc : MemLp (fun z => f z (x, k)) 2 μ := hf.of_le hm (ae_of_all _ hle)
  exact ⟨hc, ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono hc.aestronglyMeasurable hle)⟩

/-- A local scale and an edge average at the blocks, with their growth under a shift. -/
structure Scales (g : Grid) (α : ℝ) (l t : g.X → ℝ) : Prop where
  alpha : 0 ≤ α
  l_nonneg : ∀ x, 0 ≤ l x
  l_le : ∀ x, l x ≤ 2
  t_nonneg : ∀ x, 0 ≤ t x
  l_shift : ∀ x y, l y ≤ Real.exp (α * blockDist g x y) * l x
  t_shift : ∀ x y, t y ≤ Real.exp (α * blockDist g x y) * t x

variable {α c S CK CM : ℝ} {l t : g.X → ℝ}

/-- The mean of the source gains one power of the local scale (P2:L3170, L3177). -/
theorem abs_integral_source_le (hs : Scales g α l t) (hαc : 4 * α ≤ c)
    (hS : ∀ x : g.X, ∑ y, Real.exp (-(c / 2) * blockDist g x y) ≤ S)
    (hCK : 0 ≤ CK) (hCM : 0 ≤ CM) {μ : Measure (EuclidCoords g.X d)} [IsProbabilityMeasure μ]
    {f : EuclidCoords g.X d → EuclidCoords g.X d} (x : g.X)
    (K : g.X → Amb d →L[ℝ] Amb d)
    (hK : ∀ y, ‖K y‖ ≤ CK * Real.exp (-c * blockDist g x y) * t x)
    (hrest : MemLp (fun z => euclidSite (f z) x - ∑ y, K y (euclidSite z y)) 2 μ)
    (hrestle : euclidLp μ 2 (fun z => euclidSite (f z) x - ∑ y, K y (euclidSite z y)) ≤
      CK * l x ^ 2 * t x)
    (hz : ∀ y, MemLp (fun z => euclidSite z y) 2 μ)
    (hmean : ∀ y, ‖∫ z, euclidSite z y ∂μ‖ ≤ CM * l y ^ 3) (k : Fin d) :
    |∫ z, f z (x, k) ∂μ| ≤ (CK + 2 * CK * CM * S) * l x ^ 2 * t x := by
  have hzint (y : g.X) : Integrable (fun z : EuclidCoords g.X d => euclidSite z y) μ :=
    (hz y).integrable one_le_two
  have hKint (y : g.X) : Integrable (fun z => K y (euclidSite z y)) μ :=
    (K y).integrable_comp (hzint y)
  have hsumint : Integrable (fun z => ∑ y, K y (euclidSite z y)) μ :=
    integrable_finsetSum _ fun y _ => hKint y
  have hfint : Integrable (fun z => euclidSite (f z) x) μ :=
    ((hrest.integrable one_le_two).add hsumint).congr
      (ae_of_all _ fun z => sub_add_cancel _ _)
  have hcoord : ∫ z, f z (x, k) ∂μ = (∫ z, euclidSite (f z) x ∂μ) k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hfint
  have hsplit : ∫ z, euclidSite (f z) x ∂μ =
      (∫ z, (euclidSite (f z) x - ∑ y, K y (euclidSite z y)) ∂μ) +
        ∑ y, K y (∫ z, euclidSite z y ∂μ) := by
    rw [integral_sub hfint hsumint, integral_finsetSum _ fun y _ => hKint y]
    simp only [(K _).integral_comp_comm (hzint _)]
    abel
  have hlx := hs.l_nonneg x
  have htx := hs.t_nonneg x
  have hterm (y : g.X) : ‖K y (∫ z, euclidSite z y ∂μ)‖ ≤
      2 * CK * CM * l x ^ 2 * t x * Real.exp (-(c / 2) * blockDist g x y) := by
    set e := Real.exp (α * blockDist g x y) with he
    have hly := hs.l_nonneg y
    have h3 : l y ^ 3 ≤ 2 * (e * l x) ^ 2 := by
      rw [pow_succ']
      exact mul_le_mul (hs.l_le y) (pow_le_pow_left₀ hly (hs.l_shift x y) 2) (sq_nonneg _)
        zero_le_two
    have hexp : Real.exp (-c * blockDist g x y) * e ^ 2 ≤
        Real.exp (-(c / 2) * blockDist g x y) := by
      rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hαc (blockDist_nonneg x y)
      have := mul_nonneg hs.alpha (blockDist_nonneg x y)
      push_cast
      linarith
    refine ((K y).le_opNorm _).trans ?_
    refine (mul_le_mul (hK y) ((hmean y).trans (mul_le_mul_of_nonneg_left h3 hCM))
      (norm_nonneg _) (mul_nonneg (mul_nonneg hCK (Real.exp_nonneg _)) htx)).trans ?_
    have hpos : 0 ≤ 2 * CK * CM * l x ^ 2 * t x := by positivity
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hexp hpos)
    ring
  have hsum : ‖∑ y, K y (∫ z, euclidSite z y ∂μ)‖ ≤ 2 * CK * CM * S * l x ^ 2 * t x := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => hterm y).trans ?_)
    rw [← mul_sum]
    have hpos : 0 ≤ 2 * CK * CM * l x ^ 2 * t x := by positivity
    exact (mul_le_mul_of_nonneg_left (hS x) hpos).trans_eq (by ring)
  have hnorm : ‖∫ z, euclidSite (f z) x ∂μ‖ ≤ (CK + 2 * CK * CM * S) * l x ^ 2 * t x := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_integral_le_euclidLp hrest).trans hrestle) hsum).trans_eq ?_
    ring
  rw [hcoord, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ k).trans hnorm

/-- The sum over the fine coordinates against the decay of the compressed inverse. -/
theorem sum_inverse_decay (hg : g.Legal) {ρ S₀ : ℝ} (hα : 0 ≤ α) (hρ : 10 * α ≤ ρ)
    (hS : ∀ x : g.X, ∑ w, Real.exp (-(ρ / 2) * ((siteDist x w : ℝ) / g.L)) ≤ S₀) (x : g.X) :
    ∑ e : EuclidCoord g.X d, Real.exp (-ρ * ((siteDist x e.1 : ℝ) / g.L)) *
      Real.exp (3 * α * blockDist g x e.1) ≤ Real.exp (6 * α) * (d * S₀) := by
  have hterm (w : g.X) : Real.exp (-ρ * ((siteDist x w : ℝ) / g.L)) *
      Real.exp (3 * α * blockDist g x w) ≤
      Real.exp (6 * α) * Real.exp (-(ρ / 2) * ((siteDist x w : ℝ) / g.L)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : blockDist g x w ≤ (siteDist x w : ℝ) / g.L + 2 := index_dist_le g hg x w
    set s := (siteDist x w : ℝ) / g.L with hs
    have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hα)
    have h3 : 3 * α * s ≤ ρ / 2 * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs0
    linarith
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, mul_left_comm (Real.exp (6 * α))]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun w _ => hterm w).trans ?_) (Nat.cast_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hS x) (Real.exp_nonneg _)

/-- The mean of the response (P2:L3171–3178). -/
theorem norm_integral_response_le (h : Field D V E) (hg : g.Legal)
    (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (hb : 0 < D.b) {γ : ℝ} (hW : EuclidPotential (D.W V E) γ)
    {ρ KN S₀ CJ CU CS cJ : ℝ} (hαρ : 10 * α ≤ ρ) (hKN : 0 ≤ KN)
    (N : Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ) (hN : N * compressed D E = 1)
    (hNb : ∀ c c', |N c c'| ≤ KN * Real.exp (-ρ * ((siteDist c.1 c'.1 : ℝ) / g.L)))
    (hS₀ : ∀ x : g.X, ∑ w, Real.exp (-(ρ / 2) * ((siteDist x w : ℝ) / g.L)) ≤ S₀)
    {P : EuclidCoords g.X d → ℝ} {r : EuclidCoords g.X d → EuclidCoords g.X d}
    {dr : EuclidCoords g.X d → EuclidIndex g.X d 1 → EuclidCoord g.X d → ℝ}
    (hsol : EuclidSolves (j := 1) D.b (D.W V E) (fun z A => -euclidGrad P z (A 0))
      (fun z A => r z (A 0)) dr)
    (hs : Scales g α l t) (hαc : 4 * α ≤ cJ)
    (hS : ∀ x : g.X, ∑ y, Real.exp (-(cJ / 2) * blockDist g x y) ≤ S)
    (hCJ : 0 ≤ CJ) (hCU : 0 ≤ CU) (hCS : 0 ≤ CS)
    (hjet : ∀ e c : EuclidCoord g.X d,
      MemLp (jetTwo D V E e c) 2 (euclidLaw D.b (D.W V E)) ∧
        euclidLp (euclidLaw D.b (D.W V E)) 2 (jetTwo D V E e c) ≤
          CJ * l c.1 ^ 2 * Real.exp (-cJ * blockDist g c.1 e.1))
    (hresp : ∀ y, MemLp (fun z => euclidSite (r z) y) 2 (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) 2 (fun z => euclidSite (r z) y) ≤ CU * l y * t y)
    (hsource : ∀ c : EuclidCoord g.X d,
      |∫ z, euclidGrad P z c ∂euclidLaw D.b (D.W V E)| ≤ CS * l c.1 ^ 2 * t c.1)
    (x : g.X) :
    ‖∫ z, euclidSite (r z) x ∂euclidLaw D.b (D.W V E)‖ ≤
      d * (KN * (CS + 2 * CJ * CU * (d * S)) * (Real.exp (6 * α) * (d * S₀))) *
        l x ^ 2 * t x := by
  set μ := euclidLaw D.b (D.W V E) with hμ
  have : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ D.b (D.W V E) hb hW).2.2.1
  have hWd : Differentiable ℝ (D.W V E) := hW.2.1.1.differentiable (by simp)
  have hr (c : EuclidCoord g.X d) : MemLp (fun z => r z c) 2 μ :=
    (memLp_coord (hresp c.1).1 c.2).1
  have hrint (c : EuclidCoord g.X d) : Integrable (fun z => r z c) μ :=
    (hr c).integrable one_le_two
  set m : EuclidCoord g.X d → ℝ := fun c => ∫ z, r z c ∂μ with hm
  set G : EuclidCoord g.X d → ℝ := fun c =>
    -(∫ z, euclidGrad P z c ∂μ) - ∑ e, ∫ z, jetTwo D V E e c z * r z e ∂μ with hG
  have hMm : compressed D E *ᵥ m = G := by
    funext c
    have hid := integral_hess_mul_of_solves (f := fun z c => -euclidGrad P z c) (r := r)
      hsol c
    rw [← hμ, integral_neg] at hid
    have hJr (e : EuclidCoord g.X d) : Integrable (fun z => jetTwo D V E e c z * r z e) μ :=
      (hjet e c).1.integrable_mul (hr e)
    have hMr (e : EuclidCoord g.X d) : Integrable (fun z => compressed D E c e * r z e) μ :=
      (hrint e).const_mul _
    have hsplit : (fun z => ∑ e, Bg.coordDeriv e (Bg.coordDeriv c (D.W V E)) z * r z e) =
        fun z => (∑ e, jetTwo D V E e c z * r z e) + ∑ e, compressed D E c e * r z e := by
      funext z
      rw [← sum_add_distrib]
      exact sum_congr rfl fun e _ => by rw [hess_W h hA hWd, add_mul]
    rw [hsplit, integral_add (integrable_finsetSum _ fun e _ => hJr e)
      (integrable_finsetSum _ fun e _ => hMr e), integral_finsetSum _ fun e _ => hJr e,
      integral_finsetSum _ fun e _ => hMr e] at hid
    simp only [integral_const_mul] at hid
    change ∑ e, compressed D E c e * m e = G c
    simp only [hG, hm]
    linarith
  have hmG (e : EuclidCoord g.X d) : m e = ∑ c, N e c * G c := by
    have h1 := congrArg (N *ᵥ ·) hMm
    simp only [mulVec_mulVec, hN, one_mulVec] at h1
    exact congrFun h1 e
  set Q := CS + 2 * CJ * CU * (d * S) with hQ
  have hS0 : 0 ≤ S := le_trans (sum_nonneg fun _ _ => Real.exp_nonneg _) (hS x)
  have hQ0 : 0 ≤ Q := by positivity
  have hGle (c : EuclidCoord g.X d) : |G c| ≤ Q * l c.1 ^ 2 * t c.1 := by
    set w := c.1 with hw
    have hlw := hs.l_nonneg w
    have htw := hs.t_nonneg w
    have hterm (e : EuclidCoord g.X d) : |∫ z, jetTwo D V E e c z * r z e ∂μ| ≤
        2 * CJ * CU * l w ^ 2 * t w * Real.exp (-(cJ / 2) * blockDist g w e.1) := by
      set y := e.1 with hy
      set a := Real.exp (α * blockDist g w y) with ha
      have ha0 : 0 ≤ a := Real.exp_nonneg _
      have hrle : euclidLp μ 2 (fun z => r z e) ≤ CU * (a * l w) * (a * t w) := by
        refine ((memLp_coord (hresp y).1 e.2).2.trans (hresp y).2).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hs.l_shift w y) hCU) (hs.t_shift w y)
          (hs.t_nonneg _) (mul_nonneg hCU (mul_nonneg ha0 hlw))
      have hexp : Real.exp (-cJ * blockDist g w y) * a ^ 2 ≤
          Real.exp (-(cJ / 2) * blockDist g w y) := by
        rw [ha, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right hαc (blockDist_nonneg w y)
        have := mul_nonneg hs.alpha (blockDist_nonneg w y)
        push_cast
        linarith
      refine (abs_integral_mul_le_euclidLp (hjet e c).1 (hr e)).trans ?_
      refine (mul_le_mul (hjet e c).2 hrle ENNReal.toReal_nonneg
        (mul_nonneg (mul_nonneg hCJ (sq_nonneg _)) (Real.exp_nonneg _))).trans ?_
      have hpos : 0 ≤ CJ * CU * l w ^ 2 * t w := by positivity
      have h1 : l w * (CJ * CU * l w ^ 2 * t w *
          Real.exp (-(cJ / 2) * blockDist g w y)) ≤
          2 * (CJ * CU * l w ^ 2 * t w * Real.exp (-(cJ / 2) * blockDist g w y)) :=
        mul_le_mul_of_nonneg_right (hs.l_le w) (mul_nonneg hpos (Real.exp_nonneg _))
      refine le_trans (le_of_eq_of_le ?_
        (mul_le_mul_of_nonneg_left hexp (mul_nonneg hpos hlw))) ?_
      · rw [← hw]
        ring
      · exact le_of_eq_of_le (by ring) (h1.trans_eq (by ring))
    have hsum : |∑ e, ∫ z, jetTwo D V E e c z * r z e ∂μ| ≤
        2 * CJ * CU * (d * S) * l w ^ 2 * t w := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => hterm e).trans ?_)
      rw [← mul_sum, Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum]
      have hpos : 0 ≤ 2 * CJ * CU * l w ^ 2 * t w := by positivity
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS w) (Nat.cast_nonneg d))
        hpos).trans_eq (by ring)
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add (hsource c) hsum).trans_eq (by rw [hQ, ← hw]; ring)
  have hmle (k : Fin d) : |m (x, k)| ≤
      KN * Q * (Real.exp (6 * α) * (d * S₀)) * l x ^ 2 * t x := by
    have hlx := hs.l_nonneg x
    have htx := hs.t_nonneg x
    have hterm (c : EuclidCoord g.X d) : |N (x, k) c * G c| ≤ KN * Q * l x ^ 2 * t x *
        (Real.exp (-ρ * ((siteDist x c.1 : ℝ) / g.L)) *
          Real.exp (3 * α * blockDist g x c.1)) := by
      set a := Real.exp (α * blockDist g x c.1) with ha
      have ha0 : 0 ≤ a := Real.exp_nonneg _
      have h1 : |G c| ≤ Q * (a * l x) ^ 2 * (a * t x) :=
        (hGle c).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hs.l_nonneg _) (hs.l_shift x c.1) 2) hQ0) (hs.t_shift x c.1)
          (hs.t_nonneg _) (mul_nonneg hQ0 (sq_nonneg _)))
      have h3 : Real.exp (3 * α * blockDist g x c.1) = a ^ 3 := by
        rw [ha, ← Real.exp_nat_mul]
        push_cast
        ring_nf
      rw [abs_mul, h3]
      refine (mul_le_mul (hNb (x, k) c) h1 (abs_nonneg _)
        (mul_nonneg hKN (Real.exp_nonneg _))).trans_eq ?_
      ring
    rw [hmG]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => hterm c).trans ?_)
    rw [← mul_sum]
    have hpos : 0 ≤ KN * Q * l x ^ 2 * t x := by positivity
    exact (mul_le_mul_of_nonneg_left (sum_inverse_decay hg hs.alpha hαρ hS₀ x) hpos).trans_eq
      (by ring)
  have hint : Integrable (fun z => euclidSite (r z) x) μ := (hresp x).1.integrable one_le_two
  set v := ∫ z, euclidSite (r z) x ∂μ with hv
  have hvk (k : Fin d) : v k = m (x, k) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint).symm
  have hsum : ‖v‖ ≤ ∑ k, |v k| := by
    have hr := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hr
    conv_lhs => rw [← hr]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ => ?_)
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  refine hsum.trans ((sum_le_sum fun k _ => (le_of_eq_of_le (by rw [hvk]) (hmle k))).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SigmaModel.GradResponseMean
