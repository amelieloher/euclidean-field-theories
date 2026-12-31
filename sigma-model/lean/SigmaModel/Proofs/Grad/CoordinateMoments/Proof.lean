module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Chord
public import SigmaModel.Proofs.Grad.CoordinateMoments.Estimates
public import SigmaModel.Proofs.Grad.CoordinateMoments.Inverse

/-!
# GradCoordinateMoments
u.grad.moments, P2:L3096–3103 and L3131–3139, from `GradLocalTaylor` (P2:L3111–3130) as an
open input. Everything is proved at the largest admitted rate `α₀`; the local scale grows as
the rate falls, which gives the bounds at smaller rates.
-/

public section

namespace SigmaModel

open MeasureTheory Finset Matrix
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped RealInnerProductSpace ENNReal NNReal

namespace GradCoordinateMoments

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

theorem localScale_anti {α α' : ℝ} (h : α' ≤ α) (x : g.X) :
    localScale D α V x ≤ localScale D α' V x := by
  refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)

/-- The regular input, with a small chart, gives what is used about the field. -/
theorem field_of_input {M : ℕ → ℝ} {M' p a B γ csp : ℝ}
    (h : GradRegularInput D M M' p a B γ csp V E) (hτ : 0 < D.tests.τ)
    (hτ2 : D.tests.τ ≤ 1/2) (hτL : D.tests.τ ≤ 1 / (4 * g.L)) : Field D V E := by
  obtain ⟨hleg, -, hbump, hstep, -, -, -, hQ, hunit, -, hframe, hpred, -, -⟩ := h
  refine ⟨hframe, fun x hx => ?_, hτ, lt_of_le_of_lt hτ2 (by norm_num), hstep.1,
    fun z => (hunit z).1, fun z w hw => ?_⟩
  · have := hpred x
    rw [hx, norm_zero] at this
    norm_num at this
  have hwhalf : w ∈ Compact.chart (D.tests.τ/2) := by
    obtain ⟨hn, hc⟩ := (hunit z).2
    have e : (fun x => unitSpin (D.q V E z x) (hn x)) = w := by
      refine funext fun x => Subtype.ext ?_
      change hat (D.q V E z x) = (w x : Amb (d+1))
      rw [← hw x]
      exact CompactMinimumComparison.hat_coe (w x)
    rwa [e] at hc
  have hwτ : w ∈ Compact.chart D.tests.τ := fun b => (hwhalf b).trans (by linarith)
  refine ⟨hwτ, fun Y hm => ?_⟩
  obtain ⟨x₀, -, hx₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
    (f := fun x => g.Q D.φ Y x) (by rw [hQ]; norm_num)
  have hindex (x : g.X) (hx : g.Q D.φ Y x ≠ 0) : g.index x = Y := by
    by_contra hne
    exact hx (CompactMargins.Q_zero_of_outside g D.φ Y x hne)
  have hL : (0 : ℝ) < g.L := by
    have := hleg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have hnear (x : g.X) (hx : g.Q D.φ Y x ≠ 0) :
      ‖(w x : Amb (d+1)) - w x₀‖ ≤ 1/2 := by
    have hdist : siteDist x₀ x ≤ 2 * g.L :=
      CompactMargins.block_diameter g hleg ((hindex x₀ hx₀).trans (hindex x hx).symm)
    refine (norm_sub_le_walk (fun x => (w x : Amb (d+1))) x₀ x D.tests.τ
      fun u v huv _ => norm_sub_le_of_chart hτ.le hwτ u v huv).trans ?_
    have h1 : (siteDist x₀ x : ℝ) ≤ 2 * g.L := by exact_mod_cast hdist
    refine (mul_le_mul h1 hτL hτ.le (by positivity)).trans_eq ?_
    field_simp
    norm_num
  have hmean : ‖g.mean D.φ w Y - (w x₀ : Amb (d+1))‖ ≤ 1/2 := by
    have e : g.mean D.φ w Y - (w x₀ : Amb (d+1)) =
        ∑ x, g.Q D.φ Y x • ((w x : Amb (d+1)) - w x₀) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hQ, one_smul]
      rfl
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have hterm (x : g.X) : ‖g.Q D.φ Y x • ((w x : Amb (d+1)) - w x₀)‖ ≤ g.Q D.φ Y x * (1/2) := by
      have h0 := CompactMargins.Q_nonneg g hbump Y x
      rw [norm_smul, Real.norm_of_nonneg h0]
      by_cases hx : g.Q D.φ Y x = 0
      · rw [hx, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hnear x hx) h0
    refine (sum_le_sum fun x _ => hterm x).trans_eq ?_
    rw [← sum_mul, hQ, one_mul]
  rw [hm, zero_sub, norm_neg] at hmean
  have : ‖(w x₀ : Amb (d+1))‖ = 1 := by simp
  rw [this] at hmean
  norm_num at hmean

/-- The covariance bound for vector tests, from the bound for coordinates. -/
theorem pair_bound {α ρ a B S KN KJ KZ KT : ℝ}
    (h : Inputs D V E α ρ a B S KN KJ KZ KT) (x y : g.X) (u s : Amb (d+1))
    (hu : ‖u‖ ≤ 1) (hs : ‖s‖ ≤ 1) (Q : ℝ) (hQ : ∀ k l,
      |(∫ z, z (x, k) * z (y, l) ∂euclidLaw D.b (D.W V E)) -
        D.b⁻¹ * compressedCov E (g.C D.φ D.incoming.K) (x, k) (y, l)| ≤ Q) :
    |(∫ z, ⟪u, E x (euclidSite z x)⟫ * ⟪s, E y (euclidSite z y)⟫ ∂euclidLaw D.b (D.W V E)) -
      D.b⁻¹ * g.C D.φ D.incoming.K x y *
        ⟪u, Bg.spinProj (D.pred V x) (Bg.spinProj (D.pred V y) s)⟫| ≤ d * (d * Q) := by
  set μ := euclidLaw D.b (D.W V E) with hμ
  set C := g.C D.φ D.incoming.K with hC
  set α' : Fin d → ℝ := fun k => ⟪u, frameVec E (x, k)⟫ with hα'
  set β : Fin d → ℝ := fun l => ⟪s, frameVec E (y, l)⟫ with hβ
  have hfr (w : g.X) (v : Amb (d+1)) (z : EuclidCoords g.X d) :
      ⟪v, E w (euclidSite z w)⟫ = ∑ k, z (w, k) * ⟪v, frameVec E (w, k)⟫ := by
    rw [frame_site h.field, inner_sum]
    exact sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  have hint (k l : Fin d) : Integrable (fun z => z (x, k) * z (y, l)) μ :=
    (h.memLp_coord (x, k)).1.integrable_mul (h.memLp_coord (y, l)).1
  have hI : (∫ z, ⟪u, E x (euclidSite z x)⟫ * ⟪s, E y (euclidSite z y)⟫ ∂μ) =
      ∑ k, ∑ l, α' k * β l * ∫ z, z (x, k) * z (y, l) ∂μ := by
    have e : (fun z => ⟪u, E x (euclidSite z x)⟫ * ⟪s, E y (euclidSite z y)⟫) =
        fun z => ∑ k, ∑ l, α' k * β l * (z (x, k) * z (y, l)) := by
      funext z
      rw [hfr, hfr, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      simp only [hα', hβ]
      ring
    rw [e, integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _]
    exact sum_congr rfl fun l _ => integral_const_mul _ _
  have hproj (w : g.X) (v v' : Amb (d+1)) : ⟪v, Bg.spinProj (D.pred V w) v'⟫ =
      ∑ k, ⟪v, frameVec E (w, k)⟫ * ⟪frameVec E (w, k), v'⟫ := by
    rw [sum_inner_frameVec h.field, Bg.spinProj, inner_sub_right, real_inner_smul_right]
    ring
  have hP : D.b⁻¹ * C x y * ⟪u, Bg.spinProj (D.pred V x) (Bg.spinProj (D.pred V y) s)⟫ =
      ∑ k, ∑ l, α' k * β l * (D.b⁻¹ * compressedCov E C (x, k) (y, l)) := by
    rw [hproj, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hproj, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    change _ = α' k * β l * (D.b⁻¹ * (C x y * ⟪frameVec E (x, k), frameVec E (y, l)⟫))
    rw [hα', hβ, real_inner_comm s]
    ring
  rw [hI, hP, ← sum_sub_distrib]
  have hα1 (k : Fin d) : |α' k| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_frameVec h.field, mul_one]
    exact hu
  have hβ1 (l : Fin d) : |β l| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_frameVec h.field, mul_one]
    exact hs
  have hterm (k l : Fin d) : |α' k * β l * (∫ z, z (x, k) * z (y, l) ∂μ) -
      α' k * β l * (D.b⁻¹ * compressedCov E C (x, k) (y, l))| ≤ Q := by
    rw [← mul_sub, abs_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hQ k l)
    exact (mul_le_mul (hα1 k) (hβ1 l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hrow (k : Fin d) : |(∑ l, α' k * β l * ∫ z, z (x, k) * z (y, l) ∂μ) -
      ∑ l, α' k * β l * (D.b⁻¹ * compressedCov E C (x, k) (y, l))| ≤ d * Q := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => hterm k l).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hrow k).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end GradCoordinateMoments

open GradCoordinateMoments in
/-- The coordinate moments, from the local Taylor estimates (P2:L3131–3139). -/
theorem GradCoordinateMoments.proof_of (h₁ : GradLocalTaylor.Stmt) :
    GradCoordinateMoments.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ε ha hB hγ hcsp hε
  obtain ⟨αT, cT, CT, τT, hαT, hcT, hCT, hτT, hT⟩ :=
    h₁ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set γ' := γ / (L : ℝ)^2 with hγ'
  have hγ'0 : 0 < γ' := by positivity
  have hdB : 0 ≤ (d : ℝ) * B := by positivity
  set ρ := min a (Real.sqrt (γ' / (2 * ((d : ℝ) * B + 1)))) with hρ
  have hρ0 : 0 < ρ := lt_min ha (Real.sqrt_pos.mpr (by positivity))
  set α := min αT (min (ε/4) (min (a/8) (ρ/16))) with hαdef
  have hα0 : 0 < α := lt_min hαT (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hα1 : α ≤ αT := min_le_left _ _
  have hα2 : α ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hα3 : α ≤ a/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα4 : α ≤ ρ/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Cr, hCr, hCrT⟩ := hT α hα0 hα1 2 le_rfl
  obtain ⟨S, hS1, hS⟩ := CompactLocalCentres.exp_siteDist_sum
    (a := ρ / (2 * L)) (by positivity)
  obtain ⟨Sa, hSa1, hSa⟩ := CompactLocalCentres.exp_siteDist_sum (a := a/2) (by positivity)
  obtain ⟨Ct, hCt, hedge⟩ := exists_edgeAverage_le hα0
  set KN := 2 * γ'⁻¹ with hKN
  set KT := α⁻¹ * (4 * B * Sa + 1) with hKT
  set KZ := CT + Cr with hKZ
  have hKN0 : 0 < KN := by positivity
  have hKZ0 : 0 < KZ := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  set τ₀ := min τT (min (1 / (4 * (L : ℝ))) (min (1/2) (1/Ct))) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min hτT (lt_min (by positivity)
    (lt_min (by norm_num) (by positivity)))
  set K1 := (d : ℝ) * (KN * Cr * (Real.exp (6 * α) * (d * S))) with hK1
  set KE := KN * (Real.exp (6 * α) * (d * S)) *
    (B * Real.exp (8 * α) * KN * KT^2 + Cr * KZ) with hKE
  have hK10 : 0 ≤ K1 := by positivity
  have hKE0 : 0 ≤ KE := by positivity
  set K2 := (d : ℝ) * (d * KE) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨α, τ₀, K1 + K2 + 1, hα0, hτ₀0, by positivity, ?_⟩
  intro α' hα'0 hα' τ hτ hττ
  have hτT' : τ ≤ τT := hττ.trans (min_le_left _ _)
  have hτL : τ ≤ 1 / (4 * (L : ℝ)) := hττ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ2 : τ ≤ 1/2 :=
    hττ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτC : τ ≤ 1/Ct :=
    hττ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨b₀, hb₀, hgrid⟩ := hCrT τ hτ hτT'
  refine ⟨b₀, hb₀, fun g D hgL htests htrunc hb V hV E hin => ?_⟩
  obtain ⟨hprob, -, hmom, hjet⟩ := hgrid g D hgL htests htrunc hb V hV E hin
  have hfield : Field D V E := field_of_input hin (htests ▸ hτ) (htests ▸ hτ2)
    (by rw [htests, hgL]; exact hτL)
  have hin' := hin
  obtain ⟨hleg, -, -, -, hprec, -, -, -, -, hpd, -, hpred, hpot, -⟩ := hin'
  obtain ⟨htr, hlow, hrow, -, hPsum, hpb⟩ := hprec
  have hgL' : (g.L : ℝ) = L := by exact_mod_cast hgL
  have hsymm : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x := by
    intro x y
    exact congrFun₂ htr y x
  have hlow' : ∀ f : g.X → ℝ, γ' * ∑ x, f x ^ 2 ≤ quadratic (g.A D.φ D.incoming.K) f := by
    intro f
    have := hlow f
    rwa [hgL'] at this
  -- the covariance and the inverse of the compression
  have hdist0 (x : g.X) : (siteDist x x : ℝ) / g.L = 0 := by
    rw [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl, Nat.cast_zero, zero_div]
  have hdists (x y : g.X) : (siteDist x y : ℝ) / g.L = (siteDist y x : ℝ) / g.L := by
    rw [Bg.PathGeometry.dist_comm]
  have hdistt (x y z : g.X) : (siteDist x z : ℝ) / g.L ≤
      (siteDist x y : ℝ) / g.L + (siteDist y z : ℝ) / g.L := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Bg.PathGeometry.dist_triangle x y z) (Nat.cast_nonneg _)
  have hmomA (x : g.X) : ∑ y, ((siteDist x y : ℝ) / g.L) ^ 2 *
      Real.exp (a * ((siteDist x y : ℝ) / g.L)) * |g.A D.φ D.incoming.K x y| ≤ d * B := by
    refine (sum_le_sum fun y _ => ?_).trans ((hrow x).trans (le_mul_of_one_le_left hB.le hd1))
    have h2 : ((siteDist x y : ℝ) / g.L) ^ 2 ≤ (siteDist x y : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_self (Nat.cast_nonneg _) (by rw [hgL']; exact hL1)) 2
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
      (Real.exp_nonneg (a * ((siteDist x y : ℝ) / g.L))))
      (abs_nonneg (g.A D.φ D.incoming.K x y))
    rw [mul_div_assoc]
    exact h3.trans_eq (by ring)
  obtain ⟨-, hCb⟩ := abs_inv_apply_le_exp ha hγ'0 hdB g.X
    (fun x y => (siteDist x y : ℝ) / g.L) hdist0 hdists hdistt (g.A D.φ D.incoming.K) hsymm
    hlow' hmomA
  have hcov (x y : g.X) : |g.C D.φ D.incoming.K x y| ≤ KN := by
    refine (hCb x y).trans (mul_le_of_le_one_right hKN0.le (Real.exp_le_one_iff.mpr ?_))
    rw [← hρ, neg_mul, Left.neg_nonpos_iff]
    positivity
  have hinverse : g.A D.φ D.incoming.K * g.C D.φ D.incoming.K = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hpd.isUnit)
  have hcomp : ∃ N : Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ,
      N * compressed D E = 1 ∧
        ∀ c c', |N c c'| ≤ KN * Real.exp (-ρ * ((siteDist c.1 c'.1 : ℝ) / g.L)) := by
    obtain ⟨hdet, hb'⟩ := abs_inv_apply_le_exp ha hγ'0 hdB (EuclidCoord g.X d)
      (fun c c' => (siteDist c.1 c'.1 : ℝ) / g.L) (fun c => hdist0 c.1)
      (fun c c' => hdists c.1 c'.1) (fun c c' c'' => hdistt c.1 c'.1 c''.1) (compressed D E)
      (compressed_symm hsymm) (compressed_lower hfield hlow')
      (compressed_moment hfield (by rw [hgL']; exact hL1) hrow)
    exact ⟨(compressed D E)⁻¹, nonsing_inv_mul _ hdet, hb'⟩
  -- the local scale and the edge averages
  have hsmall (x : g.X) : edgeAverage α (Bg.ambientConfig V) (g.index x) ≤ 1 := by
    refine (hedge g.coarse (d+1) τ hτ.le V hV (g.index x)).trans ?_
    refine (mul_le_mul_of_nonneg_left hτC hCt.le).trans_eq ?_
    field_simp
  have hb1 : 1 ≤ D.b := hb₀.trans hb
  have hI : Inputs D V E α ρ a B S KN Cr KZ KT := by
    refine ⟨hfield, hleg, hα0.le, by linarith, by linarith, hb1, hKN0.le, hCr.le, hKZ0.le,
      hsymm, hinverse, hcov, hrow, ⟨_, hpot⟩, hcomp, fun c => ?_, fun x => ?_, fun x w => ?_,
      fun x => ?_⟩
    · obtain ⟨-, -, hmem, hbound⟩ := hjet 1 le_rfl (by norm_num) ![Sum.inl c.1] c.1
        ⟨0, rfl⟩ ![(EuclideanSpace.single c.2 1, 0)] (fun i => by
          fin_cases i
          simp [PiLp.norm_single])
      refine ⟨hmem, hbound.trans (mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.mpr ?_))⟩
      · exact mul_nonneg hCr.le (pow_nonneg (add_nonneg
          (Real.rpow_nonneg (le_trans zero_le_one hb1) _) (edgeAverage_nonneg _ _ _)) _)
      · rw [neg_mul, Left.neg_nonpos_iff]
        exact mul_nonneg hcT.le (Nat.cast_nonneg _)
    · obtain ⟨hmem, hbound⟩ := hmom x
      refine ⟨hmem, hbound.trans ?_⟩
      set t := edgeAverage α (Bg.ambientConfig V) (g.index x) with ht
      have ht0 : 0 ≤ t := edgeAverage_nonneg _ _ _
      have hg0 : 0 ≤ D.b ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (le_trans zero_le_one hb1) _
      have ht3 : t^3 ≤ t := pow_le_of_le_one ht0 (hsmall x) (by norm_num)
      change CT * t^3 + Cr * D.b ^ (-(1/2 : ℝ)) ≤ KZ * (D.b ^ (-(1/2 : ℝ)) + t)
      have h1 := mul_le_mul_of_nonneg_left ht3 hCT.le
      have h2 := mul_nonneg hCT.le hg0
      have h3 := mul_nonneg hCr.le ht0
      rw [hKZ]
      linarith
    · have hSa' (X : g.Y) : ∑ Y, Real.exp (-(a - 2 * α) * siteDist X Y) ≤ Sa := by
        refine (sum_le_sum fun Y _ => Real.exp_le_exp.mpr ?_).trans (hSa g.coarse X)
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have hchord := norm_pred_sub_le D V hα0 hB.le (le_trans zero_le_one hSa1) hSa' hPsum hpb
        hpred x w
      refine hchord.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (by positivity) (Real.exp_nonneg _)))
      exact le_add_of_nonneg_left (Real.rpow_nonneg (le_trans zero_le_one hb1) _)
    · refine le_of_eq_of_le (sum_congr rfl fun w _ => ?_) (hS g.fine x)
      rw [hgL']
      ring_nf
  have hC1 : K1 ≤ K1 + K2 + 1 := by linarith
  have hC2 : K2 ≤ K1 + K2 + 1 := by linarith
  have hC0 : 0 ≤ K1 + K2 + 1 := by linarith
  have hscale (n : ℕ) (x : g.X) : localScale D α V x ^ n ≤ localScale D α' V x ^ n :=
    pow_le_pow_left₀ (hI.scale_nonneg x) (localScale_anti hα' x) n
  refine ⟨fun x => ⟨(hmom x).1, ?_⟩, fun x y u s hu hs => ?_⟩
  · refine (mean_bound hI x).trans ?_
    exact mul_le_mul hC1 (hscale 3 x) (pow_nonneg (hI.scale_nonneg x) 3) hC0
  · have hcoord (k l : Fin d) := coordinate_second hI x y k l
    refine (pair_bound hI x y u s hu hs _ hcoord).trans ?_
    have he : Real.exp (3 * α * blockDist g x y) ≤
        Real.exp (ε * siteDist (g.index x) (g.index y)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have e : (d : ℝ) * (d * (KE * Real.exp (3 * α * blockDist g x y) *
        localScale D α V x ^ 4)) =
        K2 * Real.exp (3 * α * blockDist g x y) * localScale D α V x ^ 4 := by
      rw [hK2]
      ring
    rw [e]
    exact mul_le_mul (mul_le_mul hC2 he (Real.exp_nonneg _) hC0) (hscale 4 x)
      (pow_nonneg (hI.scale_nonneg x) 4) (mul_nonneg hC0 (Real.exp_nonneg _))

end SigmaModel
