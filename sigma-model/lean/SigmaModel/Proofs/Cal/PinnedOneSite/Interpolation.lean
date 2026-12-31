module

public import SigmaModel.Proofs.Cal.PinnedOneSite.Split
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Stiff.HistoryInput.Geometry

/-!
# Moving one fixed site: the interpolation bound (P2:L4672–4691)

The disk law of the free sites `T ∪ O` is differentiated along a path of the coordinates of one
fixed site. Conditioning on the sites off the tested set `T`, the derivative is the mean of a
conditional covariance plus the covariance of the conditional probability with the velocity of
the potential. Both are bounded by `DiskCovariance`, and the mixed derivatives decay.
-/

public section

namespace SigmaModel.CalPinnedOneSite

open Compact Stiff Finset MeasureTheory Set
open GluedCovariance (siteIns siteIns_apply)

variable {g : Grid} {d : ℕ}

/-- The data of one interpolation: the tested sites, the other free sites, the moving fixed
site with its velocity, and the fixed coordinates at time zero. -/
structure Path (g : Grid) (d : ℕ) extends DiskData g d where
  T : Finset g.X
  O : Finset g.X
  disj : Disjoint T O
  z₀ : g.X
  outside : z₀ ∉ T ∪ O
  c₀ : EuclidCoords g.X d
  v : Amb d

variable (P : Path g d)

/-- The fixed coordinates at time `t`. -/
@[expose] noncomputable def Path.fixed (t : ℝ) : EuclidCoords g.X d := P.c₀ + t • siteIns P.z₀ P.v

/-- The potential of the free sites at time `t`, as a function of `((t, y), x)`. -/
@[expose] noncomputable def Path.phi
    (q : (ℝ × EuclidCoords P.O d) × EuclidCoords P.T d) : ℝ :=
  P.F (fill P.T (q.2, fill P.O (q.1.2, P.fixed q.1.1)))

/-- The coarse direction in all coordinates along which the potential moves in time. -/
@[expose] noncomputable def Path.vel : EuclidCoords g.X d := siteIns P.z₀ P.v

theorem Path.z₀_not_T : P.z₀ ∉ P.T := fun h => P.outside (mem_union_left _ h)

theorem Path.z₀_not_O : P.z₀ ∉ P.O := fun h => P.outside (mem_union_right _ h)

private theorem contDiff_F : ContDiff ℝ (⊤ : ℕ∞) P.F := P.block.temperate.1

/-- The linear part of the fine coordinates in `((t, y), x)`. -/
private noncomputable def Path.lin :
    (ℝ × EuclidCoords P.O d) × EuclidCoords P.T d →L[ℝ] EuclidCoords g.X d :=
  (fill P.T).comp ((ContinuousLinearMap.snd ℝ _ _).prod
    ((fill P.O).comp (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.fst ℝ _ _)).smulRight P.vel))))

private noncomputable def Path.const : EuclidCoords g.X d :=
  fill P.T (0, fill P.O (0, P.c₀))

private theorem fine_eq (q : (ℝ × EuclidCoords P.O d) × EuclidCoords P.T d) :
    fill P.T (q.2, fill P.O (q.1.2, P.fixed q.1.1)) = P.lin q + P.const := by
  have h1 : (q.1.2, P.fixed q.1.1) = (q.1.2, q.1.1 • P.vel) + (0, P.c₀) := by
    rw [Prod.mk_add_mk, add_zero, add_comm (q.1.1 • P.vel)]
    rfl
  have h2 : (q.2, fill P.O (q.1.2, P.fixed q.1.1)) =
      (q.2, fill P.O (q.1.2, q.1.1 • P.vel)) + (0, fill P.O (0, P.c₀)) := by
    rw [Prod.mk_add_mk, add_zero, ← map_add, ← h1]
  rw [h2, map_add]
  rfl

theorem Path.contDiff_phi : ContDiff ℝ (⊤ : ℕ∞) P.phi := by
  have h : P.phi = fun q => P.F (P.lin q + P.const) := funext fun q => by
    rw [Path.phi, fine_eq]
  rw [h]
  exact (contDiff_F P).comp (P.lin.contDiff.add contDiff_const)

private theorem fderiv_phi (q w : (ℝ × EuclidCoords P.O d) × EuclidCoords P.T d) :
    _root_.fderiv ℝ P.phi q w =
      _root_.fderiv ℝ P.F (P.lin q + P.const) (P.lin w) := by
  have h : P.phi = fun q => P.F (P.lin q + P.const) := funext fun q => by
    rw [Path.phi, fine_eq]
  rw [h]
  have hd := ((contDiff_F P).differentiable (by simp) (P.lin q + P.const)).hasFDerivAt
  exact congrArg (fun L => L w) (hd.comp q (P.lin.hasFDerivAt.add_const P.const)).fderiv

private theorem lin_time : P.lin ((1, 0), 0) = siteIns P.z₀ P.v := by
  change fill P.T (0, fill P.O (0, (1 : ℝ) • P.vel)) = P.vel
  rw [one_smul]
  funext a
  rw [fill_apply]
  have hv : ∀ S : Finset g.X, P.z₀ ∉ S → a.1 ∈ S → P.vel a = 0 := by
    intro S hS ha
    rw [Path.vel, siteIns_apply, ite_eq_right]
    exact fun h => hS (h ▸ ha)
  split_ifs with hT
  · rw [hv P.T P.z₀_not_T hT]
    rfl
  · rw [fill_apply]
    split_ifs with hO
    · rw [hv P.O P.z₀_not_O hO]
      rfl
    · rfl

private theorem lin_other (o : P.O) (u : Amb d) :
    P.lin ((0, siteIns o u), 0) = siteIns o.val u := by
  change fill P.T (0, fill P.O (siteIns o u, (0 : ℝ) • P.vel)) = _
  rw [zero_smul, fill_siteIns]
  funext a
  rw [fill_apply]
  split_ifs with hT
  · rw [siteIns_apply, ite_eq_right]
    · rfl
    exact fun h => Finset.disjoint_left.mp P.disj hT (h ▸ o.property)
  · rfl

/-- The velocity of the potential on the free sites of `T ∪ O`, at time `t`. -/
private noncomputable def Path.fullDot (t : ℝ)
    (w : EuclidCoords (P.T ∪ P.O : Finset g.X) d) : ℝ :=
  _root_.fderiv ℝ P.F (fill (P.T ∪ P.O) (w, P.fixed t)) (siteIns P.z₀ P.v)

/-- The gradient of a directional derivative of the potential composed with `fill`. -/
private theorem fderiv_dirF (S : Finset g.X) (c vdir : EuclidCoords g.X d)
    (z : EuclidCoords S d) (k : S) (u : Amb d) :
    _root_.fderiv ℝ (fun z => _root_.fderiv ℝ P.F (fill S (z, c)) vdir) z (siteIns k u) =
      _root_.fderiv ℝ (_root_.fderiv ℝ P.F) (fill S (z, c)) (siteIns k.val u) vdir := by
  set L : EuclidCoords S d →L[ℝ] EuclidCoords g.X d :=
    (fill S).comp (ContinuousLinearMap.inl ℝ _ _) with hL
  set c' : EuclidCoords g.X d := fill S (0, c) with hc'
  have hA : ∀ z, fill S (z, c) = L z + c' := by
    intro z
    rw [hL, hc', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add]
  have hF2 : ContDiff ℝ 1 (_root_.fderiv ℝ P.F) :=
    (contDiff_F P).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hd : DifferentiableAt ℝ (_root_.fderiv ℝ P.F) (L z + c') :=
    hF2.differentiable (by simp) _
  have h1 : HasFDerivAt (fun z => _root_.fderiv ℝ P.F (L z + c'))
      ((_root_.fderiv ℝ (_root_.fderiv ℝ P.F) (L z + c')).comp L) z :=
    hd.hasFDerivAt.comp z (L.hasFDerivAt.add_const c')
  have h2 := h1.clm_apply (hasFDerivAt_const vdir z)
  have h3 : (fun z => _root_.fderiv ℝ P.F (fill S (z, c)) vdir) =
      fun z => _root_.fderiv ℝ P.F (L z + c') vdir := funext fun z => by rw [hA]
  rw [h3, h2.fderiv, hA]
  have hLk : L (siteIns k u) = siteIns k.val u := fill_siteIns S k u
  simp [hLk]

/-- The gradient at a tested or free site of a directional derivative along another site. -/
private theorem grad_dirF (S : Finset g.X) (c : EuclidCoords g.X d) (x₀ : g.X) (hx₀ : x₀ ∉ S)
    (u : Amb d) (z : EuclidCoords S d) (k : S) :
    ‖euclidSite (euclidGrad
        (fun z => _root_.fderiv ℝ P.F (fill S (z, c)) (siteIns x₀ u)) z) k‖ ≤
      P.CM * P.decay x₀ k.val * ‖u‖ := by
  have hdec : 0 ≤ P.decay x₀ k.val := Real.exp_nonneg _
  refine norm_siteGrad_le _ _ _ (mul_nonneg (mul_nonneg P.CM_pos.le hdec) (norm_nonneg _))
    fun w => ?_
  rw [fderiv_dirF]
  exact P.mixed_le _ (fun h => hx₀ (by rw [h]; exact k.property)) u w

private theorem smooth_dirF (S : Finset g.X) (c vdir : EuclidCoords g.X d) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : EuclidCoords S d => _root_.fderiv ℝ P.F (fill S (z, c)) vdir) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclidCoords S d => fill S (z, c)) :=
    (fill S).contDiff.comp (contDiff_id.prodMk contDiff_const)
  exact (((contDiff_F P).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp h1).clm_apply
    contDiff_const

/-- The quadratic form of the covariance kernel on the gradient bounds. -/
private theorem quad_le (N : ℝ) (T : Finset g.X)
    (hrow : ∀ k : g.X, ∑ l : g.X, P.decay k l ≤ N) (M : T → ℝ) (hM : ∀ k, 0 ≤ M k) :
    ∑ k : T, ∑ l : T, P.CK * P.decay k.val l.val * M k * M l ≤
      P.CK * N * (∑ k, M k) ^ 2 := by
  have hsum : ∀ k : T, ∑ l : T, P.decay k.val l.val * M l ≤ N * ∑ l, M l := by
    intro k
    have hN : 0 ≤ N := (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hrow k.val)
    have h1 : ∀ l : T, P.decay k.val l.val * M l ≤ P.decay k.val l.val * ∑ l, M l := fun l =>
      mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hM j) (mem_univ l)) (Real.exp_nonneg _)
    refine (sum_le_sum fun l _ => h1 l).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun j _ => hM j)
    rw [sum_coe_sort T fun l => P.decay k.val l]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      Real.exp_nonneg _).trans (hrow k.val)
  have h2 : ∀ k : T, ∑ l : T, P.CK * P.decay k.val l.val * M k * M l =
      P.CK * M k * ∑ l : T, P.decay k.val l.val * M l := by
    intro k
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [sum_congr rfl fun k _ => h2 k]
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsum k)
    (mul_nonneg P.CK_pos.le (hM k))).trans_eq ?_
  rw [← sum_mul, ← mul_sum]
  ring

/-! ## The law of all free sites and the constants -/

/-- The disk law of all free sites at time `t`. -/
@[expose] noncomputable def Path.law (t : ℝ) :
    Measure (EuclidCoords (P.T ∪ P.O : Finset g.X) d) :=
  diskLaw P.tests.σ P.b (P.pot (P.T ∪ P.O) (P.fixed t))

/-- The exponential with half the rate. -/
@[expose] noncomputable def Path.half (x y : g.X) : ℝ :=
  Real.exp (-(P.rate / 2) * siteDist (g.index x) (g.index y))

private theorem half_comm (x y : g.X) : P.half x y = P.half y x := by
  rw [Path.half, Path.half, CompactHistoryInput.siteDist_comm]

private theorem decay_le_half (x y : g.X) : P.decay x y ≤ P.half x y := by
  refine Real.exp_le_exp.mpr ?_
  have := mul_nonneg P.rate_pos.le (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) (g.index y)))
  linarith

private theorem decay_three (a x y k : g.X) :
    P.decay a x * P.decay x y * P.decay y k ≤ P.half a k * (P.half a x * P.half y k) := by
  unfold DiskData.decay Path.half
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (siteDist (g.index a) (g.index k) : ℝ) ≤
      siteDist (g.index a) (g.index x) + siteDist (g.index x) (g.index y) +
        siteDist (g.index y) (g.index k) := by
    have e1 := CompactLocalCentres.siteDist_triangle (g.index a) (g.index x) (g.index k)
    have e2 := CompactLocalCentres.siteDist_triangle (g.index x) (g.index y) (g.index k)
    exact_mod_cast (show siteDist (g.index a) (g.index k) ≤
      siteDist (g.index a) (g.index x) + siteDist (g.index x) (g.index y) +
        siteDist (g.index y) (g.index k) by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 P.rate_pos.le
  have h3 := mul_nonneg P.rate_pos.le
    (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) (g.index y)))
  linarith

private theorem triple_sum (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X, P.half k l ≤ N) :
    ∑ x : (P.T ∪ P.O : Finset g.X), ∑ y : P.O, ∑ k : P.T,
        P.decay P.z₀ x.val * P.decay x.val y.val * P.decay y.val k.val ≤
      N ^ 2 * ∑ k : P.T, P.half P.z₀ k.val := by
  have h0 : ∀ a b, 0 ≤ P.half a b := fun _ _ => Real.exp_nonneg _
  have hN : 0 ≤ N := (sum_nonneg fun _ _ => h0 _ _).trans (hrow P.z₀)
  have hsub : ∀ (S : Finset g.X) (a : g.X), ∑ x : S, P.half a x.val ≤ N := by
    intro S a
    rw [sum_coe_sort S fun x => P.half a x]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h0 _ _).trans (hrow a)
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h1 : ∀ (x : (P.T ∪ P.O : Finset g.X)),
      ∑ y : P.O, P.decay P.z₀ x.val * P.decay x.val y.val * P.decay y.val k.val ≤
        P.half P.z₀ k.val * (P.half P.z₀ x.val * N) := by
    intro x
    refine (sum_le_sum fun y _ => decay_three P P.z₀ x.val y.val k.val).trans ?_
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (h0 _ _)) (h0 _ _)
    rw [sum_congr rfl fun y _ => half_comm P y.val k.val]
    exact hsub P.O k.val
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [← mul_sum, ← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsub _ _) hN)
    (h0 _ _)).trans_eq ?_
  ring

/-- The constant of the interpolation bound. -/
@[expose] noncomputable def DiskData.total (D : DiskData g d) (N : ℝ) : ℝ :=
  Real.sqrt (D.CK * N) * D.CM * (1 + D.CK * D.CM * N ^ 2)

/-! ## Conditioning on the sites off the tested set -/

/-- The conditional law at `y` of the tested sites is a disk law. -/
private theorem avg_eq_integral (s : ℝ) (y : EuclidCoords P.O d)
    (f : EuclidCoords P.T d → ℝ) :
    avg P.b P.phi (siteMeasure P.toDiskData P.T) (s, y) f =
      ∫ x, f x ∂diskLaw P.tests.σ P.b (P.pot P.T (fill P.O (y, P.fixed s))) := by
  rw [integral_diskLaw P.T _ _ _ _ (P.continuousOn_pot _ _) (P.partition_pos _ _)]
  have h1 := integral_disk_eq P.toDiskData P.T
    (fun x => P.F (fill P.T (x, fill P.O (y, P.fixed s)))) f
  have h2 := integral_disk_eq P.toDiskData P.T
    (fun x => P.F (fill P.T (x, fill P.O (y, P.fixed s)))) (fun _ => 1)
  simp only [one_mul] at h2
  unfold diskPartition DiskData.pot
  rw [h1, h2]
  rfl

private theorem dpot_time (s : ℝ) (y : EuclidCoords P.O d) :
    dpot P.phi (s, y) (1, 0) = fun x =>
      _root_.fderiv ℝ P.F (fill P.T (x, fill P.O (y, P.fixed s))) (siteIns P.z₀ P.v) := by
  funext x
  rw [dpot, fderiv_phi, ← fine_eq, lin_time]

private theorem dpot_other (s : ℝ) (y : EuclidCoords P.O d) (o : P.O) (u : Amb d) :
    dpot P.phi (s, y) (0, siteIns o u) = fun x =>
      _root_.fderiv ℝ P.F (fill P.T (x, fill P.O (y, P.fixed s))) (siteIns o.val u) := by
  funext x
  rw [dpot, fderiv_phi, ← fine_eq, lin_other]

/-- The conditional variance of a directional derivative along a site off `T`. -/
private theorem var_dirF (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X, P.decay k l ≤ N)
    (s : ℝ) (y : EuclidCoords P.O d) (x₀ : g.X) (hx₀ : x₀ ∉ P.T) (u : Amb d) :
    var P.b P.phi (siteMeasure P.toDiskData P.T) (s, y)
        (fun x => _root_.fderiv ℝ P.F (fill P.T (x, fill P.O (y, P.fixed s))) (siteIns x₀ u)) ≤
      P.CK * N * (∑ k : P.T, P.CM * P.decay x₀ k.val * ‖u‖) ^ 2 / P.b := by
  set c := fill P.O (y, P.fixed s) with hc
  set f := fun z : EuclidCoords P.T d =>
    _root_.fderiv ℝ P.F (fill P.T (z, c)) (siteIns x₀ u) with hfdef
  set μ := diskLaw P.tests.σ P.b (P.pot P.T c) with hμ
  have hM : ∀ k : P.T, 0 ≤ P.CM * P.decay x₀ k.val * ‖u‖ := fun k =>
    mul_nonneg (mul_nonneg P.CM_pos.le (Real.exp_nonneg _)) (norm_nonneg _)
  have hf := smooth_dirF P P.T c (siteIns x₀ u)
  have hb : ∀ z ∈ diskDomain (ι := P.T) (d := d) P.tests.σ, ∀ k,
      ‖euclidSite (euclidGrad f z) k‖ ≤ P.CM * P.decay x₀ k.val * ‖u‖ :=
    fun z _ k => grad_dirF P P.T c x₀ hx₀ u z k
  have h := (P.cov_le P.T c f f hf hf _ _ hM hM hb hb).2
  have he : var P.b P.phi (siteMeasure P.toDiskData P.T) (s, y) f = euclidCov μ f f := by
    rw [var, avg_eq_integral, avg_eq_integral]
    simp only [euclidCov, sq, hμ, hc]
  rw [he, le_div_iff₀ P.b_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) P.b_pos.le).trans
    (h.trans (quad_le P N P.T hrow _ hM))

/-- The conditional probability of an event of the tested sites. -/
private noncomputable def Path.cond (E : Set (EuclidCoords P.T d)) (t : ℝ)
    (y : EuclidCoords P.O d) : ℝ :=
  avg P.b P.phi (siteMeasure P.toDiskData P.T) (t, y) (E.indicator 1)

/-- The conditional mean of the velocity of the potential. -/
private noncomputable def Path.drift (t : ℝ) (y : EuclidCoords P.O d) : ℝ :=
  avg P.b P.phi (siteMeasure P.toDiskData P.T) (t, y) (dpot P.phi (t, y) (1, 0))

private theorem contDiff_cond {E : Set (EuclidCoords P.T d)} (hE : MeasurableSet E) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (P.cond E t) := by
  have := siteMeasure_ne_zero P.toDiskData P.T
  exact (fderiv_avg_indicator (b := P.b) (carrier P.toDiskData P.T) P.contDiff_phi hE).1.comp
    (contDiff_const.prodMk contDiff_id)

/-- The conditional probability has a gradient decaying in the distance to the tested
sites. -/
private theorem abs_fderiv_cond_le (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X, P.decay k l ≤ N)
    {E : Set (EuclidCoords P.T d)} (hE : MeasurableSet E) (t : ℝ) (y : EuclidCoords P.O d)
    (o : P.O) (u : Amb d) :
    |_root_.fderiv ℝ (P.cond E t) y (siteIns o u)| ≤
      Real.sqrt P.b * Real.sqrt (P.CK * N) *
        (∑ k : P.T, P.CM * P.decay o.val k.val) * ‖u‖ := by
  have := siteMeasure_ne_zero P.toDiskData P.T
  have hμ := carrier P.toDiskData P.T
  have hΦ := P.contDiff_phi
  have hb := P.b_pos
  have hN : 0 ≤ N := (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hrow P.z₀)
  have hCKN : 0 ≤ P.CK * N := mul_nonneg P.CK_pos.le hN
  have hoT : o.val ∉ P.T := fun h => Finset.disjoint_left.mp P.disj h o.property
  have hGj := fderiv_avg_indicator (b := P.b) hμ hΦ hE
  set J : EuclidCoords P.O d →L[ℝ] ℝ × EuclidCoords P.O d :=
    ContinuousLinearMap.inr ℝ ℝ (EuclidCoords P.O d) with hJ
  have h1 : _root_.fderiv ℝ (P.cond E t) y (siteIns o u) =
      _root_.fderiv ℝ (fun p => avg P.b P.phi (siteMeasure P.toDiskData P.T) p (E.indicator 1))
        (t, y) (0, siteIns o u) := by
    have h2 : P.cond E t = fun y =>
        (fun p => avg P.b P.phi (siteMeasure P.toDiskData P.T) p (E.indicator 1))
          (J y + (t, 0)) := by
      funext y'
      simp [Path.cond, hJ]
    have h3 : J y + (t, 0) = (t, y) := by simp [hJ]
    have h4 := ((hGj.1.differentiable (by simp)) (J y + (t, 0))).hasFDerivAt.comp y
      (J.hasFDerivAt.add_const (t, 0))
    rw [h2]
    refine (congrArg (fun L => L (siteIns o u)) h4.fderiv).trans ?_
    rw [h3]
    rfl
  have hcov := abs_cov_indicator_le (b := P.b) hμ hΦ (t, y) hE
    (continuous_dpot hΦ (t, y) (0, siteIns o u))
  have hvar : var P.b P.phi (siteMeasure P.toDiskData P.T) (t, y)
        (dpot P.phi (t, y) (0, siteIns o u)) ≤
      P.CK * N * (∑ k : P.T, P.CM * P.decay o.val k.val * ‖u‖) ^ 2 / P.b := by
    rw [dpot_other]
    exact var_dirF P N hrow t y o.val hoT u
  rw [h1, hGj.2, abs_mul, abs_neg, abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (hcov.trans (Real.sqrt_le_sqrt hvar)) hb.le).trans_eq ?_
  have h0 : 0 ≤ ∑ k : P.T, P.CM * P.decay o.val k.val * ‖u‖ := sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg P.CM_pos.le (Real.exp_nonneg _)) (norm_nonneg _)
  have hsbb : P.b / Real.sqrt P.b = Real.sqrt P.b := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hb).ne', Real.mul_self_sqrt hb.le]
  rw [Real.sqrt_div' _ hb.le, Real.sqrt_mul hCKN, Real.sqrt_sq h0, ← mul_div_assoc,
    mul_div_right_comm, hsbb, ← sum_mul]
  ring

/-! ## The law of all free sites as an iterated integral -/

/-- Integrals against the law of all free sites are iterated integrals of the weights. -/
private theorem exists_iterated :
    ∃ e : EuclidCoords P.T d × EuclidCoords P.O d ≃ᵐ EuclidCoords (P.T ∪ P.O : Finset g.X) d,
      (∀ p, projT P.T P.O (e p) = p.1 ∧ projO P.T P.O (e p) = p.2) ∧
      (∀ (s : ℝ) (Ψ : EuclidCoords (P.T ∪ P.O : Finset g.X) d → ℝ), Continuous Ψ →
        Integrable (fun q => Ψ (e q) * wt P.b P.phi (s, q.2) q.1)
          ((siteMeasure P.toDiskData P.T).prod (siteMeasure P.toDiskData P.O))) ∧
      ∀ (s : ℝ) (Ψ : EuclidCoords (P.T ∪ P.O : Finset g.X) d → ℝ),
        Integrable (fun q => Ψ (e q) * wt P.b P.phi (s, q.2) q.1)
          ((siteMeasure P.toDiskData P.T).prod (siteMeasure P.toDiskData P.O)) →
        ∫ w, Ψ w ∂P.law s =
          (∫ y, (∫ x, Ψ (e (x, y)) * wt P.b P.phi (s, y) x ∂siteMeasure P.toDiskData P.T)
              ∂siteMeasure P.toDiskData P.O) /
            ∫ y, mass P.b P.phi (siteMeasure P.toDiskData P.T) (s, y)
              ∂siteMeasure P.toDiskData P.O := by
  have hμ := carrier P.toDiskData P.T
  have hν := carrier P.toDiskData P.O
  set μ := siteMeasure P.toDiskData P.T with hμdef
  set ν := siteMeasure P.toDiskData P.O with hνdef
  obtain ⟨e, he, hp⟩ := exists_splitting (d := d) P.T P.O P.disj
  have hfine : ∀ (s : ℝ) (q : EuclidCoords P.T d × EuclidCoords P.O d),
      wt P.b P.phi (s, q.2) q.1 =
        Real.exp (-P.b * P.F (fill (P.T ∪ P.O) (e q, P.fixed s))) := by
    intro s q
    rw [fill_union, (hp q).1, (hp q).2]
    rfl
  have hprodC : CompactCarrier (μ.prod ν)
      (closedDisk P.T d P.tests.σ ×ˢ closedDisk P.O d P.tests.σ) := by
    have := hμ.finite
    have := hν.finite
    refine ⟨inferInstance, hμ.compact.prod hν.compact, ?_⟩
    rw [← Measure.prod_restrict, hμ.restrict, hν.restrict]
  have hwtc : ∀ s : ℝ, Continuous
      fun q : EuclidCoords P.T d × EuclidCoords P.O d => wt P.b P.phi (s, q.2) q.1 := by
    intro s
    have h1 := P.contDiff_phi.continuous
    have h2 : Continuous fun q : EuclidCoords P.T d × EuclidCoords P.O d =>
        (((s, q.2), q.1) : (ℝ × EuclidCoords P.O d) × EuclidCoords P.T d) := by fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul (h1.comp h2))
  have hec : Continuous e := by
    have h1 : (e : _ → _) = fun q => fun a => if h : a.1.val ∈ P.T
        then q.1 (⟨a.1.val, h⟩, a.2)
        else q.2 (⟨a.1.val, (mem_union.mp a.1.property).resolve_left h⟩, a.2) := by
      funext q a
      split_ifs with h
      · rw [← (hp q).1]
        rfl
      · rw [← (hp q).2]
        rfl
    rw [h1]
    refine continuous_pi fun a => ?_
    split_ifs with h
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  have hint : ∀ (s : ℝ) (Ψ : EuclidCoords (P.T ∪ P.O : Finset g.X) d → ℝ), Continuous Ψ →
      Integrable (fun q => Ψ (e q) * wt P.b P.phi (s, q.2) q.1) (μ.prod ν) :=
    fun s Ψ hΨ => hprodC.integrable ((hΨ.comp hec).mul (hwtc s))
  have hsplit : ∀ (s : ℝ) (Ψ : EuclidCoords (P.T ∪ P.O : Finset g.X) d → ℝ),
      Integrable (fun q => Ψ (e q) * wt P.b P.phi (s, q.2) q.1) (μ.prod ν) →
      ∫ w, Ψ w ∂P.law s =
        (∫ y, (∫ x, Ψ (e (x, y)) * wt P.b P.phi (s, y) x ∂μ) ∂ν) /
          diskPartition P.tests.σ P.b (P.pot (P.T ∪ P.O) (P.fixed s)) := by
    intro s Ψ hi
    rw [Path.law, integral_diskLaw _ _ _ _ _ (P.continuousOn_pot _ _) (P.partition_pos _ _)]
    have h := integral_split P.toDiskData P.T P.O P.disj
      (fun w => P.F (fill (P.T ∪ P.O) (w, P.fixed s))) Ψ e he hp
      (hi.congr (Filter.Eventually.of_forall fun q => by simp only [hfine]))
    congr 1
    refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (Ψ (e (x, y)) * ·) (hfine s (x, y)).symm)
  have hZ : ∀ s : ℝ, diskPartition P.tests.σ P.b (P.pot (P.T ∪ P.O) (P.fixed s)) =
      ∫ y, mass P.b P.phi μ (s, y) ∂ν := by
    intro s
    have h := hsplit s (fun _ => 1) (hint s _ continuous_const)
    have : IsProbabilityMeasure (P.law s) :=
      (P.cov_le (P.T ∪ P.O) (P.fixed s) 0 0 contDiff_const contDiff_const 0 0
        (fun _ => le_rfl) (fun _ => le_rfl)
        (fun z _ k => norm_siteGrad_le 0 z k le_rfl fun u => by simp)
        (fun z _ k => norm_siteGrad_le 0 z k le_rfl fun u => by simp)).1
    rw [integral_const, probReal_univ, one_smul] at h
    simp only [one_mul] at h
    rw [eq_div_iff (P.partition_pos _ _).ne', one_mul] at h
    exact h
  exact ⟨e, hp, hint, fun s Ψ hi => (hsplit s Ψ hi).trans (by rw [hZ])⟩

/-- The integral of the weight times a function of the tested sites. -/
private theorem integral_mul_wt (s : ℝ) (y : EuclidCoords P.O d)
    (f : EuclidCoords P.T d → ℝ) :
    ∫ x, f x * wt P.b P.phi (s, y) x ∂siteMeasure P.toDiskData P.T =
      mass P.b P.phi (siteMeasure P.toDiskData P.T) (s, y) *
        avg P.b P.phi (siteMeasure P.toDiskData P.T) (s, y) f := by
  have := siteMeasure_ne_zero P.toDiskData P.T
  rw [avg, mul_div_cancel₀ _ (mass_pos (carrier P.toDiskData P.T) P.contDiff_phi _).ne']

/-- The probability of the event is the weighted mean of the conditional probability. -/
private theorem real_law {E : Set (EuclidCoords P.T d)} (hE : MeasurableSet E) (s : ℝ) :
    (P.law s).real (projT P.T P.O ⁻¹' E) =
      (∫ y, mass P.b P.phi (siteMeasure P.toDiskData P.T) (s, y) * P.cond E s y
          ∂siteMeasure P.toDiskData P.O) /
        ∫ y, mass P.b P.phi (siteMeasure P.toDiskData P.T) (s, y)
          ∂siteMeasure P.toDiskData P.O := by
  obtain ⟨e, hp, hint, hsplit⟩ := exists_iterated P
  have hm : MeasurableSet (projT (d := d) P.T P.O ⁻¹' E) :=
    (projT P.T P.O).continuous.measurable hE
  set Ψ : EuclidCoords (P.T ∪ P.O : Finset g.X) d → ℝ :=
    (projT P.T P.O ⁻¹' E).indicator 1 with hΨ
  have hΨe : ∀ x y, Ψ (e (x, y)) = E.indicator 1 x := by
    intro x y
    have h1 : projT P.T P.O (e (x, y)) = x := (hp (x, y)).1
    have h2 : e (x, y) ∈ projT P.T P.O ⁻¹' E ↔ x ∈ E := by rw [Set.mem_preimage, h1]
    by_cases hx : x ∈ E
    · rw [hΨ, indicator_of_mem (h2.mpr hx), indicator_of_mem hx]
      rfl
    · rw [hΨ, indicator_of_notMem (mt h2.mp hx), indicator_of_notMem hx]
  have hi : Integrable (fun q => Ψ (e q) * wt P.b P.phi (s, q.2) q.1)
      ((siteMeasure P.toDiskData P.T).prod (siteMeasure P.toDiskData P.O)) := by
    have h1 := (hint s (fun _ => 1) continuous_const).indicator
      (show MeasurableSet (e ⁻¹' (projT P.T P.O ⁻¹' E)) from e.measurable hm)
    refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    by_cases hq : e q ∈ projT P.T P.O ⁻¹' E
    · rw [indicator_of_mem (show q ∈ e ⁻¹' (projT P.T P.O ⁻¹' E) from hq), hΨ,
        indicator_of_mem hq]
      rfl
    · rw [indicator_of_notMem (show q ∉ e ⁻¹' (projT P.T P.O ⁻¹' E) from hq), hΨ,
        indicator_of_notMem hq, zero_mul]
  rw [← integral_indicator_one hm, ← hΨ, hsplit s Ψ hi]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Path.cond, ← integral_mul_wt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hΨe])

/-- The covariance of the velocity with the conditional probability, after conditioning. -/
private theorem euclidCov_law {E : Set (EuclidCoords P.T d)} (hE : MeasurableSet E) (t : ℝ) :
    let μ := siteMeasure P.toDiskData P.T
    let M := fun f : EuclidCoords P.O d → ℝ =>
      (∫ y, mass P.b P.phi μ (t, y) * f y ∂siteMeasure P.toDiskData P.O) /
        ∫ y, mass P.b P.phi μ (t, y) ∂siteMeasure P.toDiskData P.O
    euclidCov (P.law t) (P.fullDot t) (fun w => P.cond E t (projO P.T P.O w)) =
      M (fun y => P.drift t y * P.cond E t y) - M (P.drift t) * M (P.cond E t) := by
  intro μ M
  obtain ⟨e, hp, hint, hsplit⟩ := exists_iterated P
  set G := P.cond E t with hG
  have hfs : Continuous (P.fullDot t) :=
    (smooth_dirF P (P.T ∪ P.O) (P.fixed t) (siteIns P.z₀ P.v)).continuous
  have hhs : Continuous fun w => G (projO P.T P.O w) :=
    (contDiff_cond P hE t).continuous.comp (projO P.T P.O).continuous
  have hfine : ∀ x y, P.fullDot t (e (x, y)) = dpot P.phi (t, y) (1, 0) x := by
    intro x y
    rw [dpot_time, Path.fullDot, fill_union, (hp (x, y)).1, (hp (x, y)).2]
  have hGe : ∀ x y, G (projO P.T P.O (e (x, y))) = G y := by
    intro x y
    rw [(hp (x, y)).2]
  have hF : ∀ y, ∫ x, P.fullDot t (e (x, y)) * wt P.b P.phi (t, y) x ∂μ =
      mass P.b P.phi μ (t, y) * P.drift t y := by
    intro y
    rw [Path.drift, ← integral_mul_wt]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hfine])
  have hprodc : Continuous fun z => P.fullDot t z * G (projO P.T P.O z) := hfs.mul hhs
  unfold euclidCov
  dsimp only
  rw [hsplit t (fun z => P.fullDot t z * G (projO P.T P.O z)) (hint t _ hprodc),
    hsplit t _ (hint t _ hfs), hsplit t _ (hint t _ hhs)]
  congr 2
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← mul_assoc, ← hF, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGe]
    ring
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall hF)
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [show mass P.b P.phi μ (t, y) = ∫ x, wt P.b P.phi (t, y) x ∂μ from rfl,
      ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGe]
    ring

/-- The covariance of the velocity with the conditional probability is small. -/
private theorem euclidCov_le (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X, P.half k l ≤ N)
    {E : Set (EuclidCoords P.T d)} (hE : MeasurableSet E) (t : ℝ) :
    P.b * |euclidCov (P.law t) (P.fullDot t) (fun w => P.cond E t (projO P.T P.O w))| ≤
      Real.sqrt P.b * (Real.sqrt (P.CK * N) * P.CM * (P.CK * P.CM * N ^ 2) * ‖P.v‖ *
        ∑ k : P.T, P.half P.z₀ k.val) := by
  have hrow' : ∀ k : g.X, ∑ l : g.X, P.decay k l ≤ N := fun k =>
    (sum_le_sum fun l _ => decay_le_half P k l).trans (hrow k)
  set G := P.cond E t with hG
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_cond P hE t
  have hfs : ContDiff ℝ (⊤ : ℕ∞) (P.fullDot t) :=
    smooth_dirF P (P.T ∪ P.O) (P.fixed t) (siteIns P.z₀ P.v)
  have hhs : ContDiff ℝ (⊤ : ℕ∞) (fun w => G (projO P.T P.O w)) :=
    hGs.comp (projO P.T P.O).contDiff
  set Mf : (P.T ∪ P.O : Finset g.X) → ℝ := fun x => P.CM * P.decay P.z₀ x.val * ‖P.v‖ with hMf
  set NG : P.O → ℝ := fun o =>
    Real.sqrt P.b * Real.sqrt (P.CK * N) * ∑ k : P.T, P.CM * P.decay o.val k.val with hNG
  set Mh : (P.T ∪ P.O : Finset g.X) → ℝ := fun x =>
    if h : x.val ∈ P.O then NG ⟨x.val, h⟩ else 0 with hMh
  have hMf0 : ∀ x, 0 ≤ Mf x := fun x =>
    mul_nonneg (mul_nonneg P.CM_pos.le (Real.exp_nonneg _)) (norm_nonneg _)
  have hNG0 : ∀ o, 0 ≤ NG o := fun o =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (sum_nonneg fun k _ => mul_nonneg P.CM_pos.le (Real.exp_nonneg _))
  have hMh0 : ∀ x, 0 ≤ Mh x := by
    intro x
    simp only [hMh]
    split_ifs
    · exact hNG0 _
    · exact le_rfl
  have hbf : ∀ z ∈ diskDomain (ι := (P.T ∪ P.O : Finset g.X)) (d := d) P.tests.σ, ∀ x,
      ‖euclidSite (euclidGrad (P.fullDot t) z) x‖ ≤ Mf x :=
    fun z _ x => grad_dirF P (P.T ∪ P.O) (P.fixed t) P.z₀ P.outside P.v z x
  have hbh : ∀ z ∈ diskDomain (ι := (P.T ∪ P.O : Finset g.X)) (d := d) P.tests.σ, ∀ x,
      ‖euclidSite (euclidGrad (fun w => G (projO P.T P.O w)) z) x‖ ≤ Mh x := by
    intro z _ x
    refine norm_siteGrad_le _ _ _ (hMh0 x) fun u => ?_
    have hd := (hGs.differentiable (by simp) (projO P.T P.O z)).hasFDerivAt.comp z
      (projO (d := d) P.T P.O).hasFDerivAt
    refine le_of_eq_of_le (congrArg (fun L => |L (siteIns x u)|) hd.fderiv) ?_
    rw [ContinuousLinearMap.comp_apply]
    simp only [hMh]
    split_ifs with hx
    · have h1 : projO P.T P.O (siteIns x u) = siteIns (⟨x.val, hx⟩ : P.O) u := by
        funext a
        change siteIns x u (⟨a.1.val, _⟩, a.2) = _
        rw [siteIns_apply, siteIns_apply]
        exact ite_cond_congr (propext (by simp [Subtype.ext_iff]))
      rw [h1]
      exact abs_fderiv_cond_le P N hrow' hE t _ _ _
    · have h1 : projO P.T P.O (siteIns x u) = 0 := by
        funext a
        change siteIns x u (⟨a.1.val, _⟩, a.2) = 0
        rw [siteIns_apply, ite_eq_right]
        intro h
        exact hx (by
          have := congrArg Subtype.val h
          exact this ▸ a.1.property)
      rw [h1, map_zero, abs_zero, zero_mul]
  refine (P.cov_le (P.T ∪ P.O) (P.fixed t) _ _ hfs hhs Mf Mh hMf0 hMh0 hbf hbh).2.trans ?_
  set A : ℝ := P.CK * P.CM * ‖P.v‖ * Real.sqrt P.b * Real.sqrt (P.CK * N) * P.CM with hA
  have hA0 : 0 ≤ A := by
    have h1 := P.CK_pos.le
    have h2 := P.CM_pos.le
    have h3 := norm_nonneg P.v
    positivity
  have hin : ∀ x : (P.T ∪ P.O : Finset g.X),
      ∑ y : (P.T ∪ P.O : Finset g.X), P.CK * P.decay x.val y.val * Mf x * Mh y =
        A * ∑ y : P.O, ∑ k : P.T,
          P.decay P.z₀ x.val * P.decay x.val y.val * P.decay y.val k.val := by
    intro x
    rw [← (Equiv.Finset.union P.T P.O P.disj).sum_comp, Fintype.sum_sum_type]
    have h1 : ∀ k : P.T, Mh (Equiv.Finset.union P.T P.O P.disj (.inl k)) = 0 := by
      intro k
      exact dite_eq_right fun h => Finset.disjoint_left.mp P.disj k.property h
    have h2 : ∀ o : P.O, Mh (Equiv.Finset.union P.T P.O P.disj (.inr o)) = NG o := by
      intro o
      exact dite_eq_left o.property
    rw [sum_eq_zero fun k _ => by rw [h1, mul_zero], zero_add, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [h2]
    have h3 : (Equiv.Finset.union P.T P.O P.disj (.inr o)).val = o.val := rfl
    rw [h3]
    simp only [hMf, hNG, hA, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun x _ => hin x, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (triple_sum P N hrow) hA0).trans_eq ?_
  rw [hA]
  ring

/-! ## The derivative in the time -/

/-- The mean conditional covariance is small. -/
private theorem first_term_le (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X, P.half k l ≤ N) :
    |P.b| * Real.sqrt (P.CK * N * (∑ k : P.T, P.CM * P.decay P.z₀ k.val * ‖P.v‖) ^ 2 / P.b) ≤
      Real.sqrt P.b * (Real.sqrt (P.CK * N) * P.CM * ‖P.v‖ *
        ∑ k : P.T, P.half P.z₀ k.val) := by
  have hb := P.b_pos
  have hN : 0 ≤ N := (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hrow P.z₀)
  have hCKN : 0 ≤ P.CK * N := mul_nonneg P.CK_pos.le hN
  set SM : ℝ := ∑ k : P.T, P.CM * P.decay P.z₀ k.val * ‖P.v‖ with hSM
  have hSM0 : 0 ≤ SM := sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg P.CM_pos.le (Real.exp_nonneg _)) (norm_nonneg _)
  have hsum : SM ≤ P.CM * ‖P.v‖ * ∑ k : P.T, P.half P.z₀ k.val := by
    rw [hSM, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (decay_le_half P _ _)
      (mul_nonneg P.CM_pos.le (norm_nonneg _))
  have hsbb : P.b / Real.sqrt P.b = Real.sqrt P.b := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hb).ne', Real.mul_self_sqrt hb.le]
  rw [abs_of_pos hb, Real.sqrt_div' _ hb.le, Real.sqrt_mul hCKN, Real.sqrt_sq hSM0,
    ← mul_div_assoc, mul_div_right_comm, hsbb]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [mul_assoc, mul_assoc, ← mul_assoc P.CM]
  exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)

/-- The probability of an event of the tested sites is differentiable in the time, with a
derivative decaying in the distance from the moving site to the tested sites. -/
theorem Path.exists_deriv (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X, P.half k l ≤ N)
    {E : Set (EuclidCoords P.T d)} (hE : MeasurableSet E) (t : ℝ) :
    ∃ D : ℝ, HasDerivAt (fun s => (P.law s).real (projT P.T P.O ⁻¹' E)) D t ∧
      |D| ≤ Real.sqrt P.b * P.total N * ‖P.v‖ * ∑ k : P.T, P.half P.z₀ k.val := by
  have hrow' : ∀ k : g.X, ∑ l : g.X, P.decay k l ≤ N := fun k =>
    (sum_le_sum fun l _ => decay_le_half P k l).trans (hrow k)
  have hb := P.b_pos
  have := siteMeasure_ne_zero P.toDiskData P.T
  have := siteMeasure_ne_zero P.toDiskData P.O
  have hV : ∀ y ∈ closedDisk P.O d P.tests.σ,
      var P.b P.phi (siteMeasure P.toDiskData P.T) (t, y) (dpot P.phi (t, y) (1, 0)) ≤
        P.CK * N * (∑ k : P.T, P.CM * P.decay P.z₀ k.val * ‖P.v‖) ^ 2 / P.b := by
    intro y _
    rw [dpot_time]
    exact var_dirF P N hrow' t y P.z₀ P.z₀_not_T P.v
  obtain ⟨D, hD, hbound⟩ := exists_deriv_joint P.contDiff_phi (carrier P.toDiskData P.T)
    (carrier P.toDiskData P.O) hE P.b t hV
  refine ⟨D, hD.congr_of_eventuallyEq (Filter.Eventually.of_forall (real_law P hE)),
    hbound.trans ?_⟩
  have hcov := euclidCov_le P N hrow hE t
  rw [euclidCov_law P hE t] at hcov
  have h : ∀ x : ℝ, |P.b * x| = P.b * |x| := fun x => by rw [abs_mul, abs_of_pos hb]
  refine (add_le_add (first_term_le P N hrow) ((h _).le.trans hcov)).trans_eq ?_
  unfold DiskData.total
  ring

/-- **The interpolation bound**: moving one fixed site from time zero to time one. -/
theorem Path.abs_law_sub_le (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X, P.half k l ≤ N)
    {E : Set (EuclidCoords P.T d)} (hE : MeasurableSet E) :
    |(P.law 1).real (projT P.T P.O ⁻¹' E) - (P.law 0).real (projT P.T P.O ⁻¹' E)| ≤
      Real.sqrt P.b * P.total N * ‖P.v‖ * ∑ k : P.T, P.half P.z₀ k.val := by
  choose D hD hbound using fun t => P.exists_deriv N hrow hE t
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (fun t _ => (hD t).hasDerivWithinAt) (fun t _ => hbound t)
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  simpa using h

end SigmaModel.CalPinnedOneSite
