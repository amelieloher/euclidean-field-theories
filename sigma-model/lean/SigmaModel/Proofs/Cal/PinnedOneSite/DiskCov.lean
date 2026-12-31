module

public import SigmaModel.Proofs.Del.ResidualBridge.Potential
public import SigmaModel.Proofs.Stiff.DiskRepresentation.Proof
import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# The covariance bound for a part of the free sites (P2:L4672–4691)

A convex potential with decaying Hessian on all fine sites is restricted to the coordinates of a
set `S` of sites, the other coordinates being fixed at arbitrary values. The disk law of the
restriction, with the site terms of `S`, has the covariance bound of `DiskCovariance`, with a
kernel in the distance of blocks which does not depend on `S` or on the fixed values.
-/

public section

namespace SigmaModel.CalPinnedOneSite

open Compact Stiff Finset MeasureTheory Set
open DelResidualBridge (covRate covRate_pos)
open GluedCovariance (BlockPotential siteIns siteIns_apply)

variable {g : Grid} {d : ℕ}

/-- The coordinates of the sites of `S` taken from `z`, the others from `c`. -/
@[expose] noncomputable def fill (S : Finset g.X) :
    EuclidCoords S d × EuclidCoords g.X d →L[ℝ] EuclidCoords g.X d :=
  ContinuousLinearMap.pi fun a =>
    if h : a.1 ∈ S then
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord S d => ℝ) (⟨a.1, h⟩, a.2)).comp
        (ContinuousLinearMap.fst ℝ _ _)
    else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord g.X d => ℝ) a).comp
        (ContinuousLinearMap.snd ℝ _ _)

theorem fill_apply (S : Finset g.X) (z : EuclidCoords S d) (c : EuclidCoords g.X d)
    (a : EuclidCoord g.X d) :
    fill S (z, c) a = if h : a.1 ∈ S then z (⟨a.1, h⟩, a.2) else c a := by
  unfold fill
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

theorem fill_siteIns (S : Finset g.X) (k : S) (v : Amb d) :
    fill S (siteIns k v, 0) = siteIns k.val v := by
  funext a
  rw [fill_apply, siteIns_apply]
  split_ifs with h h1 h1
  · rw [siteIns_apply, ite_eq_left (Subtype.ext h1)]
  · rw [siteIns_apply, ite_eq_right (fun e => h1 (congrArg Subtype.val e))]
  · exact absurd (h1 ▸ k.property) h
  · rfl

private theorem sum_fill_sq (S : Finset g.X) (v : EuclidCoords S d) :
    ∑ a, (fill S (v, 0) a) ^ 2 = ∑ a, v a ^ 2 := by
  let j : EuclidCoord S d → EuclidCoord g.X d := fun a => (a.1.val, a.2)
  have hj : Function.Injective j := by
    intro a a' h
    simp only [j, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  refine (Fintype.sum_of_injective j hj (fun a => v a ^ 2)
    (fun a => (fill S (v, 0) a) ^ 2) (fun a ha => ?_) (fun a => ?_)).symm
  · have h : a.1 ∉ S := fun h => ha ⟨(⟨a.1, h⟩, a.2), rfl⟩
    rw [fill_apply, dite_eq_right h]
    simp
  · rw [fill_apply, dite_eq_left (show (j a).1 ∈ S from a.1.property)]

/-- The restriction of a block potential to the sites of `S`. -/
theorem blockPotential_fill {F : EuclidCoords g.X d → ℝ} {γ : ℝ} {H : g.X → g.X → ℝ}
    (hF : BlockPotential F γ H) (S : Finset g.X) (c : EuclidCoords g.X d) :
    BlockPotential (fun z : EuclidCoords S d => F (fill S (z, c))) γ
      (fun k l => H k.val l.val) := by
  set L : EuclidCoords S d →L[ℝ] EuclidCoords g.X d :=
    (fill S).comp (ContinuousLinearMap.inl ℝ _ _) with hL
  set c' : EuclidCoords g.X d := fill S (0, c) with hc'
  have hA : ∀ z, fill S (z, c) = L z + c' := by
    intro z
    rw [hL, hc', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add]
  have htemp : Function.HasTemperateGrowth (fun z => F (L z + c')) :=
    hF.temperate.comp (L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const c'))
  have hF2 : ContDiff ℝ 2 F := hF.temperate.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h1 : ∀ z, _root_.fderiv ℝ (fun z => F (L z + c')) z =
      (_root_.fderiv ℝ F (L z + c')).comp L := by
    intro z
    have hd := ((hF2.differentiable (by simp)) (L z + c')).hasFDerivAt
    exact (hd.comp z (L.hasFDerivAt.add_const c')).fderiv
  have h2 : ∀ z u v, _root_.fderiv ℝ (_root_.fderiv ℝ fun z => F (L z + c')) z u v =
      _root_.fderiv ℝ (_root_.fderiv ℝ F) (L z + c') (L u) (L v) := by
    intro z u v
    have hd : DifferentiableAt ℝ (_root_.fderiv ℝ F) (L z + c') :=
      (hF2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) _
    have h3 : DifferentiableAt ℝ (fun z => _root_.fderiv ℝ F (L z + c')) z :=
      hd.comp z (L.differentiableAt.add_const c')
    have h4 : _root_.fderiv ℝ (fun z => _root_.fderiv ℝ F (L z + c')) z =
        (_root_.fderiv ℝ (_root_.fderiv ℝ F) (L z + c')).comp L :=
      (hd.hasFDerivAt.comp z (L.hasFDerivAt.add_const c')).fderiv
    rw [funext h1, fderiv_clm_comp h3 (differentiableAt_const _), h4]
    simp
  have hfun : (fun z => F (fill S (z, c))) = fun z => F (L z + c') :=
    funext fun z => by rw [hA]
  have hLv : ∀ v, L v = fill S (v, 0) := fun v => rfl
  have hins : ∀ (k : S) (q : Amb d), L (siteIns k q) = siteIns k.val q := fun k q => by
    rw [hLv, fill_siteIns]
  rw [hfun]
  refine ⟨htemp, fun x y => hF.nonneg _ _, fun x y => hF.symm _ _, fun z v => ?_,
    fun z x y v w => ?_⟩
  · rw [h2]
    refine le_of_eq_of_le ?_ (hF.convex _ _)
    rw [hLv, sum_fill_sq]
  · rw [h2, hins, hins]
    exact hF.block _ _ _ _ _

/-- The data of the covariance bound: a convex potential on all fine sites with decaying
Hessian, and the radii of the tests. -/
structure DiskData (g : Grid) (d : ℕ) where
  tests : Tests
  b : ℝ
  cs : ℝ
  Cs : ℝ
  F : EuclidCoords g.X d → ℝ
  H : g.X → g.X → ℝ
  legal : g.Legal
  valid : tests.Valid
  radius : diskRadius tests.σ < 1/4
  sigma : tests.σ < 1/10
  b_pos : 0 < b
  cs_pos : 0 < cs
  Cs_pos : 0 < Cs
  block : BlockPotential F (cs / (g.L : ℝ)^2) H
  moment : ∀ x, ∑ y, H x y * (siteDist x y : ℝ)^2 *
    Real.exp (cs * siteDist x y / g.L) ≤ Cs

variable (D : DiskData g d)

/-- The decay rate in the distance of blocks. -/
@[expose] noncomputable def DiskData.rate : ℝ := covRate D.cs D.Cs

theorem DiskData.rate_pos : 0 < D.rate := covRate_pos D.cs_pos D.Cs_pos

/-- The exponential of the block distance of two fine sites. -/
@[expose] noncomputable def DiskData.decay (x y : g.X) : ℝ :=
  Real.exp (-D.rate * siteDist (g.index x) (g.index y))

/-- The constant of the covariance kernel. -/
@[expose] noncomputable def DiskData.CK : ℝ :=
  2 * (g.L : ℝ)^2 / D.cs * Real.exp (8 * D.rate)

/-- The constant of the mixed derivatives. -/
@[expose] noncomputable def DiskData.CM : ℝ := D.Cs * Real.exp (8 * D.cs)

/-- The disk law of the sites of `S` with the other coordinates at `c`. -/
@[expose] noncomputable def DiskData.pot (S : Finset g.X) (c : EuclidCoords g.X d)
    (z : EuclidCoords S d) : ℝ :=
  D.F (fill S (z, c)) + ∑ k, diskSite D.tests D.b (euclidSite z k)

private theorem L_pos (D : DiskData g d) : (0 : ℝ) < g.L := by
  have := D.legal.2.1
  exact_mod_cast (by omega : 0 < g.L)

theorem DiskData.CK_pos : 0 < D.CK := by
  have := L_pos D
  have := D.cs_pos
  unfold DiskData.CK
  positivity

theorem DiskData.CM_pos : 0 < D.CM := mul_pos D.Cs_pos (Real.exp_pos _)

private theorem kernel_le (x y : g.X) :
    2 / (D.cs / (g.L : ℝ)^2) *
        Real.exp (-euclidRate (D.cs / (g.L : ℝ)^2) (D.cs / g.L) D.Cs * siteDist x y) ≤
      D.CK * D.decay x y := by
  have hL := L_pos D
  have hr := D.rate_pos
  have hrate : euclidRate (D.cs / (g.L : ℝ)^2) (D.cs / g.L) D.Cs = D.rate / g.L := by
    have h3 : D.cs / (g.L : ℝ)^2 / (2 * (D.Cs + 1)) = D.cs / (2 * (D.Cs + 1)) / (g.L : ℝ)^2 :=
      div_right_comm _ _ _
    rw [euclidRate, h3, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL.le,
      min_div_div_right hL.le, DiskData.rate, covRate]
  unfold DiskData.CK DiskData.decay
  rw [hrate, mul_assoc, ← Real.exp_add, div_div_eq_mul_div]
  have := D.cs_pos
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 := RegularMapDecay.coarse_dist_le g D.legal x y
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  have h3 : D.rate / g.L * (siteDist x y : ℝ) = D.rate * ((siteDist x y : ℝ) / g.L) := by ring
  rw [neg_mul, neg_mul, h3]
  linarith

/-- The mixed second derivative of two different fine sites decays in the block distance. -/
theorem DiskData.mixed_le (w : EuclidCoords g.X d) {x y : g.X} (hxy : x ≠ y) (u v : Amb d) :
    |_root_.fderiv ℝ (_root_.fderiv ℝ D.F) w (siteIns y v) (siteIns x u)| ≤
      D.CM * D.decay x y * ‖u‖ * ‖v‖ := by
  refine (D.block.block w x y u v).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (norm_nonneg _)
  have hL := L_pos D
  have hdist : (1 : ℝ) ≤ siteDist x y := by
    have : siteDist x y ≠ 0 := by
      intro h
      refine hxy ?_
      unfold siteDist at h
      have h1 : (x.1 - y.1).valMinAbs.natAbs = 0 := by omega
      have h2 : (x.2 - y.2).valMinAbs.natAbs = 0 := by omega
      rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h1 : D.H x y * Real.exp (D.cs * siteDist x y / g.L) ≤ D.Cs := by
    refine le_trans ?_ (D.moment x)
    refine le_trans ?_ (single_le_sum (fun z _ => mul_nonneg (mul_nonneg (D.block.nonneg x z)
      (sq_nonneg _)) (Real.exp_nonneg _)) (mem_univ y))
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact le_mul_of_one_le_right (D.block.nonneg _ _) (one_le_pow₀ hdist)
  have h2 : D.H x y ≤ D.Cs * Real.exp (-(D.cs * siteDist x y / g.L)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1
  refine h2.trans ?_
  unfold DiskData.CM DiskData.decay
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) D.Cs_pos.le
  have h3 := RegularMapDecay.coarse_dist_le g D.legal x y
  have h4 : D.rate ≤ D.cs := min_le_left _ _
  have h5 := D.rate_pos
  have h6 : (0 : ℝ) ≤ siteDist (g.index x) (g.index y) := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h3 D.cs_pos.le
  have h8 := mul_le_mul_of_nonneg_right h4 h6
  have h9 : D.cs * siteDist x y / g.L = D.cs * ((siteDist x y : ℝ) / g.L) := by ring
  rw [h9]
  linarith

/-- The norm of the gradient at one site is bounded by the derivatives along that site. -/
theorem norm_siteGrad_le {ι : Type} [Fintype ι] [DecidableEq ι] (f : EuclidCoords ι d → ℝ)
    (z : EuclidCoords ι d) (k : ι) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u : Amb d, |_root_.fderiv ℝ f z (siteIns k u)| ≤ M * ‖u‖) :
    ‖euclidSite (euclidGrad f z) k‖ ≤ M := by
  set v := euclidSite (euclidGrad f z) k with hv
  have h1 : _root_.fderiv ℝ f z (siteIns k v) = ‖v‖ ^ 2 := by
    have h2 : (siteIns k v : EuclidCoords ι d) = ∑ a, v a • (Pi.single (k, a) 1 :
        EuclidCoords ι d) := by
      funext c
      rcases c with ⟨x, a⟩
      rw [siteIns_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    rw [h2, map_sum, EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, sq]
    rfl
  have h3 := (le_abs_self _).trans (h v)
  rw [h1, sq] at h3
  rcases (norm_nonneg v).eq_or_lt with h4 | h4
  · rw [← h4]
    exact hM
  · exact le_of_mul_le_mul_right h3 h4

/-- The closed disk. -/
@[expose] def closedDisk (ι : Type) (d : ℕ) (σ : ℝ) : Set (EuclidCoords ι d) :=
  {z | ∀ x, ‖euclidSite z x‖ ≤ diskRadius σ}

theorem continuous_siteCoord {ι : Type} (x : ι) :
    Continuous (fun z : EuclidCoords ι d => euclidSite z x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))

theorem isCompact_closedDisk (ι : Type) [Fintype ι] (d : ℕ) (σ : ℝ) :
    IsCompact (closedDisk ι d σ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · unfold closedDisk
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (continuous_siteCoord x).norm continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclidCoords ι d))
      (r := diskRadius σ)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (show 0 ≤ diskRadius σ by
      unfold diskRadius; positivity)]
    intro c
    exact (PiLp.norm_apply_le (euclidSite z c.1) c.2).trans (hz c.1)

private theorem smooth_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ℝ)
    {f : EuclidCoords ι d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ C : ℝ, ∀ z ∈ diskDomain σ, |f z| ≤ C ∧
      ∀ x, ‖euclidSite (euclidGrad f z) x‖ ≤ C := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedDisk ι d σ).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedDisk ι d σ).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max K₀ (max (K₁ * ‖(siteIns : ι → Amb d →L[ℝ] EuclidCoords ι d)‖) 0),
    fun z hz => ?_⟩
  have hz' : z ∈ closedDisk ι d σ := fun x => (hz x).le
  refine ⟨(hK₀ z hz').trans (le_max_left _ _), fun x => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  refine norm_siteGrad_le f z x (le_max_right _ _) fun u => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hK10 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ z hz')
  have h1 := (_root_.fderiv ℝ f z).le_opNorm (siteIns x u)
  have h2 : ‖(siteIns x u : EuclidCoords ι d)‖ ≤
      ‖(siteIns : ι → Amb d →L[ℝ] EuclidCoords ι d)‖ * ‖u‖ :=
    (siteIns x).le_of_opNorm_le (norm_le_pi_norm _ x) u
  rw [← Real.norm_eq_abs, mul_assoc]
  exact h1.trans (mul_le_mul (hK₁ z hz') h2 (norm_nonneg _) hK10)

/-- **The covariance bound of the disk law on a set of sites**, P2:L4680–4688. -/
theorem DiskData.cov_le (S : Finset g.X) (c : EuclidCoords g.X d)
    (f h : EuclidCoords S d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (Mf Mh : S → ℝ) (hMf : ∀ x, 0 ≤ Mf x) (hMh : ∀ x, 0 ≤ Mh x)
    (bf : ∀ z ∈ diskDomain D.tests.σ, ∀ x, ‖euclidSite (euclidGrad f z) x‖ ≤ Mf x)
    (bh : ∀ z ∈ diskDomain D.tests.σ, ∀ x, ‖euclidSite (euclidGrad h z) x‖ ≤ Mh x) :
    IsProbabilityMeasure (diskLaw D.tests.σ D.b (D.pot S c)) ∧
    D.b * |euclidCov (diskLaw D.tests.σ D.b (D.pot S c)) f h| ≤
      ∑ x : S, ∑ y : S, D.CK * D.decay x.val y.val * Mf x * Mh y := by
  let : PseudoMetricSpace g.X := CompactMinimumTools.siteMetric g.fine
  have hL := L_pos D
  have hγ : 0 < D.cs / (g.L : ℝ)^2 := div_pos D.cs_pos (pow_pos hL 2)
  have haL : 0 < D.cs / (g.L : ℝ) := div_pos D.cs_pos hL
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  have hσ : 0 < D.tests.σ := D.valid.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2 * D.tests.σ^2) (4 * D.tests.σ^2)
    (by have := pow_pos hσ 2; linarith)
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  set G : EuclidCoords g.X d → ℝ := fun w => D.F (fill S (fun a => w (a.1.val, a.2), c)) with hG
  have hput : ∀ z : EuclidCoords S d, G (fun a : EuclidCoord g.X d =>
      if h : a.1 ∈ S then z (⟨a.1, h⟩, a.2) else (0 : EuclidCoords g.X d) a) =
      D.F (fill S (z, c)) := by
    intro z
    refine congrArg (fun y => D.F (fill S (y, c))) (funext fun a => ?_)
    exact dite_eq_left a.1.property
  have hwall : ∀ N : ℕ, EuclidPotential (fun z : EuclidCoords S d => D.F (fill S (z, c)) +
        ∑ x, (penExtension D.tests penCut (radialChord radial (euclidSite z x) 0) +
          wallApprox D.tests wallCut N (radialChord radial (euclidSite z x) 0) / D.b))
        (D.cs / (g.L : ℝ)^2) ∧
      ∃ B : S → S → ℝ, EuclidRange (fun z : EuclidCoords S d => D.F (fill S (z, c)) +
        ∑ x, (penExtension D.tests penCut (radialChord radial (euclidSite z x) 0) +
          wallApprox D.tests wallCut N (radialChord radial (euclidSite z x) 0) / D.b)) B
        (D.cs / g.L) D.Cs := by
    intro N
    obtain ⟨hφt, hφc, κ, hκ, hφb⟩ := GluedCovariance.smoothedSite (d := d) D.valid D.b_pos
      radial penCut wallCut N
    have hs := GluedCovariance.blockPotential_siteSum (ι := S) hφt hφc hκ hφb
    have hW := (blockPotential_fill D.block S c).add hs
    rw [add_zero] at hW
    refine ⟨hW.euclidPotential hγ, _, hW.euclidRange haL D.Cs_pos.le fun x => ?_⟩
    have h1 : ∑ y : S, dist x y ^ 2 * Real.exp (D.cs / g.L * dist x y) *
          (D.H x.val y.val + if x = y then κ else 0) =
        ∑ y : S, D.H x.val y.val * (siteDist x.val y.val : ℝ)^2 *
          Real.exp (D.cs * siteDist x.val y.val / g.L) := by
      refine sum_congr rfl fun y _ => ?_
      change (siteDist x.val y.val : ℝ)^2 *
        Real.exp (D.cs / g.L * (siteDist x.val y.val : ℝ)) * _ = _
      by_cases hxy : x = y
      · subst hxy
        have h0 : siteDist x.val x.val = 0 := by simp [siteDist]
        simp [h0]
      · rw [ite_eq_right hxy, add_zero, div_mul_eq_mul_div]
        ring
    rw [h1, sum_coe_sort S fun y => D.H x.val y * (siteDist x.val y : ℝ)^2 *
      Real.exp (D.cs * siteDist x.val y / g.L)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
      mul_nonneg (mul_nonneg (D.block.nonneg _ _) (sq_nonneg _)) (Real.exp_nonneg _)).trans
      (D.moment x.val)
  have key := DiskCovariance.proof g.X d D.tests D.valid D.radius D.sigma D.b
    (D.cs / (g.L : ℝ)^2) (D.cs / g.L) D.Cs D.b_pos hγ haL D.Cs_pos.le radial penCut wallCut G S 0
    (fun x _ => by
      have h0 : euclidSite (0 : EuclidCoords g.X d) x = 0 := by
        ext a
        rfl
      rw [h0, norm_zero]
      exact DiskRepresentation.diskRadius_pos hσ (D.sigma.trans (by norm_num)))
  simp only [hput] at key
  obtain ⟨_, _, hprob', hcov⟩ := key hwall
  have hprob : IsProbabilityMeasure (diskLaw D.tests.σ D.b (D.pot S c)) := hprob'
  refine ⟨hprob, ?_⟩
  obtain ⟨Cf, hCf⟩ := smooth_bounds D.tests.σ hf
  obtain ⟨Ch, hCh⟩ := smooth_bounds D.tests.σ hh
  have h1 := hcov f h hf.continuous.measurable hh.continuous.measurable hf.contDiffOn
    hh.contDiffOn ⟨2 * Cf + 2 * Ch, fun z hz => by
      have a1 := (hCf z hz).1
      have a2 := (hCh z hz).1
      have c1 : 0 ≤ Cf := (abs_nonneg _).trans a1
      have c2 : 0 ≤ Ch := (abs_nonneg _).trans a2
      exact ⟨by linarith, fun x => by
        linarith [(hCf z hz).2 x, (hCh z hz).2 x]⟩⟩
  refine h1.trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_)
  have hae : ∀ᵐ z ∂diskLaw D.tests.σ D.b (D.pot S c),
      z ∈ diskDomain (ι := S) (d := d) D.tests.σ :=
    Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (DiskRepresentation.isOpen_diskDomain _).measurableSet)) _
  have hLp : ∀ (u : EuclidCoords S d → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → ∀ (M : S → ℝ) (x : S),
      0 ≤ M x → (∀ z ∈ diskDomain D.tests.σ, ‖euclidSite (euclidGrad u z) x‖ ≤ M x) →
      euclidLp (diskLaw D.tests.σ D.b (D.pot S c)) 2 (fun z => euclidSite (euclidGrad u z) x) ≤
        M x := by
    intro u husm M x hM hu
    have hcont : Continuous (fun z => euclidSite (euclidGrad u z) x) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
      exact (husm.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 := eLpNorm_le_of_ae_bound (p := ((2 : NNReal) : ENNReal))
      (μ := diskLaw D.tests.σ D.b (D.pot S c))
      (f := fun z => euclidSite (euclidGrad u z) x) (C := M x) hcont.aestronglyMeasurable
      (hae.mono hu)
    rw [measure_univ, ENNReal.one_rpow, one_mul] at h2
    exact ENNReal.toReal_le_of_le_ofReal hM h2
  have hk : euclidKernel (D.cs / (g.L : ℝ)^2) (D.cs / g.L) D.Cs x y ≤
      D.CK * D.decay x.val y.val := kernel_le D x.val y.val
  have hk0 : 0 ≤ D.CK * D.decay x.val y.val :=
    mul_nonneg D.CK_pos.le (Real.exp_nonneg _)
  exact mul_le_mul (mul_le_mul hk (hLp f hf Mf x (hMf x) fun z hz => bf z hz x)
      ENNReal.toReal_nonneg hk0) (hLp h hh Mh y (hMh y) fun z hz => bh z hz y)
    ENNReal.toReal_nonneg (mul_nonneg hk0 (hMf x))

theorem DiskData.continuousOn_pot (S : Finset g.X) (c : EuclidCoords g.X d) :
    ContinuousOn (D.pot S c) (diskDomain D.tests.σ) := by
  have h1 : Continuous fun z : EuclidCoords S d => D.F (fill S (z, c)) :=
    D.block.temperate.1.continuous.comp ((fill S).continuous.comp
      (continuous_id.prodMk continuous_const))
  refine h1.continuousOn.add (continuousOn_finsetSum _ fun k _ => ?_)
  have hs : 0 ≤ 1 - 2 * D.tests.σ ^ 2 := by
    have h1 : 0 < D.tests.σ := D.valid.2.2.2.2.2.2.2.2.2.2.1
    have h2 := D.sigma
    nlinarith
  exact (DiskRepresentation.continuousOn_diskSite D.valid D.b hs).comp
    (continuous_siteCoord k).continuousOn fun z hz => hz k

theorem DiskData.partition_pos (S : Finset g.X) (c : EuclidCoords g.X d) :
    0 < diskPartition D.tests.σ D.b (D.pot S c) := by
  have h := (D.cov_le S c 0 0 contDiff_const contDiff_const 0 0 (fun _ => le_rfl)
    (fun _ => le_rfl)
    (fun z _ k => norm_siteGrad_le 0 z k le_rfl fun u => by simp)
    (fun z _ k => norm_siteGrad_le 0 z k le_rfl fun u => by simp)).1
  have h0 : diskPartition D.tests.σ D.b (D.pot S c) ≠ 0 := by
    intro h0
    have h1 := h.measure_univ
    rw [diskLaw, h0, inv_zero, ENNReal.ofReal_zero, zero_smul] at h1
    exact zero_ne_one h1
  exact lt_of_le_of_ne (integral_nonneg fun _ => Real.exp_nonneg _) h0.symm

end SigmaModel.CalPinnedOneSite
