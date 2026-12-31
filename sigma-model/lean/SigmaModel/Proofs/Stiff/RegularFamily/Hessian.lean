module

public import SigmaModel.Proofs.Stiff.RegularFamily.Untruncated
public import SigmaModel.Proofs.Stiff.Convexity.Derivatives

/-! # Uniform spatial Hessian bounds for RegularFamily (P2:L2479, P2:L2635). -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity

namespace SigmaModel.RegularFamily

noncomputable section

/-- Second derivatives on a spatial slice are bounded by the joint second derivative. -/
theorem slice_second_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : A × B → ℝ} {a : A} {b : B}
    (hF : ContDiffAt ℝ 2 F (a,b)) :
    ‖iteratedFDeriv ℝ 2 (fun w => F (a,w)) b‖ ≤ ‖iteratedFDeriv ℝ 2 F (a,b)‖ := by
  let L : B →L[ℝ] A × B := (0 : B →L[ℝ] A).prod (ContinuousLinearMap.id ℝ B)
  have ha (u : B) : (a, (0 : B)) + L u = (a,u) := by simp [L]
  have he := fderiv2_comp_affine L (a, (0 : B)) (x := b) (f := F) (by rwa [ha])
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  rw [iteratedFDeriv_two_apply]
  simp only [ha] at he
  rw [he]
  have h := (iteratedFDeriv ℝ 2 F (a,b)).le_opNorm (fun i => L (v i))
  rw [iteratedFDeriv_two_apply] at h
  simpa [L, Prod.norm_def] using h

private theorem radial_second_norm {d : ℕ} (χ : PassProfile (1/4) (1/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Amb d,
      ‖fderiv ℝ (fderiv ℝ (radialNorm χ : Amb d → ℝ)) z‖ ≤ C := by
  obtain ⟨C, hC, hB⟩ := radialNorm_hess_le (E := Amb d) χ
  have h2 : ContDiff ℝ 2 (radialNorm χ : Amb d → ℝ) := (radialNorm_contDiff χ).of_le (by simp)
  refine ⟨C, hC, fun z => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  simpa only [Real.norm_eq_abs, mul_assoc] using form_bound
    (fderiv ℝ (fderiv ℝ (radialNorm χ : Amb d → ℝ)) z)
    (fderiv2_symm h2 z) (fderiv2_nonneg_of_convex (radialNorm_convex χ) h2 z)
    hC (hB z) v w

private theorem chord_grows {d : ℕ} (χ : PassProfile (1/4) (1/2))
    {v z : Amb d} (hv : ‖v‖ ≤ 1/4) {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hz : 4 * s₁ + 2 < ‖z‖) : s₁ < chordFun χ v z := by
  set a := Real.sqrt (1 - ‖v‖^2) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖v‖])
  have ha3 : 3/4 ≤ a := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg v])
  have h1 : ‖z‖ ^ 2 / 2 ≤ radialNorm χ z := half_sq_le_radialSmooth χ (norm_nonneg _)
  have h2 : inner ℝ v z ≤ ‖z‖ / 4 :=
    (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg z])
  have h3 : 3/4 * (‖z‖ ^ 2 / 2) ≤ a * radialNorm χ z :=
    mul_le_mul ha3 h1 (by positivity) ha0
  have h4 : s₁ < ‖z‖ ^ 2 / 4 - ‖z‖ / 4 := by
    have : (4 * s₁ + 2) * (4 * s₁ + 1) < ‖z‖ * (‖z‖ - 1) :=
      mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  simp only [chordFun, ← ha]
  nlinarith [sq_nonneg ‖z‖]

private theorem site_second_far {d : ℕ} (χ : PassProfile (1/4) (1/2))
    {k : ℝ → ℝ} {s₀ s₁ : ℝ} (hk : Density k s₀ s₁) {v z : Amb d}
    (hz : s₁ < chordFun χ v z) :
    fderiv ℝ (fderiv ℝ (siteFun χ k v)) z =
      (prim k s₁ * Real.sqrt (1 - ‖v‖^2)) • fderiv ℝ (fderiv ℝ (radialNorm χ)) z := by
  let α := prim k s₁
  let a := Real.sqrt (1 - ‖v‖^2)
  let β := prim (fun t => t * k t) s₁
  have hG : ContDiff ℝ 2 (radialNorm χ : Amb d → ℝ) := (radialNorm_contDiff χ).of_le (by simp)
  have he : siteFun χ k v =ᶠ[nhds z] fun y =>
      (α * a) * radialNorm χ y + (-(α • innerSL ℝ v)) y + (α * (1 - a) - β) := by
    filter_upwards [(chordFun_contDiff χ v).continuous.continuousAt.eventually_const_lt hz]
      with y hy
    rw [siteFun, hk.twice_high hy.le, chordFun]
    simp only [_root_.neg_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      smul_eq_mul, α, a, β]
    ring
  have he' : fderiv ℝ (siteFun χ k v) =ᶠ[nhds z] fun y =>
      (α * a) • fderiv ℝ (radialNorm χ) y + (-(α • innerSL ℝ v)) := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
    exact ((((hG.differentiable (by simp) y).hasFDerivAt.const_mul (α * a)).add
      (-(α • innerSL ℝ v)).hasFDerivAt).add_const _).fderiv
  rw [he'.fderiv_eq, fderiv_add_const]
  exact fderiv_fun_const_smul
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z) _

private theorem site_joint_smooth {d : ℕ} (χ : PassProfile (1/4) (1/2))
    {k : ℝ → ℝ} {s₀ s₁ : ℝ} (hk : Density k s₀ s₁) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Amb d × Amb d => siteFun χ k p.1 p.2)
      (Metric.ball 0 1 ×ˢ univ) := by
  have ha : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Amb d × Amb d => Real.sqrt (1 - ‖p.1‖^2)) (Metric.ball 0 1 ×ˢ univ) := by
    apply (contDiffOn_const.sub (contDiff_fst.norm_sq ℝ).contDiffOn).sqrt
    intro p hp
    have h : ‖p.1‖ < 1 := by simpa using hp.1
    nlinarith [norm_nonneg p.1]
  have hs := ((contDiffOn_const (c := (1 : ℝ))).sub ha |>.add (ha.mul
    ((radialNorm_contDiff χ).comp contDiff_snd).contDiffOn)).sub
      ((contDiff_fst.inner ℝ contDiff_snd).contDiffOn)
  exact (contDiff_twicePrim hk.smooth).comp_contDiffOn hs

/-- The smoothed site profile has bounded spatial Hessian, uniformly for small moving centres. -/
theorem site_second_bound {d : ℕ} (χ : PassProfile (1/4) (1/2))
    {k : ℝ → ℝ} {s₀ s₁ : ℝ} (hk : Density k s₀ s₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Amb d), ‖v‖ ≤ 1/4 → ∀ z,
      ‖iteratedFDeriv ℝ 2 (siteFun χ k v) z‖ ≤ C := by
  let R := 4*s₁ + 2
  let B := Metric.closedBall (0 : Amb d) (1/4) ×ˢ Metric.closedBall (0 : Amb d) R
  let F := fun p : Amb d × Amb d => siteFun χ k p.1 p.2
  have hB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF := site_joint_smooth (d := d) χ hk
  have hAt (p : Amb d × Amb d) (hp : ‖p.1‖ ≤ 1/4) : ContDiffAt ℝ (⊤ : ℕ∞) F p :=
    hF.contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa using hp.trans_lt (by norm_num : (1/4 : ℝ) < 1), trivial⟩)
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 2 F) fun p hp =>
      ((hAt p (by simpa using hp.1)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨M, hM, hrad⟩ := radial_second_norm (d := d) χ
  refine ⟨max (max C 0) (prim k s₁ * M), (le_max_right C 0).trans (le_max_left _ _),
    fun v hv z => ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · have hp : (v,z) ∈ B := ⟨by simpa using hv, by simpa using hz⟩
    exact (slice_second_le ((hAt (v,z) hv).of_le (by simp))).trans
      ((hC (v,z) hp).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · have hz' := chord_grows χ hv (hk.pos.trans_le hk.le) (lt_of_not_ge hz)
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, site_second_far χ hk hz', norm_smul,
      Real.norm_of_nonneg (mul_nonneg (hk.prim_nonneg _) (Real.sqrt_nonneg _))]
    have ha := Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg ‖v‖))
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left ha (hk.prim_nonneg s₁))
      (hrad z) (norm_nonneg _) (hk.prim_nonneg _)

variable {g : Grid} {d : ℕ}

local notation "Z" => EuclidCoords g.X d

private def profileSum (χ : PassProfile (1/4) (1/2)) (k : ℝ → ℝ) (v : g.X → Amb d)
    (z : Z) : ℝ :=
  ∑ x, siteFun χ k (v x) (siteL x z)

private theorem profileSum_smooth (χ : PassProfile (1/4) (1/2))
    {k : ℝ → ℝ} {s₀ s₁ : ℝ} (hk : Density k s₀ s₁) (v : g.X → Amb d) :
    ContDiff ℝ (⊤ : ℕ∞) (profileSum χ k v : Z → ℝ) :=
  ContDiff.sum fun x _ => (siteFun_contDiff χ hk (v x)).comp (siteL x).contDiff

private theorem profileSum_second (χ : PassProfile (1/4) (1/2))
    {k : ℝ → ℝ} {s₀ s₁ : ℝ} (hk : Density k s₀ s₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : g.X → Amb d), (∀ x, ‖v x‖ ≤ 1/4) → ∀ z : Z,
      ‖iteratedFDeriv ℝ 2 (profileSum χ k v) z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := site_second_bound (d := d) χ hk
  refine ⟨∑ x : g.X, C * ‖siteL (d := d) x‖ ^ 2, Finset.sum_nonneg fun x _ => by positivity,
    fun v hv z => ?_⟩
  have hs (x : g.X) : ContDiff ℝ 2 (siteFun χ k (v x)) :=
    (siteFun_contDiff χ hk (v x)).of_le (by simp)
  unfold profileSum
  have hs' (x : g.X) : ContDiffAt ℝ 2 (fun w : Z => siteFun χ k (v x) (siteL x w)) z :=
    ((hs x).comp (siteL x).contDiff).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply fun x _ => hs' x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  change ‖iteratedFDeriv ℝ 2 (siteFun χ k (v x) ∘ siteL x) z‖ ≤ _
  rw [(siteL x).iteratedFDeriv_comp_right (hs x) z (by norm_num)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (h (v x) (hv x) (siteL x z)) (by positivity)

namespace LocalChart

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} (S : LocalChart D V)

theorem sites_hess {E : Frame d g.X} {m : ℕ} {l₀ l₁ l₂ l₃ : ℝ}
    (hpen : Density (penDensity D.tests D.penCut) l₀ l₁)
    (hwall : Density (wallDensity D.tests D.wallCut m) l₂ l₃)
    (hv : ∀ t ∈ S.U, ∀ x, ‖centre (D := D) (V := V) E x t‖ ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S.U, ∀ z : Z,
      ‖iteratedFDeriv ℝ 2 (familySites D V E m t) z‖ ≤ C := by
  obtain ⟨Cp, hp, hp'⟩ := profileSum_second (g := g) (d := d) D.radial hpen
  obtain ⟨Cw, hw, hw'⟩ := profileSum_second (g := g) (d := d) D.radial hwall
  refine ⟨Cp + |D.b⁻¹| * Cw, by positivity, fun t ht z => ?_⟩
  let v := fun x : g.X => centre (D := D) (V := V) E x t
  let f := profileSum D.radial (penDensity D.tests D.penCut) v
  let j := profileSum D.radial (wallDensity D.tests D.wallCut m) v
  have he : familySites D V E m t = fun z => f z + D.b⁻¹ • j z := by
    funext w
    simp only [familySites, f, j, profileSum, Finset.sum_add_distrib, smul_eq_mul,
      div_eq_inv_mul, Finset.mul_sum, penExtension_eq, wallApprox_eq, radialChord_eq,
      siteFun, siteL_apply, v, centre]
  have hf : ContDiff ℝ 2 f := (profileSum_smooth D.radial hpen v).of_le (by simp)
  have hwj : ContDiff ℝ 2 j := (profileSum_smooth D.radial hwall v).of_le (by simp)
  rw [he, fun_iteratedFDeriv_add_apply hf.contDiffAt (hwj.const_smul _).contDiffAt,
    iteratedFDeriv_const_smul_apply' hwj.contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add (hp' v (hv t ht) z) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hw' v (hv t ht) z) (abs_nonneg _)

end LocalChart

end
end SigmaModel.RegularFamily


