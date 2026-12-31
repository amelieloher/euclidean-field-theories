module

public import SigmaModel.Proofs.Grad.FrameRule.Family
public import SigmaModel.Proofs.Grad.FrameRule.WallFactor
public import SigmaModel.Proofs.Grad.FrameRule.RadialChord
public import SigmaModel.Proofs.Grad.FrameRule.Domination
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# GradNormalizedWallLimit: the wall limit of the masses and of their first jets (P2:L2465-2497,
P2:L3188)

The unnormalized integrals with the smooth walls converge, with their derivatives in the coarse
field, to the integrals with the hard walls.
-/

public section

open MeasureTheory Set Filter Metric SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} {Ft : Config g.X (d+1) → ℝ}

/-! ## The integrands -/

@[expose] def sA (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (u : g.Y → Amb (d+1)) (z : EuclidCoords g.X d)
    (x : g.X) : ℝ :=
  radialChord D.radial (euclidSite z x) (coordA D V e u x)

/-- All factors of the integrand except the site factors. -/
@[expose] def ampA (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (Ft : Config g.X (d+1) → ℝ) (u : g.Y → Amb (d+1))
    (z : EuclidCoords g.X d) : ℝ :=
  baseB D V e Ft u (cutA D z) * Real.exp (-(D.b * quadA D V e u (euclidSite z)))

@[expose] def gA (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (Ft : Config g.X (d+1) → ℝ) (m : ℕ)
    (u : g.Y → Amb (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  ampA D V e Ft u z *
    ∏ x, siteFactor D.tests D.penCut D.wallCut D.b m (sA D V e u z x)

@[expose] def gL (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (Ft : Config g.X (d+1) → ℝ)
    (u : g.Y → Amb (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  ampA D V e Ft u z * ∏ x, siteLimit D.tests D.penCut D.b (sA D V e u z x)

/-! ## The norm of the coordinates -/

@[expose] def sqN (z : EuclidCoords g.X d) : ℝ := ∑ x, ‖euclidSite z x‖^2

theorem sqN_nonneg (z : EuclidCoords g.X d) : 0 ≤ sqN z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_sqN (z : EuclidCoords g.X d) (x : g.X) : ‖euclidSite z x‖^2 ≤ sqN z :=
  Finset.single_le_sum (f := fun x => ‖euclidSite z x‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)

theorem integrable_exp_sqN :
    Integrable (fun z : EuclidCoords g.X d => Real.exp (-sqN z)) := by
  have h := Integrable.fintype_prod (ι := g.X × Fin d) (E := ℝ) (𝕜 := ℝ)
    (μ := fun _ => (volume : Measure ℝ)) (f := fun _ t => Real.exp (-1 * t^2))
    fun _ => integrable_exp_neg_mul_sq one_pos
  refine h.congr (Eventually.of_forall fun z => ?_)
  change ∏ p : g.X × Fin d, Real.exp (-1 * (z p)^2) = Real.exp (-sqN z)
  have hs : sqN z = ∑ p : g.X × Fin d, (z p)^2 := by
    rw [Fintype.sum_prod_type fun p : g.X × Fin d => (z p)^2, sqN]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← Real.exp_sum, hs, ← Finset.sum_neg_distrib]
  simp only [neg_one_mul]

theorem one_add_mul_le_exp {c N : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N) :
    1 + c * N ≤ (1 + 2 * c) * Real.exp (N / 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (N/2)) (by positivity))
  nlinarith [mul_nonneg hc hN]

/-! ## Regularity -/

section Regularity

variable (F : Facts D V e)
include F

omit F in
theorem coordA_apply (u : g.Y → Amb (d+1)) (x : g.X) (i : Fin d) :
    coordA D V e u x i =
      inner ℝ (frameA D V e u x (EuclideanSpace.single i 1)) (centA D u x) := by
  rw [coordA, ← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left,
    map_one, one_mul]

theorem contDiffAt_coordA {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) :
    ContDiffAt ℝ 1 (fun v => coordA D V e v x) u := by
  obtain ⟨s, hS⟩ := F.centres
  refine contDiffAt_euclidean.2 fun i => ?_
  simp only [coordA_apply]
  exact ((contDiffAt_frameA hu x).clm_apply contDiffAt_const).inner ℝ
    (contDiffAt_centA hS F.tau_pos hu.chart x)

omit F in
theorem norm_centA {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) :
    ‖centA D u x‖ = 1 := by
  rw [centA, normalizedExtension, dite_eq_left fun Y => hu.chart.1 Y]
  exact norm_eq_of_mem_sphere _

theorem cap {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) :
    ‖coordA D V e u x‖ ≤ ‖centA D u x - baseA D u x‖ ∧
    (∀ z : Amb d, ‖z‖ ≤ 1/4 → radialChord D.radial z (coordA D V e u x) =
      ‖spinAt (baseA D u x) (frameA D V e u x) z - centA D u x‖^2 / 2) ∧
    (∀ z : Amb d, ‖z‖^2/4 - 1 ≤ radialChord D.radial z (coordA D V e u x)) ∧
    ∀ z : Amb d, D.tests.τ/32 ≤ ‖z‖ →
      2*D.tests.σ^2 ≤ radialChord D.radial z (coordA D V e u x) :=
  cap_facts D.radial (norm_baseA hu x) (norm_centA hu x)
    (frameA_inner F.frame F.tangent hu x) (frameA_tangent hu x) F.sigma_pos
    (by linarith [F.tau_lt]) (hu.close x)

theorem norm_coordA_lt {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) :
    ‖coordA D V e u x‖ < 1 := by
  have h1 := (cap F hu x).1
  have h2 := hu.close x
  linarith [F.sigma_pos, F.tau_lt]

theorem contDiffAt_height {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) :
    ContDiffAt ℝ 1 (fun v => Real.sqrt (1 - ‖coordA D V e v x‖^2)) u := by
  have h : 1 - ‖coordA D V e u x‖^2 ≠ 0 := by
    have := pow_lt_one₀ (norm_nonneg _) (norm_coordA_lt F hu x) two_ne_zero
    linarith
  exact (contDiffAt_const.sub ((contDiffAt_coordA F hu x).norm_sq ℝ)).sqrt h

omit F in
theorem continuous_cutA : Continuous (cutA D : EuclidCoords g.X d → g.X → Amb d) := by
  refine continuous_pi fun x => (continuous_cut D.trunc D.tests.τ).comp ?_
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a => continuous_apply (x, a))

omit F in
theorem continuous_site (x : g.X) :
    Continuous fun z : EuclidCoords g.X d => euclidSite z x :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))

omit F in
theorem continuous_quadA (u : g.Y → Amb (d+1)) :
    Continuous fun z : EuclidCoords g.X d => quadA D V e u (euclidSite z) := by
  refine Continuous.div_const (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => continuous_const.mul ?_) 2
  exact ((frameA D V e u x).continuous.comp (continuous_site x)).inner
    ((frameA D V e u y).continuous.comp (continuous_site y))

omit F in
theorem continuous_sA (u : g.Y → Amb (d+1)) (x : g.X) :
    Continuous fun z : EuclidCoords g.X d => sA D V e u z x := by
  exact (continuous_const.add (continuous_const.mul
    ((continuous_radialG_norm D.radial).comp (continuous_site x)))).sub
    (continuous_const.inner (continuous_site x))

theorem continuous_ampA (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft)
      (ambientChart univ)) {u : g.Y → Amb (d+1)}
    (hg : ∀ ζ ∈ cutRange D, GoodPair D V e u ζ) :
    Continuous fun z => ampA D V e Ft u z := by
  refine Continuous.mul (continuous_iff_continuousAt.2 fun z => ?_)
    (Real.continuous_exp.comp (continuous_const.mul (continuous_quadA u)).neg)
  have h := (contDiffAt_baseB F hFt (hg _ (cutA_mem F.tau_pos z))).continuousAt
  exact ContinuousAt.comp (g := fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) =>
      baseB D V e Ft p.1 p.2) (f := fun z => (u, cutA D z)) h
    (continuousAt_const.prodMk continuous_cutA.continuousAt)

end Regularity

/-! ## Uniform bounds -/

/-- Constants for a closed ball of coarse fields. -/
structure Bounds (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (Ft : Config g.X (d+1) → ℝ) (r M : ℝ) : Prop where
  nonneg : 0 ≤ M
  good : ∀ u ∈ closedBall (coarseA V) r, ∀ ζ ∈ cutRange D, GoodPair D V e u ζ
  base : ∀ u ∈ closedBall (coarseA V) r, ∀ ζ ∈ cutRange D, |baseB D V e Ft u ζ| ≤ M
  base' : ∀ u ∈ closedBall (coarseA V) r, ∀ ζ ∈ cutRange D,
    ‖fderiv ℝ (fun v => baseB D V e Ft v ζ) u‖ ≤ M
  frame' : ∀ u ∈ closedBall (coarseA V) r, ∀ x,
    ‖fderiv ℝ (fun v => frameA D V e v x) u‖ ≤ M
  coord' : ∀ u ∈ closedBall (coarseA V) r, ∀ x,
    ‖fderiv ℝ (fun v => coordA D V e v x) u‖ ≤ M
  height' : ∀ u ∈ closedBall (coarseA V) r, ∀ x,
    ‖fderiv ℝ (fun v => Real.sqrt (1 - ‖coordA D V e v x‖^2)) u‖ ≤ M

private theorem exists_bound {E : Type*} [SeminormedAddCommGroup E] {α : Type*}
    [TopologicalSpace α] {s : Set α} (hs : IsCompact s) {f : α → E}
    (hf : ∀ a ∈ s, ContinuousAt f a) : ∃ C : ℝ, ∀ a ∈ s, ‖f a‖ ≤ C :=
  hs.exists_bound_of_continuousOn fun a ha => (hf a ha).continuousWithinAt

private theorem exists_fderiv_bound {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set P} (hs : IsCompact s) {f : P → E}
    (hf : ∀ a ∈ s, ContDiffAt ℝ 1 f a) : ∃ C : ℝ, ∀ a ∈ s, ‖fderiv ℝ f a‖ ≤ C :=
  exists_bound hs fun a ha => (hf a ha).continuousAt_fderiv one_ne_zero

private theorem exists_partial_bound {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {s : Set (P × Q)} (hs : IsCompact s)
    {f : P → Q → ℝ} (hf : ∀ a ∈ s, ContDiffAt ℝ 1 (fun p : P × Q => f p.1 p.2) a) :
    ∃ C : ℝ, ∀ a ∈ s, |f a.1 a.2| ≤ C ∧ ‖fderiv ℝ (fun v => f v a.2) a.1‖ ≤ C := by
  obtain ⟨C₀, h₀⟩ := exists_bound hs (f := fun p : P × Q => f p.1 p.2)
    fun a ha => (hf a ha).continuousAt
  obtain ⟨C₁, h₁⟩ := exists_fderiv_bound hs hf
  refine ⟨max C₀ C₁, fun a ha => ⟨(h₀ a ha).trans (le_max_left _ _), ?_⟩⟩
  have hd := ((hf a ha).differentiableAt one_ne_zero).hasFDerivAt
  have hin : HasFDerivAt (fun v : P => (v, a.2)) (ContinuousLinearMap.inl ℝ P Q) a.1 :=
    hasFDerivAt_prodMk_left a.1 a.2
  have hc := HasFDerivAt.comp (g := fun p : P × Q => f p.1 p.2)
    (f := fun v : P => (v, a.2)) a.1 hd hin
  have he : fderiv ℝ (fun v => f v a.2) a.1 =
      (fderiv ℝ (fun p : P × Q => f p.1 p.2) a).comp (ContinuousLinearMap.inl ℝ P Q) :=
    hc.fderiv
  rw [he]
  refine le_trans ?_ (le_max_right C₀ C₁)
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (h₁ a ha)) fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hv : ‖ContinuousLinearMap.inl ℝ P Q v‖ = ‖v‖ := by
    simp [ContinuousLinearMap.inl_apply, Prod.norm_def]
  rw [hv]
  exact mul_le_mul_of_nonneg_right (h₁ a ha) (norm_nonneg _)

theorem exists_bounds (F : Facts D V e)
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    (h0 : ∀ ζ ∈ cutRange D, GoodPair D V e (coarseA V) ζ) :
    ∃ r M : ℝ, 0 < r ∧ Bounds D V e Ft r M := by
  have hev : ∀ᶠ u in 𝓝 (coarseA V), ∀ ζ ∈ cutRange D, GoodPair D V e u ζ :=
    isCompact_cutRange.eventually_forall_of_forall_eventually
      (P := fun u ζ => GoodPair D V e u ζ) fun ζ hζ => eventually_goodPair F (h0 ζ hζ)
  obtain ⟨r, hr, hgood⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  have hK : IsCompact (closedBall (coarseA V) r) := isCompact_closedBall _ _
  have hgood' : ∀ u ∈ closedBall (coarseA V) r, ∀ ζ ∈ cutRange D, GoodPair D V e u ζ :=
    fun u hu => hgood hu
  have hne : (cutRange D : Set (g.X → Amb d)).Nonempty :=
    ⟨_, cutA_mem F.tau_pos (0 : EuclidCoords g.X d)⟩
  obtain ⟨ζ₀, hζ₀⟩ := hne
  have hg : ∀ u ∈ closedBall (coarseA V) r, Good D V u :=
    fun u hu => (hgood' u hu ζ₀ hζ₀).good
  obtain ⟨C₁, h₁⟩ := exists_partial_bound (hK.prod (isCompact_cutRange (D := D)))
    (f := baseB D V e Ft) fun a ha => contDiffAt_baseB F hFt (hgood' a.1 ha.1 a.2 ha.2)
  have h₂ : ∀ x, ∃ C : ℝ, ∀ u ∈ closedBall (coarseA V) r,
      ‖fderiv ℝ (fun v => frameA D V e v x) u‖ ≤ C :=
    fun x => exists_fderiv_bound hK fun u hu => contDiffAt_frameA (hg u hu) x
  have h₃ : ∀ x, ∃ C : ℝ, ∀ u ∈ closedBall (coarseA V) r,
      ‖fderiv ℝ (fun v => coordA D V e v x) u‖ ≤ C :=
    fun x => exists_fderiv_bound hK fun u hu => contDiffAt_coordA F (hg u hu) x
  have h₄ : ∀ x, ∃ C : ℝ, ∀ u ∈ closedBall (coarseA V) r,
      ‖fderiv ℝ (fun v => Real.sqrt (1 - ‖coordA D V e v x‖^2)) u‖ ≤ C :=
    fun x => exists_fderiv_bound hK fun u hu => contDiffAt_height F (hg u hu) x
  choose C₂ h₂ using h₂
  choose C₃ h₃ using h₃
  choose C₄ h₄ using h₄
  set M := |C₁| + ∑ x, |C₂ x| + ∑ x, |C₃ x| + ∑ x, |C₄ x| with hM
  have hsum : ∀ (C : g.X → ℝ) (x : g.X), C x ≤ ∑ y, |C y| := fun C x =>
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  have hn : ∀ C : g.X → ℝ, 0 ≤ ∑ y, |C y| := fun C =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1M : C₁ ≤ M := by
    linarith [le_abs_self C₁, hn C₂, hn C₃, hn C₄]
  refine ⟨r, M, hr, ?_, hgood', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [abs_nonneg C₁, hn C₂, hn C₃, hn C₄]
  · exact fun u hu ζ hζ => (h₁ (u, ζ) ⟨hu, hζ⟩).1.trans h1M
  · exact fun u hu ζ hζ => (h₁ (u, ζ) ⟨hu, hζ⟩).2.trans h1M
  · intro u hu x
    linarith [h₂ x u hu, hsum C₂ x, abs_nonneg C₁, hn C₃, hn C₄]
  · intro u hu x
    linarith [h₃ x u hu, hsum C₃ x, abs_nonneg C₁, hn C₂, hn C₄]
  · intro u hu x
    linarith [h₄ x u hu, hsum C₄ x, abs_nonneg C₁, hn C₂, hn C₃]

/-! ## The derivatives of the pieces -/

private theorem differentiableAt_base (F : Facts D V e)
    (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    {u : g.Y → Amb (d+1)} {ζ : g.X → Amb d} (h : GoodPair D V e u ζ) :
    DifferentiableAt ℝ (fun v => baseB D V e Ft v ζ) u :=
  DifferentiableAt.comp (g := fun p : (g.Y → Amb (d+1)) × (g.X → Amb d) =>
      baseB D V e Ft p.1 p.2) (f := fun v => (v, ζ)) u
    ((contDiffAt_baseB F hFt h).differentiableAt one_ne_zero)
    (differentiableAt_id.prodMk (differentiableAt_const ζ))

/-- The total size of the quadratic form. -/
@[expose] def kap (D : ConditionalData g d) : ℝ :=
  ∑ x, ∑ y, |g.A D.φ D.incoming.K x y|

theorem kap_nonneg : 0 ≤ kap D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

section Pieces

variable (F : Facts D V e) {r M : ℝ} (B : Bounds D V e Ft r M)
  {u : g.Y → Amb (d+1)} (hu : u ∈ closedBall (coarseA V) r)
include F B hu

theorem good_of_mem : Good D V u := by
  have h := cutA_mem (D := D) F.tau_pos (0 : EuclidCoords g.X d)
  exact (B.good u hu _ h).good

theorem quad_bound (z : EuclidCoords g.X d) :
    |quadA D V e u (euclidSite z)| ≤ kap D * sqN z ∧
      DifferentiableAt ℝ (fun v => quadA D V e v (euclidSite z)) u ∧
      ‖fderiv ℝ (fun v => quadA D V e v (euclidSite z)) u‖ ≤ 2 * kap D * M * sqN z := by
  have hg := good_of_mem F B hu
  have hN := sqN_nonneg z
  have hk : 0 ≤ kap D := kap_nonneg
  have hn : ∀ x y : g.X, ‖euclidSite z x‖ * ‖euclidSite z y‖ ≤ sqN z := by
    intro x y
    nlinarith [sq_le_sqN z x, sq_le_sqN z y,
      sq_nonneg (‖euclidSite z x‖ - ‖euclidSite z y‖)]
  have hf : ∀ x, ‖frameA D V e u x (euclidSite z x)‖ = ‖euclidSite z x‖ :=
    fun x => norm_frameA F.frame F.tangent hg x _
  set f' : g.X → (g.Y → Amb (d+1)) →L[ℝ] Amb (d+1) := fun x =>
    (fderiv ℝ (fun v => frameA D V e v x) u).flip (euclidSite z x) with hf'
  have hfd : ∀ x, HasFDerivAt (fun v => frameA D V e v x (euclidSite z x)) (f' x) u := by
    intro x
    have h := ((contDiffAt_frameA (e := e) hg x).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := h.clm_apply (hasFDerivAt_const (euclidSite z x) u)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h2
  have hf'n : ∀ x h, ‖f' x h‖ ≤ M * ‖h‖ * ‖euclidSite z x‖ := by
    intro x h
    change ‖fderiv ℝ (fun v => frameA D V e v x) u h (euclidSite z x)‖ ≤ _
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (B.frame' u hu x) (norm_nonneg _))
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun y _ =>
      ((hfd x).inner ℝ (hfd y)).const_mul (g.A D.φ D.incoming.K x y))
  have hd2 := hd.mul_const (2 : ℝ)⁻¹
  have heq : (fun v => quadA D V e v (euclidSite z)) = fun v =>
      (∑ x, ∑ y, g.A D.φ D.incoming.K x y *
        inner ℝ (frameA D V e v x (euclidSite z x)) (frameA D V e v y (euclidSite z y))) *
        (2 : ℝ)⁻¹ := by
    funext v
    rw [quadA, ConditionalData.quad, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [quadA, ConditionalData.quad, abs_div, abs_two]
    have h1 : |∑ x, ∑ y, g.A D.φ D.incoming.K x y *
        inner ℝ (frameA D V e u x (euclidSite z x)) (frameA D V e u y (euclidSite z y))| ≤
        kap D * sqN z := by
      rw [kap, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hf, hf]
      exact hn x y
    have h2 := mul_nonneg hk hN
    linarith
  · rw [heq]
    exact hd2.differentiableAt
  · rw [heq, hd2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hk) B.nonneg) hN) fun h => ?_
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have h1 : |∑ x, ∑ y, g.A D.φ D.incoming.K x y *
        (inner ℝ (frameA D V e u x (euclidSite z x)) (f' y h) +
          inner ℝ (f' x h) (frameA D V e u y (euclidSite z y)))| ≤
        kap D * (2 * M * ‖h‖ * sqN z) := by
      rw [kap, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hMh : 0 ≤ M * ‖h‖ := mul_nonneg B.nonneg (norm_nonneg _)
      have a1 : |inner ℝ (frameA D V e u x (euclidSite z x)) (f' y h)| ≤ M * ‖h‖ * sqN z := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hf]
        refine (mul_le_mul_of_nonneg_left (hf'n y h) (norm_nonneg _)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hn x y) hMh
      have a2 : |inner ℝ (f' x h) (frameA D V e u y (euclidSite z y))| ≤ M * ‖h‖ * sqN z := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hf]
        refine (mul_le_mul_of_nonneg_right (hf'n x h) (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hn x y) hMh
      refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans_eq ?_)
      ring
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    have := mul_nonneg (mul_nonneg (mul_nonneg hk B.nonneg) hN) (norm_nonneg h)
    nlinarith

theorem amp_bound (hFt : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension Ft) (ambientChart univ))
    (hb : 0 ≤ D.b) (z : EuclidCoords g.X d) :
    DifferentiableAt ℝ (fun v => ampA D V e Ft v z) u ∧
      |ampA D V e Ft u z| ≤
        M * (1 + D.b * (2 * kap D * M) * sqN z) * Real.exp (D.b * (kap D * sqN z)) ∧
      ‖fderiv ℝ (fun v => ampA D V e Ft v z) u‖ ≤
        M * (1 + D.b * (2 * kap D * M) * sqN z) * Real.exp (D.b * (kap D * sqN z)) +
          M * Real.exp (D.b * (kap D * sqN z)) := by
  obtain ⟨hq, hqd, hqf⟩ := quad_bound F B hu z
  have hζ := cutA_mem (D := D) F.tau_pos z
  set ζ := cutA D z with hζdef
  set N := sqN z
  have hN : 0 ≤ N := sqN_nonneg z
  have hk : 0 ≤ kap D := kap_nonneg
  have hM := B.nonneg
  have hbase : DifferentiableAt ℝ (fun v => baseB D V e Ft v ζ) u :=
    differentiableAt_base F hFt (B.good u hu ζ hζ)
  have hexp : HasFDerivAt (fun v => Real.exp (-(D.b * quadA D V e v (euclidSite z))))
      (Real.exp (-(D.b * quadA D V e u (euclidSite z))) •
        -(D.b • fderiv ℝ (fun v => quadA D V e v (euclidSite z)) u)) u :=
    (hqd.hasFDerivAt.const_mul D.b).neg.exp
  have hA : HasFDerivAt (fun v => ampA D V e Ft v z)
      (baseB D V e Ft u ζ • (Real.exp (-(D.b * quadA D V e u (euclidSite z))) •
          -(D.b • fderiv ℝ (fun v => quadA D V e v (euclidSite z)) u)) +
        Real.exp (-(D.b * quadA D V e u (euclidSite z))) •
          fderiv ℝ (fun v => baseB D V e Ft v ζ) u) u :=
    hbase.hasFDerivAt.mul hexp
  have hE : Real.exp (-(D.b * quadA D V e u (euclidSite z))) ≤
      Real.exp (D.b * (kap D * N)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (abs_le.1 hq).1 hb
    linarith
  have hE0 := Real.exp_pos (-(D.b * quadA D V e u (euclidSite z)))
  have hbu := B.base u hu ζ hζ
  have hP : 0 ≤ D.b * (2 * kap D * M) * N :=
    mul_nonneg (mul_nonneg hb (mul_nonneg (mul_nonneg zero_le_two hk) hM)) hN
  refine ⟨hA.differentiableAt, ?_, ?_⟩
  · change |baseB D V e Ft u ζ * Real.exp (-(D.b * quadA D V e u (euclidSite z)))| ≤ _
    rw [abs_mul, abs_of_pos hE0]
    refine mul_le_mul (hbu.trans ?_) hE hE0.le (mul_nonneg hM (by linarith))
    exact le_mul_of_one_le_right hM (by linarith)
  · rw [hA.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hE0, abs_of_nonneg hb]
      have h1 : D.b * ‖fderiv ℝ (fun v => quadA D V e v (euclidSite z)) u‖ ≤
          1 + D.b * (2 * kap D * M) * N := by
        have := mul_le_mul_of_nonneg_left hqf hb
        nlinarith
      refine (mul_le_mul hbu (mul_le_mul hE h1 (mul_nonneg hb (norm_nonneg _))
        (Real.exp_pos _).le) (mul_nonneg hE0.le (mul_nonneg hb (norm_nonneg _))) hM).trans_eq ?_
      ring
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hE0, mul_comm]
      exact mul_le_mul (B.base' u hu ζ hζ) hE hE0.le hM

theorem sA_bound (x : g.X) (z : EuclidCoords g.X d) :
    DifferentiableAt ℝ (fun v => sA D V e v z x) u ∧
      ‖euclidSite z x‖^2/4 - 1 ≤ sA D V e u z x ∧
      ‖fderiv ℝ (fun v => sA D V e v z x) u‖ ≤ 2 * M * (1 + sqN z) := by
  have hg := good_of_mem F B hu
  have hN := sqN_nonneg z
  have hM := B.nonneg
  have ha := ((contDiffAt_height F hg x).differentiableAt one_ne_zero).hasFDerivAt
  have hv := ((contDiffAt_coordA F hg x).differentiableAt one_ne_zero).hasFDerivAt
  set w := euclidSite z x with hw
  set G := radialG D.radial ‖w‖ with hG
  have h : HasFDerivAt (fun v => sA D V e v z x)
      (-fderiv ℝ (fun v => Real.sqrt (1 - ‖coordA D V e v x‖^2)) u +
        G • fderiv ℝ (fun v => Real.sqrt (1 - ‖coordA D V e v x‖^2)) u -
        (innerSL ℝ w).comp (fderiv ℝ (fun v => coordA D V e v x) u)) u := by
    have h := (((hasFDerivAt_const (1 : ℝ) u).sub ha).add (ha.mul_const G)).sub
      (hv.inner ℝ (hasFDerivAt_const w u))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
    simp only [sub_apply, add_apply, zero_apply, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      smul_eq_mul, inner_zero_right, zero_add, zero_sub, innerSL_apply_apply, real_inner_comm w]
  have hGb := radialG_square_bounds D.radial (norm_nonneg w)
  have hwN : ‖w‖^2 ≤ sqN z := sq_le_sqN z x
  have hw1 : ‖w‖ ≤ 1 + sqN z := by nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w]
  refine ⟨?_, ?_, ?_⟩
  · exact h.differentiableAt
  · exact (cap F hg x).2.2.1 w
  · rw [h.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg zero_le_two hM) (by linarith)) fun k => ?_
    simp only [sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, innerSL_apply_apply]
    set a' := fderiv ℝ (fun v => Real.sqrt (1 - ‖coordA D V e v x‖^2)) u with ha'
    set v' := fderiv ℝ (fun v => coordA D V e v x) u with hv'
    have h1 : ‖a' k‖ ≤ M * ‖k‖ := (a'.le_opNorm k).trans
      (mul_le_mul_of_nonneg_right (B.height' u hu x) (norm_nonneg _))
    have h2 : ‖v' k‖ ≤ M * ‖k‖ := (v'.le_opNorm k).trans
      (mul_le_mul_of_nonneg_right (B.coord' u hu x) (norm_nonneg _))
    have h3 : |-(a' k) + G * a' k| ≤ (1 + sqN z) * (M * ‖k‖) := by
      have hG1 : |G - 1| ≤ 1 + sqN z := by
        rw [abs_le]
        constructor
        · nlinarith [hGb.1, sq_nonneg ‖w‖]
        · linarith [hGb.2]
      rw [show -(a' k) + G * a' k = (G - 1) * a' k by ring, abs_mul]
      exact mul_le_mul hG1 (by rwa [← Real.norm_eq_abs]) (abs_nonneg _) (by linarith)
    have h4 : |inner ℝ w (v' k)| ≤ (1 + sqN z) * (M * ‖k‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hw1 h2 (norm_nonneg _) (by linarith))
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ((add_le_add h3 h4).trans_eq ?_)
    ring

end Pieces

end

end SigmaModel.GradNormalizedWallLimit
