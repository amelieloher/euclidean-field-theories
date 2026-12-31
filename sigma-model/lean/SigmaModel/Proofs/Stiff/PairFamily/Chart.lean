module

public import SigmaModel.Proofs.Stiff.PairFamily.Sites
public import SigmaModel.Proofs.Stiff.RegularFamily.Family
public import SigmaModel.Proofs.Stiff.Interpolation.Forms
public import SigmaModel.Proofs.Stiff.Interpolation.Profiles
public import SigmaModel.Statements.Stiff.Locality

/-!
# PairFamily: the chart of the two fields
The interpolated family of P2:L2538–2546, L2679–2682 in parameters near the interval, split into
a part which reads truncated coordinates only, two moving precision forms and the site terms.
-/

public section

namespace SigmaModel.PairFamily

open Set Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalInterpolation
open SigmaModel.RegularFamily
open scoped Topology

variable {g : Grid} {d : ℕ}

local notation "P" => (PairLabel g d → ℝ)
local notation "Z" => EuclidCoords g.X d

/-! ### The penalty and the wall as one profile -/

/-- The sum of the site profiles of one wall index, or zero. -/
theorem total_profile (D : ConditionalData g d) (hD : D.tests.Valid) (hb : 0 < D.b)
    (N : Option ℕ) :
    ∃ η : ℝ → ℝ, ∃ c S : ℝ, Hump η c S ∧ (N = none → ∀ s, ramp η s = 0) ∧
      ∀ m, N = some m → ∀ s, ramp η s =
        penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b := by
  cases N with
  | none =>
    refine ⟨fun _ => 0, 1, 1, ⟨contDiff_const, fun _ => le_rfl, one_pos, fun _ _ => rfl,
      fun _ _ => rfl⟩, fun _ s => by simp [ramp], fun m h => by simp at h⟩
  | some m =>
    obtain ⟨ηp, cp, Sp, hp, hpen⟩ := penalty_hump hD D.penCut
    have hw := wall_hump hD D.wallCut m
    refine ⟨fun r => ηp r + wallSecond D.tests D.wallCut m r / D.b,
      min cp (D.tests.σ^2/2), max Sp (2 * D.tests.σ^2),
      ⟨hp.smooth.add (hw.smooth.div_const _),
        fun r => add_nonneg (hp.nonneg r) (div_nonneg (hw.nonneg r) hb.le),
        lt_min hp.pos hw.pos, fun r hr => ?_, fun r hr => ?_⟩,
      fun h => by simp at h, fun k hk s => ?_⟩
    · rw [hp.low r (hr.trans_le (min_le_left _ _)),
        hw.low r (hr.trans_le (min_le_right _ _)), zero_div, add_zero]
    · rw [hp.high r ((le_max_left _ _).trans_lt hr),
        hw.high r ((le_max_right _ _).trans_lt hr), zero_div, add_zero]
    · cases hk
      rw [hpen, wallApprox_eq_ramp]
      have h1 : IntervalIntegrable (fun r => (s - r) * ηp r) MeasureTheory.volume 0 s :=
        ((continuous_const.sub continuous_id).mul hp.smooth.continuous).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun r => (s - r) * wallSecond D.tests D.wallCut m r / D.b)
          MeasureTheory.volume 0 s :=
        (((continuous_const.sub continuous_id).mul hw.smooth.continuous).div_const
          _).intervalIntegrable _ _
      unfold ramp
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun r _ => ?_
      ring

/-! ### Parameters -/

/-- The coordinates of one of the two fields with the common increment. -/
@[expose] def coarsePar (V : Config g.Y (d+1)) (θ : P) : g.Y × Fin (d+1) → ℝ :=
  fun c => fieldCoord V c + θ (some c)

/-- Reading the increment. -/
@[expose] noncomputable def incrL (g : Grid) (d : ℕ) :
    (PairLabel g d → ℝ) →L[ℝ] (g.Y × Fin (d+1) → ℝ) :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (some c)

theorem coarsePar_eq (V : Config g.Y (d+1)) :
    (coarsePar V : P → g.Y × Fin (d+1) → ℝ) = fun θ => fieldCoord V + incrL g d θ := rfl

theorem coarsePar_smooth (V : Config g.Y (d+1)) :
    ContDiff ℝ (⊤ : ℕ∞) (coarsePar V : P → g.Y × Fin (d+1) → ℝ) := by
  rw [coarsePar_eq]
  exact contDiff_const.add (incrL g d).contDiff

theorem coarsePar_dist (V : Config g.Y (d+1)) (s t : P) :
    dist (coarsePar V s) (coarsePar V t) ≤ dist s t := by
  rw [dist_pi_le_iff dist_nonneg]
  intro c
  simp only [coarsePar, dist_add_left]
  exact dist_le_pi_dist s t (some c)

theorem coordField_coarsePar (V : Config g.Y (d+1)) (θ : P) :
    coordField (coarsePar V θ) = shiftedField V θ := rfl

/-- The interpolated centre coordinates. -/
@[expose] noncomputable def pairCentre (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (θ : P) (x : g.X) : Amb d :=
  (1 - θ none) • LocalChart.centre (D := D) (V := V₀) E₀ x (coarsePar V₀ θ) +
    θ none • LocalChart.centre (D := D) (V := V₁) E₁ x (coarsePar V₁ θ)

variable {D : ConditionalData g d} {V₀ V₁ : Config g.Y (d+1)} {E₀ E₁ : Frame d g.X}

/-- The parameters at which the pieces of the potential are smooth. -/
@[expose] def pairSet (S₀ : LocalChart D V₀) (S₁ : LocalChart D V₁) (E₀ E₁ : Frame d g.X) :
    Set (PairLabel g d → ℝ) :=
  {θ | coarsePar V₀ θ ∈ S₀.U ∧ coarsePar V₁ θ ∈ S₁.U ∧
    ∀ x, ‖pairCentre D V₀ V₁ E₀ E₁ θ x‖ < 1/8}

variable {S₀ : LocalChart D V₀} {S₁ : LocalChart D V₁}

/-- The terms which read truncated coordinates only. -/
@[expose] noncomputable def pairCore (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (N : Option ℕ) (θ : P) (z : Z) : ℝ :=
  (1 - θ none) * core D V₀ E₀ N (coarsePar V₀ θ) (cutField D z) +
    θ none * core D V₁ E₁ N (coarsePar V₁ θ) (cutField D z)

/-- The interpolated precision forms. -/
@[expose] noncomputable def pairQuad (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (θ : P) (z : Z) : ℝ :=
  (1 - θ none) * familyQuad D V₀ E₀ (coarsePar V₀ θ) z +
    θ none * familyQuad D V₁ E₁ (coarsePar V₁ θ) z

theorem centre_smooth_comp (H₀ : FamilyInput S₀ E₀) (H₁ : FamilyInput S₁ E₁) (x : g.X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => pairCentre D V₀ V₁ E₀ E₁ θ x)
      {θ | coarsePar V₀ θ ∈ S₀.U ∧ coarsePar V₁ θ ∈ S₁.U} := by
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ : P => θ none)
      {θ | coarsePar V₀ θ ∈ S₀.U ∧ coarsePar V₁ θ ∈ S₁.U} :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairLabel g d => ℝ) none).contDiff.contDiffOn
  have h0 := (H₀.centres x).comp (coarsePar_smooth V₀).contDiffOn
    (s := {θ | coarsePar V₀ θ ∈ S₀.U ∧ coarsePar V₁ θ ∈ S₁.U}) fun _ h => h.1
  have h1 := (H₁.centres x).comp (coarsePar_smooth V₁).contDiffOn
    (s := {θ | coarsePar V₀ θ ∈ S₀.U ∧ coarsePar V₁ θ ∈ S₁.U}) fun _ h => h.2
  exact ((contDiffOn_const.sub ht).smul h0).add (ht.smul h1)

theorem pairSet_open (H₀ : FamilyInput S₀ E₀) (H₁ : FamilyInput S₁ E₁) :
    IsOpen (pairSet S₀ S₁ E₀ E₁) := by
  set B : Set P := {θ | coarsePar V₀ θ ∈ S₀.U ∧ coarsePar V₁ θ ∈ S₁.U} with hB
  have hBo : IsOpen B := (S₀.isOpen.preimage (coarsePar_smooth V₀).continuous).inter
    (S₁.isOpen.preimage (coarsePar_smooth V₁).continuous)
  have he : pairSet S₀ S₁ E₀ E₁ =
      ⋂ x : g.X, B ∩ (fun θ => pairCentre D V₀ V₁ E₀ E₁ θ x) ⁻¹' Metric.ball 0 (1/8) := by
    ext θ
    simp only [pairSet, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage,
      mem_ball_zero_iff, hB]
    exact ⟨fun h x => ⟨⟨h.1, h.2.1⟩, h.2.2 x⟩,
      fun h => ⟨(h 0).1.1, (h 0).1.2, fun x => (h x).2⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun x =>
    (centre_smooth_comp H₀ H₁ x).continuousOn.isOpen_inter_preimage hBo Metric.isOpen_ball

/-! ### The decomposition -/

private theorem core_wall (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (m : ℕ) (t : g.Y × Fin (d+1) → ℝ) (z : Z) :
    core D V E (some m) t (cutField D z) + familyQuad D V E t z =
      D.W (read V t) (D.localFrame V E (read V t)) z -
        Real.log (normalizedExtension (fun q => D.Z (q, read V t))
          (D.q (read V t) (D.localFrame V E (read V t)) z)) / D.b := by
  have e : (fun x => spinAt (D.pred (read V t) x) (D.localFrame V E (read V t) x)
      (cutField D z x)) = D.q (read V t) (D.localFrame V E (read V t)) z := rfl
  unfold core familyQuad
  simp only [Option.isSome_some, ↓reduceIte, e]
  unfold ConditionalData.W cutField
  ring

/-- On the chart the family is the sum of the three pieces. -/
theorem pair_split (S₀ : LocalChart D V₀) (S₁ : LocalChart D V₁) {N : Option ℕ} {η : ℝ → ℝ}
    (h0 : N = none → ∀ s, ramp η s = 0)
    (h1 : ∀ m, N = some m → ∀ s, ramp η s =
      penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b)
    {θ : P} (hθ₀ : coarsePar V₀ θ ∈ S₀.U) (hθ₁ : coarsePar V₁ θ ∈ S₁.U) (z : Z) :
    D.pairFamily V₀ V₁ E₀ E₁ N θ z = pairCore D V₀ V₁ E₀ E₁ N θ z +
      pairQuad D V₀ V₁ E₀ E₁ θ z +
        siteSum D.radial η (pairCentre D V₀ V₁ E₀ E₁ θ) z := by
  have hn₀ := S₀.nonzero hθ₀
  have hn₁ := S₁.nonzero hθ₁
  have hr₀ : (fun Y => unitSpin (coordField (coarsePar V₀ θ) Y) (hn₀ Y)) =
      RegularFamily.read V₀ (coarsePar V₀ θ) := by
    unfold RegularFamily.read
    rw [dite_eq_left hn₀]
  have hr₁ : (fun Y => unitSpin (coordField (coarsePar V₁ θ) Y) (hn₁ Y)) =
      RegularFamily.read V₁ (coarsePar V₁ θ) := by
    unfold RegularFamily.read
    rw [dite_eq_left hn₁]
  have he : D.pairFamily V₀ V₁ E₀ E₁ N θ z =
      D.interpolate (read V₀ (coarsePar V₀ θ)) (read V₁ (coarsePar V₁ θ))
        (D.localFrame V₀ E₀ (read V₀ (coarsePar V₀ θ)))
        (D.localFrame V₁ E₁ (read V₁ (coarsePar V₁ θ))) N (θ none) z := by
    unfold ConditionalData.pairFamily
    rw [← coordField_coarsePar, ← coordField_coarsePar, normalizedExtension, dite_eq_left hn₀,
      normalizedExtension, dite_eq_left hn₁, hr₀, hr₁]
  rw [he]
  cases N with
  | none =>
    have hsite : siteSum D.radial η (pairCentre D V₀ V₁ E₀ E₁ θ) z = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      exact h0 rfl _
    have e : ∀ (V : Config g.Y (d+1)) (E : Frame d g.X) (S : LocalChart D V)
        (t : g.Y × Fin (d+1) → ℝ), t ∈ S.U →
        core D V E none t (cutField D z) + familyQuad D V E t z =
          D.W (read V t) (D.localFrame V E (read V t)) z := by
      intro V E S t ht
      have h := family_decomposition S E none ht z
      rw [S.ambientFamily_apply none ht] at h
      simpa only [add_zero, ConditionalData.family] using h.symm
    rw [hsite, add_zero]
    change (1 - θ none) * _ + θ none * _ = _
    unfold pairCore pairQuad
    rw [← e V₀ E₀ S₀ _ hθ₀, ← e V₁ E₁ S₁ _ hθ₁]
    ring
  | some m =>
    have hsite : siteSum D.radial η (pairCentre D V₀ V₁ E₀ E₁ θ) z =
        ∑ x, let v := pairCentre D V₀ V₁ E₀ E₁ θ x
             let s := radialChord D.radial (euclidSite z x) v
             penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [siteFn, h1 m rfl, ConditionalInterpolation.radialChord_eq]
    have hc₀ := core_wall D V₀ E₀ m (coarsePar V₀ θ) z
    have hc₁ := core_wall D V₁ E₁ m (coarsePar V₁ θ) z
    rw [hsite]
    change _ - _ + _ = _
    unfold pairCore pairQuad pairCentre LocalChart.centre
    linear_combination (-(1 - θ none)) * hc₀ - θ none * hc₁

/-! ### Smoothness -/

theorem pairCore_smooth (H₀ : FamilyInput S₀ E₀) (H₁ : FamilyInput S₁ E₁) (N : Option ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (pairCore D V₀ V₁ E₀ E₁ N))
      (pairSet S₀ S₁ E₀ E₁ ×ˢ univ) := by
  have h0 := S₀.core_smooth H₀.frame N H₀.tau_pos H₀.tau_lt H₀.domain H₀.smoothU H₀.smoothZ
    H₀.positiveZ
  have h1 := S₁.core_smooth H₁.frame N H₁.tau_pos H₁.tau_lt H₁.domain H₁.smoothU H₁.smoothZ
    H₁.positiveZ
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => p.1 none)
      (pairSet S₀ S₁ E₀ E₁ ×ˢ univ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairLabel g d => ℝ) none).contDiff.comp
      contDiff_fst).contDiffOn
  have hm₀ : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × Z => (coarsePar V₀ p.1, p.2)) :=
    ((coarsePar_smooth V₀).comp contDiff_fst).prodMk contDiff_snd
  have hm₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × Z => (coarsePar V₁ p.1, p.2)) :=
    ((coarsePar_smooth V₁).comp contDiff_fst).prodMk contDiff_snd
  have h0' := h0.comp hm₀.contDiffOn (s := pairSet S₀ S₁ E₀ E₁ ×ˢ univ)
    fun p hp => ⟨hp.1.1, trivial⟩
  have h1' := h1.comp hm₁.contDiffOn (s := pairSet S₀ S₁ E₀ E₁ ×ˢ univ)
    fun p hp => ⟨hp.1.2.1, trivial⟩
  exact ((contDiffOn_const.sub ht).mul h0').add (ht.mul h1')

theorem pairQuad_smooth (H₀ : FamilyInput S₀ E₀) (H₁ : FamilyInput S₁ E₁) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (pairQuad D V₀ V₁ E₀ E₁))
      (pairSet S₀ S₁ E₀ E₁ ×ˢ univ) := by
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => p.1 none)
      (pairSet S₀ S₁ E₀ E₁ ×ˢ univ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairLabel g d => ℝ) none).contDiff.comp
      contDiff_fst).contDiffOn
  have hm₀ : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × Z => (coarsePar V₀ p.1, p.2)) :=
    ((coarsePar_smooth V₀).comp contDiff_fst).prodMk contDiff_snd
  have hm₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × Z => (coarsePar V₁ p.1, p.2)) :=
    ((coarsePar_smooth V₁).comp contDiff_fst).prodMk contDiff_snd
  have h0' := (S₀.quad_smooth H₀.frame).comp hm₀.contDiffOn
    (s := pairSet S₀ S₁ E₀ E₁ ×ˢ univ) fun p hp => ⟨hp.1.1, trivial⟩
  have h1' := (S₁.quad_smooth H₁.frame).comp hm₁.contDiffOn
    (s := pairSet S₀ S₁ E₀ E₁ ×ˢ univ) fun p hp => ⟨hp.1.2.1, trivial⟩
  exact ((contDiffOn_const.sub ht).mul h0').add (ht.mul h1')

/-! ### The Hessian near a parameter -/

/-- The moving precision form has the same Hessian at all site variables. -/
private theorem quad_const {V : Config g.Y (d+1)} {E : Frame d g.X} {S : LocalChart D V}
    (H : FamilyInput S E) {t : g.Y × Fin (d+1) → ℝ} (ht : t ∈ S.U) (z : Z) :
    iteratedFDeriv ℝ 2 (familyQuad D V E t) z =
      iteratedFDeriv ℝ 2 (familyQuad D V E t) 0 := by
  choose e he using fun x => (S.frame H.frame ht x).2.1
  set B := precForm (g.A D.φ D.incoming.K) e with hB
  have hq : familyQuad D V E t = fun w => B w w / 2 := by
    funext w
    simp only [hB, precForm_apply, familyQuad, ConditionalData.quad, he]
  have hsym : ∀ v w, B v w = B w v := fun v w => by
    rw [hB]
    exact precForm_symm H.symmetric e v w
  have hf : fderiv ℝ (familyQuad D V E t) = fun w => B w := by
    rw [hq]
    exact half_form_fderiv hsym
  have hf2 : ∀ w, fderiv ℝ (fderiv ℝ (familyQuad D V E t)) w = B := fun w => by
    rw [hf]
    exact B.fderiv
  ext m
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hf2, hf2]

private theorem quad_hessNice {V : Config g.Y (d+1)} {E : Frame d g.X} {S : LocalChart D V}
    (H : FamilyInput S E) {θ₀ : P} (hθ : coarsePar V θ₀ ∈ S.U) :
    HessNice (fun θ z => familyQuad D V E (coarsePar V θ) z) θ₀ := by
  have hsm := S.quad_smooth H.frame
  have hev : ∀ᶠ θ in 𝓝 θ₀, coarsePar V θ ∈ S.U :=
    (coarsePar_smooth V).continuous.continuousAt.eventually (S.isOpen.mem_nhds hθ)
  set A := fun θ : P => iteratedFDeriv ℝ 2 (familyQuad D V E (coarsePar V θ)) (0 : Z) with hA
  have hAc : ContinuousAt A θ₀ := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (familyQuad D V E))
        (coarsePar V θ₀, (0 : Z)) :=
      hsm.contDiffAt ((S.isOpen.prod isOpen_univ).mem_nhds ⟨hθ, trivial⟩)
    have h2 : ContinuousAt (iteratedFDeriv ℝ 2 (Function.uncurry (familyQuad D V E)))
        (coarsePar V θ₀, (0 : Z)) :=
      (h1.of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv
        (le_refl (2 : WithTop ℕ∞))
    have h3 : ContinuousAt (fun θ : P => iteratedFDeriv ℝ 2
        (Function.uncurry (familyQuad D V E)) (coarsePar V θ, (0 : Z))) θ₀ :=
      h2.comp (f := fun θ : P => (coarsePar V θ, (0 : Z)))
        ((coarsePar_smooth V).continuous.continuousAt.prodMk continuousAt_const)
    have h4 := (isBoundedLinearMap_continuousMultilinearMap_comp_linear (𝕜 := ℝ) (ι := Fin 2)
      (F := ℝ) (ContinuousLinearMap.inr ℝ (g.Y × Fin (d+1) → ℝ) Z)).continuous.continuousAt.comp h3
    refine h4.congr (hev.mono fun θ hθ' => ?_)
    exact (slice_iteratedFDeriv S.isOpen hsm hθ' 2 (0 : Z)).symm
  have hconst : ∀ θ, coarsePar V θ ∈ S.U → ∀ z : Z,
      iteratedFDeriv ℝ 2 (familyQuad D V E (coarsePar V θ)) z = A θ :=
    fun θ h z => quad_const H h z
  refine ⟨hev.mono fun θ h => (slice_contDiff hsm h).of_le (WithTop.coe_le_coe.mpr le_top),
    ⟨‖A θ₀‖ + 1, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [hev, hAc.norm.eventually (gt_mem_nhds (lt_add_one ‖A θ₀‖))] with θ h h' z
    rw [hconst θ h z]
    exact h'.le
  · have h := Metric.tendsto_nhds.mp hAc ε hε
    filter_upwards [hev, h] with θ h1 h2 z
    rw [hconst θ h1 z, hconst θ₀ hθ z, ← dist_eq_norm]
    exact h2.le

theorem pair_hessNice (H₀ : FamilyInput S₀ E₀) (H₁ : FamilyInput S₁ E₁) {N : Option ℕ}
    {η : ℝ → ℝ} {c S : ℝ} (hη : Hump η c S)
    (h0 : N = none → ∀ s, ramp η s = 0)
    (h1 : ∀ m, N = some m → ∀ s, ramp η s =
      penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b)
    {θ₀ : P} (hθ : θ₀ ∈ pairSet S₀ S₁ E₀ E₁) :
    HessNice (D.pairFamily V₀ V₁ E₀ E₁ N) θ₀ := by
  have hU := pairSet_open H₀ H₁
  have ht : ContinuousAt (fun θ : P => θ none) θ₀ := (continuous_apply none).continuousAt
  have hcore : HessNice (pairCore D V₀ V₁ E₀ E₁ N) θ₀ := by
    refine hessNice_saturated (R := D.tests.τ/16) (by linarith [H₀.tau_pos]) H₀.dim_pos hU
      (pairCore_smooth H₀ H₁ N) (fun t _ z w h => ?_) hθ
    unfold pairCore
    rw [cut_saturated D H₀.tau_pos z w h]
  have hquad : HessNice (pairQuad D V₀ V₁ E₀ E₁) θ₀ :=
    ((quad_hessNice H₀ hθ.1).scalar_mul (continuousAt_const.sub ht)).add
      ((quad_hessNice H₁ hθ.2.1).scalar_mul ht)
  have hsite : HessNice (fun θ (z : Z) =>
      siteSum D.radial η (pairCentre D V₀ V₁ E₀ E₁ θ) z) θ₀ := by
    refine siteSum_hessNice (v := pairCentre D V₀ V₁ E₀ E₁) D.radial hη ?_ hθ.2.2
    refine continuousAt_pi.mpr fun x => ?_
    have hB : IsOpen {θ : P | coarsePar V₀ θ ∈ S₀.U ∧ coarsePar V₁ θ ∈ S₁.U} :=
      (S₀.isOpen.preimage (coarsePar_smooth V₀).continuous).inter
        (S₁.isOpen.preimage (coarsePar_smooth V₁).continuous)
    exact (centre_smooth_comp H₀ H₁ x).continuousOn.continuousAt
      (hB.mem_nhds ⟨hθ.1, hθ.2.1⟩)
  refine ((hcore.add hquad).add hsite).congr ?_
  filter_upwards [hU.mem_nhds hθ] with θ h
  funext z
  exact (pair_split S₀ S₁ h0 h1 h.1 h.2.1 z).symm

/-! ### Smoothness and growth of the family -/

theorem pair_smooth (H₀ : FamilyInput S₀ E₀) (H₁ : FamilyInput S₁ E₁) {N : Option ℕ}
    {η : ℝ → ℝ} {c S : ℝ} (hη : Hump η c S)
    (h0 : N = none → ∀ s, ramp η s = 0)
    (h1 : ∀ m, N = some m → ∀ s, ramp η s =
      penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (D.pairFamily V₀ V₁ E₀ E₁ N))
      (pairSet S₀ S₁ E₀ E₁ ×ˢ univ) := by
  have hT := siteSum_smooth_joint D.radial hη (U := pairSet S₀ S₁ E₀ E₁)
    (v := pairCentre D V₀ V₁ E₀ E₁)
    (fun x => (centre_smooth_comp H₀ H₁ x).mono fun θ h => ⟨h.1, h.2.1⟩) fun θ h => h.2.2
  refine (((pairCore_smooth H₀ H₁ N).add (pairQuad_smooth H₀ H₁)).add hT).congr fun p hp => ?_
  exact pair_split S₀ S₁ h0 h1 hp.1.1 hp.1.2.1 p.2

private theorem quad_temperate {V : Config g.Y (d+1)} {E : Frame d g.X} {S : LocalChart D V}
    (H : FamilyInput S E) (t : P) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (coarsePar V t) (2*r) ⊆ S.U) :
    ∃ G : P × Z → ℝ, G.HasTemperateGrowth ∧
      ∀ s ∈ Metric.closedBall t r, ∀ z, G (s, z) = familyQuad D V E (coarsePar V s) z := by
  obtain ⟨G, hG, he⟩ := S.quad_extension H.frame (coarsePar V t) hr hsub
  have hm : (fun p : P × Z => (coarsePar V p.1, p.2)).HasTemperateGrowth := by
    have e : (fun p : P × Z => (coarsePar V p.1, p.2)) = fun p =>
        (fieldCoord V, (0 : Z)) + (incrL g d).prodMap (ContinuousLinearMap.id ℝ Z) p := by
      funext p
      refine Prod.ext rfl ?_
      simp
    rw [e]
    exact (Function.HasTemperateGrowth.const _).add
      ((incrL g d).prodMap (ContinuousLinearMap.id ℝ Z)).hasTemperateGrowth
  refine ⟨fun p => G (coarsePar V p.1, p.2), hG.comp hm, fun s hs z => ?_⟩
  exact he _ (Metric.mem_closedBall.mpr ((coarsePar_dist V s t).trans
    (Metric.mem_closedBall.mp hs))) z

/-- Joint derivatives of the family grow polynomially, locally in the parameter. -/
theorem pair_growth (H₀ : FamilyInput S₀ E₀) (H₁ : FamilyInput S₁ E₁) {N : Option ℕ}
    {η : ℝ → ℝ} {c S : ℝ} (hη : Hump η c S)
    (h0 : N = none → ∀ s, ramp η s = 0)
    (h1 : ∀ m, N = some m → ∀ s, ramp η s =
      penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b)
    {t : P} (ht : t ∈ pairSet S₀ S₁ E₀ E₁) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball t r ⊆ pairSet S₀ S₁ E₀ E₁ ∧
      ∀ n : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ s ∈ Metric.ball t r, ∀ z : Z,
        ‖iteratedFDeriv ℝ n (Function.uncurry (D.pairFamily V₀ V₁ E₀ E₁ N)) (s, z)‖ ≤
          C * (1 + ‖z‖) ^ k := by
  have hU := pairSet_open H₀ H₁
  have half : ∀ {A : Type} [PseudoMetricSpace A] {W : Set A} {a : A}, IsOpen W → a ∈ W →
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall a (2*r) ⊆ W := by
    intro A _ W a hW ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW a ha
    exact ⟨ε/3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  obtain ⟨r₀, hr₀, hs₀⟩ := half S₀.isOpen ht.1
  obtain ⟨r₁, hr₁, hs₁⟩ := half S₁.isOpen ht.2.1
  obtain ⟨r₂, hr₂, hs₂⟩ := half hU ht
  set r := min r₀ (min r₁ r₂) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  have hle₀ : r ≤ r₀ := min_le_left _ _
  have hle₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hcl : Metric.closedBall t r ⊆ pairSet S₀ S₁ E₀ E₁ :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hs₂
  have hsub : Metric.ball t r ⊆ pairSet S₀ S₁ E₀ E₁ := Metric.ball_subset_closedBall.trans hcl
  refine ⟨r, hr0, hsub, fun n => ?_⟩
  have hTs := siteSum_smooth_joint D.radial hη (U := pairSet S₀ S₁ E₀ E₁)
    (v := pairCentre D V₀ V₁ E₀ E₁)
    (fun x => (centre_smooth_comp H₀ H₁ x).mono fun θ h => ⟨h.1, h.2.1⟩) fun θ h => h.2.2
  -- the saturated part
  obtain ⟨CR, hCR, hR⟩ := saturated_iterated_bound (F := pairCore D V₀ V₁ E₀ E₁ N)
    (R := D.tests.τ/16) (by linarith [H₀.tau_pos]) H₀.dim_pos hU (isCompact_closedBall t r) hcl
    (pairCore_smooth H₀ H₁ N) (fun s _ z w h => by
      unfold pairCore
      rw [cut_saturated D H₀.tau_pos z w h]) n
  -- the temperate part
  obtain ⟨G₀, hG₀, he₀⟩ := quad_temperate H₀ t hr₀ hs₀
  obtain ⟨G₁, hG₁, he₁⟩ := quad_temperate H₁ t hr₁ hs₁
  obtain ⟨GT, hGT, heT⟩ := siteSum_extension D.radial hη hU
    (v := pairCentre D V₀ V₁ E₀ E₁)
    (fun x => (centre_smooth_comp H₀ H₁ x).mono fun θ h => ⟨h.1, h.2.1⟩) (fun θ h => h.2.2)
    t hr₂ hs₂
  have htl : (fun p : P × Z => p.1 none).HasTemperateGrowth :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairLabel g d => ℝ) none).comp
      (ContinuousLinearMap.fst ℝ P Z)).hasTemperateGrowth
  let G := fun p : P × Z => (1 - p.1 none) * G₀ p + p.1 none * G₁ p + GT p
  have hG : G.HasTemperateGrowth :=
    ((((Function.HasTemperateGrowth.const _).sub htl).mul hG₀).add (htl.mul hG₁)).add hGT
  have heq : ∀ s ∈ Metric.ball t r, ∀ z, G (s, z) =
      pairQuad D V₀ V₁ E₀ E₁ s z + siteSum D.radial η (pairCentre D V₀ V₁ E₀ E₁ s) z := by
    intro s hs z
    have hs' := Metric.ball_subset_closedBall hs
    simp only [G, pairQuad]
    rw [he₀ s (Metric.closedBall_subset_closedBall hle₀ hs'),
      he₁ s (Metric.closedBall_subset_closedBall hle₁ hs'),
      heT s (Metric.closedBall_subset_closedBall hle₂ hs')]
  obtain ⟨CQ, k, hCQ, hQ⟩ := joint_bounds_of_extension
    (F := fun s z => pairQuad D V₀ V₁ E₀ E₁ s z +
      siteSum D.radial η (pairCentre D V₀ V₁ E₀ E₁ s) z) hG t r heq n
  refine ⟨CR + CQ, k, add_nonneg hCR hCQ, fun s hs z => ?_⟩
  have hsU := hsub hs
  have hnb : pairSet S₀ S₁ E₀ E₁ ×ˢ univ ∈ 𝓝 ((s, z) : P × Z) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hsU, trivial⟩
  set A := Function.uncurry (pairCore D V₀ V₁ E₀ E₁ N) with hA
  set B := Function.uncurry (fun s z => pairQuad D V₀ V₁ E₀ E₁ s z +
    siteSum D.radial η (pairCentre D V₀ V₁ E₀ E₁ s) z) with hB
  have hAs : ContDiffAt ℝ (⊤ : ℕ∞) A (s, z) := (pairCore_smooth H₀ H₁ N).contDiffAt hnb
  have hBs : ContDiffAt ℝ (⊤ : ℕ∞) B (s, z) :=
    ((pairQuad_smooth H₀ H₁).add hTs).contDiffAt hnb
  have he : Function.uncurry (D.pairFamily V₀ V₁ E₀ E₁ N) =ᶠ[𝓝 (s, z)]
      fun p => A p + B p := by
    filter_upwards [hnb] with p hp
    simp only [hA, hB, Function.uncurry]
    rw [pair_split S₀ S₁ h0 h1 hp.1.1 hp.1.2.1, add_assoc]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,
    fun_iteratedFDeriv_add_apply (hAs.of_le (by exact_mod_cast le_top))
      (hBs.of_le (by exact_mod_cast le_top)), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hQ s hs z))
  exact (hR s (Metric.ball_subset_closedBall hs) z).trans
    (le_mul_of_one_le_right hCR (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))))

end SigmaModel.PairFamily
