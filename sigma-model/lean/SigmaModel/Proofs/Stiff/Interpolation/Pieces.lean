module

public import SigmaModel.Proofs.Stiff.Interpolation.History
public import SigmaModel.Proofs.Stiff.Interpolation.Shape
public import SigmaModel.Proofs.Stiff.Interpolation.Site
public import SigmaModel.Proofs.Stiff.Interpolation.Profiles

/-!
# ConditionalInterpolation: the interpolated potential has the required shape
The interpolation of P2:L2483–2497 split into the precision form of the two frames, the
convex combination of the two remainders and, for the modified potential, the site terms at
the interpolated centre coordinates.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open SigmaModel.Compact SigmaModel.Stiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Smoothness with polynomial jets and bounds for the gradient and Hessian blocks. -/
structure SiteBounds (f : EuclidCoords ι d → ℝ) (α : ℝ) (β : ι → ι → ℝ) : Prop where
  jets : PolyJets f
  first : ∀ z x (v : Amb d), |fderiv ℝ f z (ins x v)| ≤ α * ‖v‖
  second : ∀ z x y (v w : Amb d),
    |fderiv ℝ (fderiv ℝ f) z (ins x v) (ins y w)| ≤ β x y * ‖v‖ * ‖w‖

theorem SiteBounds.lin {f f' : EuclidCoords ι d → ℝ} {α α' : ℝ} {β β' : ι → ι → ℝ}
    (h : SiteBounds f α β) (h' : SiteBounds f' α' β') (a a' : ℝ) :
    SiteBounds (fun z => a * f z + a' * f' z) (|a| * α + |a'| * α')
      (fun x y => |a| * β x y + |a'| * β' x y) := by
  have hd : ∀ {g : EuclidCoords ι d → ℝ}, PolyJets g → Differentiable ℝ g :=
    fun hg => hg.1.differentiable (by simp)
  have hdd : ∀ {g : EuclidCoords ι d → ℝ}, PolyJets g → Differentiable ℝ (fderiv ℝ g) := by
    intro g hg
    have h2 : ContDiff ℝ 2 g := hg.1.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (h2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have e1 : fderiv ℝ (fun z => a * f z + a' * f' z) =
      fun z => a • fderiv ℝ f z + a' • fderiv ℝ f' z := by
    funext z
    rw [fderiv_fun_add ((hd h.jets z).const_mul a) ((hd h'.jets z).const_mul a'),
      fderiv_const_mul (hd h.jets z), fderiv_const_mul (hd h'.jets z)]
  have htri : ∀ (p q P Q : ℝ), |p| ≤ P → |q| ≤ Q → |a * p + a' * q| ≤ |a| * P + |a'| * Q := by
    intro p q P Q hp hq
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
  refine ⟨polyJets_add (polyJets_const_mul h.jets a) (polyJets_const_mul h'.jets a'),
    fun z x v => ?_, fun z x y v w => ?_⟩
  · rw [e1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine (htri _ _ _ _ (h.first z x v) (h'.first z x v)).trans_eq ?_
    ring
  · have e2 : fderiv ℝ (fderiv ℝ (fun z => a * f z + a' * f' z)) z =
        a • fderiv ℝ (fderiv ℝ f) z + a' • fderiv ℝ (fderiv ℝ f') z := by
      rw [e1, fderiv_fun_add ((hdd h.jets z).fun_const_smul a)
        ((hdd h'.jets z).fun_const_smul a'), fderiv_fun_const_smul (hdd h.jets z),
        fderiv_fun_const_smul (hdd h'.jets z)]
    rw [e2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine (htri _ _ _ _ (h.second z x y v w) (h'.second z x y v w)).trans_eq ?_
    ring

/-- A convex combination keeps common bounds. -/
theorem SiteBounds.comb {f f' : EuclidCoords ι d → ℝ} {α : ℝ} {β : ι → ι → ℝ}
    (h : SiteBounds f α β) (h' : SiteBounds f' α β) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SiteBounds (fun z => (1-t) * f z + t * f' z) α β := by
  have e : |1-t| = 1-t := abs_of_nonneg (by linarith)
  have e' : |t| = t := abs_of_nonneg ht0
  have hl := h.lin h' (1-t) t
  rw [e, e'] at hl
  have hα : (1-t) * α + t * α = α := by ring
  have hβ : (fun x y => (1-t) * β x y + t * β x y) = β := by
    funext x y
    ring
  rwa [hα, hβ] at hl

variable {g : Grid}

/-- The remainder of one potential. -/
theorem core_siteBounds {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) (hd : 0 < d) {C rate ρ : ℝ} (hrate : 0 ≤ rate) (hρ : ρ ≤ rate)
    (hC : 0 ≤ C)
    (hT : ∀ z m, 1 ≤ m → m ≤ 4 →
      ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
        (∃ i, (I i).isLeft) → (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        |conditionalJet (conditionalRemainder D V E) V z I v| ≤
          C * D.tests.τ^(4-m) * Real.exp (-rate * diameter (blockLabel g ∘ I))) :
    SiteBounds (coreRem D V E) (C * D.tests.τ^3)
      (fun x y => C * D.tests.τ^2 * Real.exp (-ρ * siteDist (g.index x) (g.index y))) := by
  refine ⟨polyJets_of_bounded (core_smooth h) (core_bounded_jets h hd),
    fun z x v => (core_bounds h hrate hC hT z).1 x v,
    fun z x y v w => ((core_bounds h hrate hC hT z).2 x y v w).trans ?_⟩
  have := h.tau_pos
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    (norm_nonneg _)) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hρ) (Nat.cast_nonneg _)

/-- The logarithm of the history factor. -/
theorem hist_siteBounds {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) (hd : 0 < d) {Ch ch vh ρ K : ℝ} (hCh : 0 ≤ Ch) (hvh : 0 ≤ vh)
    (hρ : ρ ≤ vh) (hH : D.HistoryControl Ch ch vh) (hV : V ∈ chart (4 * D.tests.τ))
    (hK : 0 ≤ K)
    (hK1 : ∀ u : Amb d, ‖fderiv ℝ (heightChart D.trunc D.tests.τ) u‖ ≤ K)
    (hK2 : ∀ u : Amb d, ‖fderiv ℝ (fderiv ℝ (heightChart D.trunc D.tests.τ)) u‖ ≤ K) :
    SiteBounds (histLog D V E) (Ch * Real.exp (-ch * D.b) * (2 * K))
      (fun x y => Ch * Real.exp (-ch * D.b) * (4 * K ^ 2 + 2 * K) *
        Real.exp (-ρ * siteDist (g.index x) (g.index y))) := by
  obtain ⟨hs, h1, h2⟩ := history_bounds h hCh hvh hH hV hK hK1 hK2
  have hbd := bounded_jets_of_saturated hd hs h.tau_pos.le
    (history_saturated D V E h.tau_pos)
  refine ⟨polyJets_of_bounded hs hbd, h1, fun z x y v w => (h2 z x y v w).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    (norm_nonneg _)) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hρ) (Nat.cast_nonneg _)

/-! ### The site terms -/

/-- The weight of the history factor. -/
@[expose] noncomputable def histWeight (b : ℝ) : Option ℕ → ℝ
  | none => 0
  | some _ => b⁻¹

/-- The single-site terms. -/
@[expose] noncomputable def siteFam (ηp : ℝ → ℝ) (ηw : ℕ → ℝ → ℝ)
    (χ : PassProfile (1/4) (1/2)) (b : ℝ) (vc : ι → Amb d) : Option ℕ → ι → Amb d → ℝ
  | none => fun _ _ => 0
  | some m => fun x u => siteFn ηp χ (vc x) u + b⁻¹ * siteFn (ηw m) χ (vc x) u

/-- A common bound for the second derivatives of the site terms. -/
@[expose] noncomputable def siteBound (Mp : ℝ) (Mw : ℕ → ℝ) (b : ℝ) : Option ℕ → ℝ
  | none => 0
  | some m => Mp + b⁻¹ * Mw m

section Family

variable {ηp : ℝ → ℝ} {ηw : ℕ → ℝ → ℝ} {χ : PassProfile (1/4) (1/2)} {b cp Sp : ℝ}
  {cw Sw : ℕ → ℝ} (hp : Hump ηp cp Sp) (hw : ∀ m, Hump (ηw m) (cw m) (Sw m))

include hp hw

omit [Fintype ι] [DecidableEq ι] in
theorem siteFam_jets (vc : ι → Amb d) (N : Option ℕ) (x : ι) :
    PolyJets (siteFam ηp ηw χ b vc N x) := by
  cases N with
  | none => exact polyJets_const 0
  | some m => exact polyJets_add (site_polyJets hp) (polyJets_const_mul (site_polyJets (hw m)) _)

omit [Fintype ι] [DecidableEq ι] in
private theorem siteFam_second (vc : ι → Amb d) (m : ℕ) (x : ι) (u : Amb d) :
    fderiv ℝ (fderiv ℝ (siteFam ηp ηw χ b vc (some m) x)) u =
      fderiv ℝ (fderiv ℝ (siteFn ηp χ (vc x))) u +
        b⁻¹ • fderiv ℝ (fderiv ℝ (siteFn (ηw m) χ (vc x))) u := by
  have h2 : ∀ {η : ℝ → ℝ} {c S : ℝ}, Hump η c S → ContDiff ℝ 2 (siteFn η χ (vc x)) :=
    fun h => (site_polyJets h).1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hd : ∀ {η : ℝ → ℝ} {c S : ℝ}, Hump η c S → Differentiable ℝ (siteFn η χ (vc x)) :=
    fun h => (h2 h).differentiable (by simp)
  have hdd : ∀ {η : ℝ → ℝ} {c S : ℝ}, Hump η c S →
      Differentiable ℝ (fderiv ℝ (siteFn η χ (vc x))) :=
    fun h => ((h2 h).fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have e : fderiv ℝ (siteFam ηp ηw χ b vc (some m) x) =
      fun u => fderiv ℝ (siteFn ηp χ (vc x)) u +
        b⁻¹ • fderiv ℝ (siteFn (ηw m) χ (vc x)) u := by
    funext u
    change fderiv ℝ (fun u => siteFn ηp χ (vc x) u + b⁻¹ * siteFn (ηw m) χ (vc x) u) u = _
    rw [fderiv_fun_add (hd hp u) ((hd (hw m) u).const_mul _), fderiv_const_mul (hd (hw m) u)]
  rw [e, fderiv_fun_add (hdd hp u) ((hdd (hw m) u).fun_const_smul _),
    fderiv_fun_const_smul (hdd (hw m) u)]

omit [Fintype ι] [DecidableEq ι] in
theorem siteFam_convex (hb : 0 ≤ b) (vc : ι → Amb d) (N : Option ℕ) (x : ι) (u h : Amb d) :
    0 ≤ fderiv ℝ (fderiv ℝ (siteFam ηp ηw χ b vc N x)) u h h := by
  cases N with
  | none =>
    have e : fderiv ℝ (siteFam ηp ηw χ b vc none x) = fun _ => 0 := by
      funext w
      exact fderiv_const_apply _
    simp [e]
  | some m =>
    rw [siteFam_second hp hw]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact add_nonneg (site_second_nonneg hp _ _)
      (mul_nonneg (inv_nonneg.mpr hb) (site_second_nonneg (hw m) _ _))

omit [Fintype ι] [DecidableEq ι] in
theorem siteFam_bound (hb : 0 ≤ b) (vc : ι → Amb d) (hvc : ∀ x, ‖vc x‖ ≤ 1/8)
    {Mp : ℝ} {Mw : ℕ → ℝ}
    (hMp : ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u h k : Amb d,
      |fderiv ℝ (fderiv ℝ (siteFn ηp χ v)) u h k| ≤ Mp * ‖h‖ * ‖k‖)
    (hMw : ∀ m, ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u h k : Amb d,
      |fderiv ℝ (fderiv ℝ (siteFn (ηw m) χ v)) u h k| ≤ Mw m * ‖h‖ * ‖k‖)
    (N : Option ℕ) (x : ι) (u h k : Amb d) :
    |fderiv ℝ (fderiv ℝ (siteFam ηp ηw χ b vc N x)) u h k| ≤
      siteBound Mp Mw b N * ‖h‖ * ‖k‖ := by
  cases N with
  | none =>
    have e : fderiv ℝ (siteFam ηp ηw χ b vc none x) = fun _ => 0 := by
      funext w
      exact fderiv_const_apply _
    simp [e, siteBound]
  | some m =>
    rw [siteFam_second hp hw]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hbi : 0 ≤ b⁻¹ := inv_nonneg.mpr hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hbi]
    refine (add_le_add (hMp _ (hvc x) u h k)
      (mul_le_mul_of_nonneg_left (hMw m _ (hvc x) u h k) hbi)).trans_eq ?_
    change _ = (Mp + b⁻¹ * Mw m) * ‖h‖ * ‖k‖
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- Every site term is critical at its centre. -/
theorem siteFam_centre (vc : ι → Amb d) (hvc : ∀ x, ‖vc x‖ ≤ 1/8) (m : ℕ) (x : ι) :
    fderiv ℝ (siteFam ηp ηw χ b vc (some m) x) (vc x) = 0 := by
  have hd : ∀ {η : ℝ → ℝ} {c S : ℝ}, Hump η c S → Differentiable ℝ (siteFn η χ (vc x)) :=
    fun h => (site_polyJets h).1.differentiable (by simp)
  ext h
  change fderiv ℝ (fun u => siteFn ηp χ (vc x) u + b⁻¹ * siteFn (ηw m) χ (vc x) u) (vc x) h = _
  rw [fderiv_fun_add (hd hp _) ((hd (hw m) _).const_mul _), fderiv_const_mul (hd (hw m) _),
    add_apply, smul_apply, site_fderiv_centre hp (hvc x), site_fderiv_centre (hw m) (hvc x)]
  simp

end Family

/-! ### The potential -/

/-- The data of the interpolation between two coarse fields. -/
@[expose] noncomputable def shapeOf (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (e₀ e₁ : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (t : ℝ) (N : Option ℕ)
    (s : g.X → Amb d → ℝ) : Shape g.X d where
  A := g.A D.φ D.incoming.K
  e₀ := e₀
  e₁ := e₁
  t := t
  R z := (1-t) * (1 * coreRem D V₀ E₀ z + (-histWeight D.b N) * histLog D V₀ E₀ z) +
    t * (1 * coreRem D V₁ E₁ z + (-histWeight D.b N) * histLog D V₁ E₁ z)
  s := s

/-- The data have the required shape, with the history factor charged to the remainder. -/
theorem shapeOf_good (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (e₀ e₁ : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (N : Option ℕ) (vc : g.X → Amb d) (hvc : ∀ x, ‖vc x‖ ≤ 1/8)
    {χ : PassProfile (1/4) (1/2)} {ηp : ℝ → ℝ} {ηw : ℕ → ℝ → ℝ} {cp Sp : ℝ}
    {cw Sw : ℕ → ℝ} (hp : Hump ηp cp Sp) (hw : ∀ m, Hump (ηw m) (cw m) (Sw m))
    {Mp : ℝ} {Mw : ℕ → ℝ} (hMp0 : 0 ≤ Mp) (hMw0 : ∀ m, 0 ≤ Mw m)
    (hMp : ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u h k : Amb d,
      |fderiv ℝ (fderiv ℝ (siteFn ηp χ v)) u h k| ≤ Mp * ‖h‖ * ‖k‖)
    (hMw : ∀ m, ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u h k : Amb d,
      |fderiv ℝ (fderiv ℝ (siteFn (ηw m) χ v)) u h k| ≤ Mw m * ‖h‖ * ‖k‖)
    (hb : 0 < D.b)
    (hsym : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K) {lam : ℝ}
    (hlow : ∀ f : g.X → ℝ, lam * ∑ x, f x ^ 2 ≤ quadratic (g.A D.φ D.incoming.K) f)
    {P : g.X → g.X → ℝ} (hP0 : ∀ x y, 0 ≤ P x y) (hPs : ∀ x y, P x y = P y x)
    {α βc H₁ H₂ : ℝ} (hα : 0 ≤ α) (hβc : 0 ≤ βc) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hc₀ : SiteBounds (coreRem D V₀ E₀) α (fun x y => βc * P x y))
    (hc₁ : SiteBounds (coreRem D V₁ E₁) α (fun x y => βc * P x y))
    (hh₀ : SiteBounds (histLog D V₀ E₀) H₁ (fun x y => H₂ * P x y))
    (hh₁ : SiteBounds (histLog D V₁ E₁) H₁ (fun x y => H₂ * P x y)) :
    (shapeOf D V₀ V₁ E₀ E₁ e₀ e₁ t N (siteFam ηp ηw χ D.b vc N)).Good lam
      (βc + histWeight D.b N * H₂) (α + histWeight D.b N * H₁) (siteBound Mp Mw D.b N) P := by
  set κ := histWeight D.b N with hκ
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    cases N with
    | none => exact le_rfl
    | some m => exact inv_nonneg.mpr hb.le
  have hlin : ∀ (V : Config g.Y (d+1)) (E : Frame d g.X),
      SiteBounds (coreRem D V E) α (fun x y => βc * P x y) →
      SiteBounds (histLog D V E) H₁ (fun x y => H₂ * P x y) →
      SiteBounds (fun z => 1 * coreRem D V E z + (-κ) * histLog D V E z) (α + κ * H₁)
        (fun x y => (βc + κ * H₂) * P x y) := by
    intro V E h h'
    have hl := h.lin h' 1 (-κ)
    rw [abs_one, abs_neg, abs_of_nonneg hκ0, one_mul] at hl
    have e : (fun x y => 1 * (βc * P x y) + κ * (H₂ * P x y)) =
        fun x y => (βc + κ * H₂) * P x y := by
      funext x y
      ring
    rwa [e] at hl
  have hR := (hlin V₀ E₀ hc₀ hh₀).comb (hlin V₁ E₁ hc₁ hh₁) ht0 ht1
  exact
    { symm := hsym
      t_nonneg := ht0
      t_le := ht1
      lower := hlow
      R_jets := hR.jets
      R_first := hR.first
      R_second := hR.second
      P_nonneg := hP0
      P_symm := hPs
      s_jets := fun x => siteFam_jets hp hw vc N x
      s_convex := siteFam_convex hp hw hb.le vc N
      s_bound := siteFam_bound hp hw hb.le vc hvc hMp hMw N
      β_nonneg := add_nonneg hβc (mul_nonneg hκ0 hH₂)
      β₁_nonneg := add_nonneg hα (mul_nonneg hκ0 hH₁)
      M₂_nonneg := by
        cases N with
        | none => exact le_rfl
        | some m => exact add_nonneg hMp0 (mul_nonneg (inv_nonneg.mpr hb.le) (hMw0 m)) }

private theorem quad_eq (D : ConditionalData g d) {E : Frame d g.X}
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (he : ∀ x, E x = e x) (z : EuclidCoords g.X d) :
    D.quad E (euclidSite z) = precForm (g.A D.φ D.incoming.K) e z z / 2 := by
  unfold ConditionalData.quad
  simp only [he, precForm_apply]

theorem interpolate_eq (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    {E₀ E₁ : Frame d g.X} {e₀ e₁ : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}
    (he₀ : ∀ x, E₀ x = e₀ x) (he₁ : ∀ x, E₁ x = e₁ x) (t : ℝ) (N : Option ℕ) {ηp : ℝ → ℝ}
    (hpen : ∀ s, penExtension D.tests D.penCut s = ramp ηp s) (vc : g.X → Amb d)
    (hvc : ∀ x, vc x = (1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x) :
    D.interpolate V₀ V₁ E₀ E₁ N t =
      (shapeOf D V₀ V₁ E₀ E₁ e₀ e₁ t N
        (siteFam ηp (wallSecond D.tests D.wallCut) D.radial D.b vc N)).W := by
  funext z
  have hform : (shapeOf D V₀ V₁ E₀ E₁ e₀ e₁ t N
      (siteFam ηp (wallSecond D.tests D.wallCut) D.radial D.b vc N)).form z z / 2 =
      (1-t) * D.quad E₀ (euclidSite z) + t * D.quad E₁ (euclidSite z) := by
    rw [quad_eq D he₀, quad_eq D he₁]
    simp only [Shape.form, shapeOf, add_apply, smul_apply, smul_eq_mul]
    ring
  unfold Shape.W
  rw [hform]
  cases N with
  | none =>
    simp only [shapeOf, histWeight, siteFam, ConditionalData.interpolate, coreRem,
      Finset.sum_const_zero]
    ring
  | some m =>
    have hsum : (∑ x, (let v := (1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x
          let s := radialChord D.radial (euclidSite z x) v
          penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b)) =
        ∑ x, siteFam ηp (wallSecond D.tests D.wallCut) D.radial D.b vc (some m) x
          (siteL x z) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← hvc x, radialChord_eq, hpen, wallApprox_eq_ramp, div_eq_inv_mul]
      rfl
    unfold ConditionalData.interpolate
    dsimp only
    rw [hsum]
    simp only [shapeOf, histWeight, coreRem, histLog]
    ring

end SigmaModel.ConditionalInterpolation
