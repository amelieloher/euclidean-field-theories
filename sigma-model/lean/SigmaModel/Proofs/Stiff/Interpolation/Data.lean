module

public import SigmaModel.Proofs.Stiff.Interpolation.Conclusion
public import SigmaModel.Proofs.Stiff.Interpolation.Geometry

/-!
# ConditionalInterpolation: one set of data
The inputs of one finite step give an interpolated potential of the required shape, with the
centre coordinates of P2:L2481–2482 and the history factor of P2:L2497–2510.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactMinimumComparison
open scoped ENNReal NNReal

variable {g : Grid} {d : ℕ}

/-- The centre coordinates are small on the chart of the coarse field. -/
private theorem centre_small {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (h : Stiff.IsFrame (D.pred V) E) {Cc ac : ℝ} (hCc : 0 < Cc)
    (hac : 0 < ac) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hτc : D.tests.τ ≤
      1 / (16 * Cc * (4 * CompactMargins.expMass ac) *
        (1 + 2 * (4 * CompactMargins.expMass ac))))
    {Sstar : Config g.Y (d+1) → Config g.X (d+1)} {Ader : ℕ → ℝ} {j : ℕ}
    (hc : CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen D.tests.δ
      D.tests.σ Cc ac Ader j Sstar D.centres)
    (hV : V ∈ chart (2 * D.tests.τ)) (x : g.X) : ‖D.centreCoord V E x‖ ≤ 1/8 := by
  set τ := D.tests.τ with hτdef
  set Ea : ℝ := 4 * CompactMargins.expMass ac with hEa
  have hE : 0 < Ea := mul_pos (by norm_num) (CompactMargins.expMass_pos hac)
  have hV4 : V ∈ chart (4 * τ) := fun e => (hV e).trans_le (by linarith)
  obtain ⟨e, he⟩ := (h x).2.1
  have h1 : ‖D.centreCoord V E x‖ ≤ ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ := by
    unfold ConditionalData.centreCoord
    rw [he]
    refine frame_coord_le e fun a => ?_
    have := (h x).2.2 a
    rwa [he] at this
  have h2 := (hc.2.2.2.2 V hV4 x).2.2
  set m := g.majorant ac V x with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun b _ =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hmle : m ≤ 2 * τ * Ea := majorant_le hac hτ.le hV x
  have h3 : τ^2 * m + m^2 ≤ 2 * τ * Ea * (1 + 2 * Ea) := by
    have h4 : τ^2 ≤ 1 := by nlinarith
    have h5 : m ≤ 2 * Ea := hmle.trans (by nlinarith)
    have h6 : τ^2 * m + m^2 ≤ m * (1 + 2 * Ea) := by
      nlinarith [mul_le_mul_of_nonneg_right h4 hm0, mul_le_mul_of_nonneg_left h5 hm0]
    exact h6.trans (mul_le_mul_of_nonneg_right hmle (by positivity))
  have h7 : τ * (16 * Cc * Ea * (1 + 2 * Ea)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hτc
  refine h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 hCc.le).trans ?_))
  nlinarith

/-- The strength makes the history factor small. -/
private theorem history_small {Ch ch K β₀ b : ℝ} (hCh : 0 < Ch) (hch : 0 < ch) (hK : 0 ≤ K)
    (hβ₀ : 0 < β₀)
    (hb : -Real.log (min (β₀/2) 1 / (Ch * (4*K^2 + 2*K) + Ch * (2*K) + 1)) / ch ≤ b) :
    Ch * Real.exp (-ch * b) * (4*K^2 + 2*K) ≤ min (β₀/2) 1 ∧
      Ch * Real.exp (-ch * b) * (2*K) ≤ min (β₀/2) 1 := by
  set ε : ℝ := min (β₀/2) 1 / (Ch * (4*K^2 + 2*K) + Ch * (2*K) + 1) with hεdef
  have hε : 0 < ε := div_pos (lt_min (by positivity) one_pos) (by positivity)
  have hexp : Real.exp (-ch * b) ≤ ε := by
    rw [← Real.exp_log hε, Real.exp_le_exp]
    have h := (div_le_iff₀ hch).mp hb
    linarith
  have hden : (0:ℝ) < Ch * (4*K^2 + 2*K) + Ch * (2*K) + 1 := by positivity
  have h := (le_div_iff₀ hden).mp hexp
  have he := (Real.exp_pos (-ch * b)).le
  have h1 : 0 ≤ Real.exp (-ch * b) * (Ch * (4*K^2 + 2*K)) := by positivity
  have h2 : 0 ≤ Real.exp (-ch * b) * (Ch * (2*K)) := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- The assertions for one set of data, with every smallness condition made explicit. -/
theorem data_estimates (D : ConditionalData g d) (hd0 : 0 < d)
    {c B a csp M M' p Cc ac Ch ch vh ρ cstar CT S0 Γ Γ₂ β₀ K Mp : ℝ}
    {Mw Ader A : ℕ → ℝ} {j : ℕ} {ηp : ℝ → ℝ} {cp Sp : ℝ}
    -- the fixed constants
    (hB : 0 < B) (ha : 0 < a) (hCc : 0 < Cc) (hac : 0 < ac) (hCh : 0 < Ch) (hch : 0 < ch)
    (hvh : 0 < vh) (hρv : ρ ≤ vh) (hcs : 0 < cstar) (hcsc : cstar ≤ c/2) (hcsa : cstar ≤ a)
    -- the grid
    (hL : 0 < (g.L : ℝ))
    (hker : ∀ x : g.X,
      (∑ y, Real.exp (-ρ * siteDist (g.index x) (g.index y)) ≤ Γ) ∧
      ∑ y, Real.exp (-ρ * siteDist (g.index x) (g.index y)) *
        ((siteDist x y : ℝ)^2 * Real.exp (cstar * siteDist x y / g.L)) ≤ Γ₂)
    (hsite : ∀ x : g.X, ∑ y, Real.exp
      (-euclidRate (cstar / (g.L : ℝ)^2) (cstar / g.L) (B+1) * siteDist y x) ≤ S0)
    (hS0 : 0 < S0) (hβ₀ : 0 < β₀) (hβ₀Γ : β₀ * Γ ≤ c / (2 * (g.L : ℝ)^2))
    (hβ₀Γ₂ : β₀ * Γ₂ ≤ 1)
    -- the radius
    (hCT : 0 < CT) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hCT2 : CT * D.tests.τ^2 ≤ β₀/2) (hCT3 : CT * D.tests.τ^3 ≤ 1)
    (hτc : D.tests.τ ≤
      1 / (16 * Cc * (4 * CompactMargins.expMass ac) *
        (1 + 2 * (4 * CompactMargins.expMass ac))))
    (hτγ : 4096 / (cstar / (g.L : ℝ)^2) * S0 * CT^2 * D.tests.τ /
      (cstar / (g.L : ℝ)^2) ≤ 1/6)
    -- the profiles
    (hηp : Hump ηp cp Sp) (hpen : ∀ s, penExtension D.tests D.penCut s = ramp ηp s)
    (hηw : ∀ m, Hump (wallSecond D.tests D.wallCut m) (D.tests.σ^2/2) (2 * D.tests.σ^2))
    (hA0 : ∀ k, 0 ≤ A k)
    (hA : ∀ (k m : ℕ) s, ramp (wallSecond D.tests D.wallCut m) s ≤ 2 * k →
      slope (wallSecond D.tests D.wallCut m) s ≤ A k)
    (hMp0 : 0 ≤ Mp) (hMw0 : ∀ m, 0 ≤ Mw m)
    (hMp : ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u h k : Amb d,
      |fderiv ℝ (fderiv ℝ (siteFn ηp D.radial v)) u h k| ≤ Mp * ‖h‖ * ‖k‖)
    (hMw : ∀ m, ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u h k : Amb d,
      |fderiv ℝ (fderiv ℝ (siteFn (wallSecond D.tests D.wallCut m) D.radial v)) u h k| ≤
        Mw m * ‖h‖ * ‖k‖)
    (hK : 0 ≤ K)
    (hK1 : ∀ u : Amb d, ‖fderiv ℝ (heightChart D.trunc D.tests.τ) u‖ ≤ K)
    (hK2 : ∀ u : Amb d, ‖fderiv ℝ (fderiv ℝ (heightChart D.trunc D.tests.τ)) u‖ ≤ K)
    -- the strength
    (hb1 : 1 ≤ D.b)
    (hbh : -Real.log (min (β₀/2) 1 / (Ch * (4*K^2 + 2*K) + Ch * (2*K) + 1)) / ch ≤ D.b)
    (hbt1 : 6 * (4096 / (cstar / (g.L : ℝ)^2)) * d * S0 / D.tests.τ^2 ≤ D.b)
    (hbt2 : 12 * (4096 / (cstar / (g.L : ℝ)^2)) / D.tests.τ^2 ≤ D.b)
    -- the data
    (hInput : D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j)
    (hfield : ∀ V ∈ chart (2 * D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      FieldData D V E ∧ SiteBounds (coreRem D V E) (CT * D.tests.τ^3)
        (fun x y => CT * D.tests.τ^2 * Real.exp (-ρ * siteDist (g.index x) (g.index y))))
    {V₀ V₁ : Config g.Y (d+1)} (hV₀ : V₀ ∈ chart (2 * D.tests.τ))
    (hV₁ : V₁ ∈ chart (2 * D.tests.τ)) {E₀ E₁ : Frame d g.X}
    (hE₀ : Stiff.IsFrame (D.pred V₀) E₀) (hE₁ : Stiff.IsFrame (D.pred V₁) E₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N : Option ℕ) :
    let W := D.interpolate V₀ V₁ E₀ E₁ N t
    let μ := euclidLaw D.b W
    EuclidPotential W (cstar/(g.L : ℝ)^2) ∧ ConditionalRange cstar (B+1) W ∧
    IsProbabilityMeasure μ ∧
    (∀ x, N = none → μ {z | D.tests.τ/32 < ‖euclidSite z x‖} ≤
      ENNReal.ofReal (2 * Real.exp
        (-(Real.log 2 / (12 * (4096 / (cstar / (g.L : ℝ)^2)))) * D.b * D.tests.τ^2))) ∧
    ∀ p₁ : ℝ≥0, 2 ≤ p₁ → ∀ x,
      MemLp (fun z => euclidSite z x) (p₁ : ℝ≥0∞) μ ∧
      euclidLp μ p₁ (fun z => euclidSite z x) ≤
        momentC d (cstar / (g.L : ℝ)^2) S0 B A p₁ ∧
      ∀ m : ℕ, N = some m →
        let v := (1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x
        let f := fun z => 1 + wallApprox D.tests D.wallCut m
          (radialChord D.radial (euclidSite z x) v)
        MemLp f (p₁ : ℝ≥0∞) μ ∧
          euclidLp μ p₁ f ≤ momentC d (cstar / (g.L : ℝ)^2) S0 B A p₁ * (1+D.b) := by
  obtain ⟨-, hbump, -, hprec, hquad, -, -, ⟨Sstar, hcent⟩, hhist⟩ := hInput
  have hb : 0 < D.b := one_pos.trans_le hb1
  obtain ⟨hfd₀, hcore₀⟩ := hfield V₀ hV₀ E₀ hE₀
  obtain ⟨hfd₁, hcore₁⟩ := hfield V₁ hV₁ E₁ hE₁
  obtain ⟨P, hPdef⟩ : ∃ P : g.X → g.X → ℝ,
      P = fun x y => Real.exp (-ρ * siteDist (g.index x) (g.index y)) := ⟨_, rfl⟩
  have hcoreP : ∀ (V : Config g.Y (d+1)) (E : Frame d g.X),
      SiteBounds (coreRem D V E) (CT * D.tests.τ^3)
        (fun x y => CT * D.tests.τ^2 * Real.exp (-ρ * siteDist (g.index x) (g.index y))) →
      SiteBounds (coreRem D V E) (CT * D.tests.τ^3)
        (fun x y => CT * D.tests.τ^2 * P x y) := by
    intro V E h
    rw [hPdef]
    exact h
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, H₁ = Ch * Real.exp (-ch * D.b) * (2 * K) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : ℝ, H₂ = Ch * Real.exp (-ch * D.b) * (4 * K ^ 2 + 2 * K) :=
    ⟨_, rfl⟩
  have hhistB : ∀ V ∈ chart (2 * D.tests.τ), ∀ E : Frame d g.X, FieldData D V E →
      SiteBounds (histLog D V E) H₁ (fun x y => H₂ * P x y) := by
    intro V hV E hfd
    have hV4 : V ∈ chart (4 * D.tests.τ) := fun e =>
      (hV e).trans_le (mul_le_mul_of_nonneg_right (by norm_num) hτ.le)
    rw [hH₁, hH₂, hPdef]
    exact hist_siteBounds hfd hd0 hCh.le hvh.le hρv hhist hV4 hK hK1 hK2
  obtain ⟨hsm2, hsm1⟩ := history_small hCh hch hK hβ₀ hbh
  rw [← hH₂] at hsm2
  rw [← hH₁] at hsm1
  have hH₁0 : 0 ≤ H₁ := hH₁ ▸ by positivity
  have hH₂0 : 0 ≤ H₂ := hH₂ ▸ by positivity
  have hκ01 : 0 ≤ histWeight D.b N ∧ histWeight D.b N ≤ 1 := by
    cases N with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some m => exact ⟨inv_nonneg.mpr hb.le, inv_le_one_of_one_le₀ hb1⟩
  -- the frames and the centres
  choose e₀ he₀ using fun x => (hE₀ x).2.1
  choose e₁ he₁ using fun x => (hE₁ x).2.1
  obtain ⟨vc, hvcdef⟩ : ∃ vc : g.X → Amb d, vc =
      fun x => (1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x := ⟨_, rfl⟩
  have hvc : ∀ x, ‖vc x‖ ≤ 1/8 := by
    intro x
    have h0 := centre_small hE₀ hCc hac hτ hτ1 hτc hcent hV₀ x
    have h1 := centre_small hE₁ hCc hac hτ hτ1 hτc hcent hV₁ x
    rw [hvcdef]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1-t),
      Real.norm_of_nonneg ht0]
    have := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1-t)
    have := mul_le_mul_of_nonneg_left h1 ht0
    linarith
  -- the shape of the potential
  obtain ⟨S, hSdef⟩ : ∃ S : Shape g.X d, S = shapeOf D V₀ V₁ E₀ E₁ e₀ e₁ t N
      (siteFam ηp (wallSecond D.tests D.wallCut) D.radial D.b vc N) := ⟨_, rfl⟩
  have hWS : D.interpolate V₀ V₁ E₀ E₁ N t = S.W := by
    rw [hSdef]
    exact interpolate_eq D V₀ V₁ (fun x => he₀ x) (fun x => he₁ x) t N hpen vc
      (fun x => by rw [hvcdef])
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = CT * D.tests.τ^2 + histWeight D.b N * H₂ := ⟨_, rfl⟩
  have hgood : S.Good (c / (g.L : ℝ)^2) β (CT * D.tests.τ^3 + histWeight D.b N * H₁)
      (siteBound Mp Mw D.b N) P := by
    rw [hSdef, hβdef]
    exact shapeOf_good D V₀ V₁ E₀ E₁ e₀ e₁ ht0 ht1 N vc hvc hηp hηw hMp0 hMw0 hMp hMw hb
      hprec.1 hprec.2.1 (fun x y => hPdef ▸ (Real.exp_pos _).le)
      (fun x y => by
        rw [hPdef]
        dsimp only
        rw [show siteDist (g.index x) (g.index y) = siteDist (g.index y) (g.index x) from
          Bg.PathGeometry.dist_comm _ _])
      (by positivity) (by positivity) hH₁0 hH₂0 (hcoreP _ _ hcore₀) (hcoreP _ _ hcore₁)
      (hhistB V₀ hV₀ E₀ hfd₀) (hhistB V₁ hV₁ E₁ hfd₁)
  have hβ0 : 0 ≤ β := hgood.β_nonneg
  have hβle : β ≤ β₀ := by
    have h1 : histWeight D.b N * H₂ ≤ β₀/2 :=
      (mul_le_of_le_one_left hH₂0 hκ01.2).trans (hsm2.trans (min_le_left _ _))
    linarith
  have hΓ0 : 0 ≤ Γ := by
    have h := (hker (0 : g.X)).1
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans h
  have hΓ₂0 : 0 ≤ Γ₂ := (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans (hker (0 : g.X)).2
  have hrowa : ∀ x, ∑ y, |S.A x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B := by
    rw [hSdef]
    exact hprec.2.2.1
  have hrow : ∀ x, ∑ y, |S.A x y| ≤ 2*B+1 := by
    rw [hSdef]
    exact row_abs_le hbump D.incoming.K ha.le hquad hprec.2.2.1
  have hβ₁2 : CT * D.tests.τ^3 + histWeight D.b N * H₁ ≤ 2 := by
    have h1 : histWeight D.b N * H₁ ≤ 1 :=
      (mul_le_of_le_one_left hH₁0 hκ01.2).trans (hsm1.trans (min_le_right _ _))
    linarith
  have hres := shape_conclusion (S := S) (cstar := cstar) (a := a) (B := B) (Γ := Γ)
    (Γ₂ := Γ₂) (S0 := S0) (b := D.b) (CT := CT) (τ := D.tests.τ) N hgood hL
    (fun x => by
      rw [hPdef]
      exact (hker x).1)
    (fun x => by
      rw [hPdef]
      exact (hker x).2)
    ((mul_le_mul_of_nonneg_right hβle hΓ0).trans hβ₀Γ)
    ((mul_le_mul_of_nonneg_right hβle hΓ₂0).trans hβ₀Γ₂)
    hcs hcsc hcsa hB.le hrowa hrow hsite hS0 hb1 vc hvc D.tests D.wallCut D.radial hηp hηw
    (by rw [hSdef]; rfl) hA0 hA hβ₁2
    (fun hN => by
      subst hN
      simp [histWeight])
    hCT.le hτ hτ1.le hτγ hbt1 hbt2
  rw [← hWS, hvcdef] at hres
  exact hres

end SigmaModel.ConditionalInterpolation
