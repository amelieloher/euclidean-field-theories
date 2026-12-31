module

public import SigmaModel.Statements.Stiff.Convexity
public import SigmaModel.Proofs.Stiff.Interpolation.Data

/-!
# ConditionalInterpolation
P2:L2538–2557, Step 2 of the proof of p.cpt.inverse: along the interpolation of two nearby
coarse fields the potential is uniformly convex with a Hessian of finite range, the regular
law leaves the truncation annulus with exponentially small probability, and the moments of
the coordinates and of the smoothed wall are bounded.

The statement `ConditionalTaylor` (u.clk.taylor, P2:L2523–2536) is taken as a hypothesis.
This file fixes the constants in the order of the statement; `data_estimates` does the rest.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open SigmaModel.Compact SigmaModel.Stiff

/-- The radius conditions imposed on `τ`, all from one smallness. -/
private theorem radius_facts {CT τ β₀ : ℝ} (hCT : 0 < CT) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hτCT : τ ≤ 1 / (CT+1)) (hτβ : τ ≤ β₀ / (2*CT)) :
    CT * τ^2 ≤ β₀/2 ∧ CT * τ^3 ≤ 1 := by
  have hCTτ : CT * τ ≤ 1 := by
    have h := (le_div_iff₀ (show (0:ℝ) < CT+1 by linarith)).mp hτCT
    nlinarith
  constructor
  · have h := (le_div_iff₀ (show (0:ℝ) < 2*CT by positivity)).mp hτβ
    have h2 : τ^2 ≤ τ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hCT.le]
  · have h2 : τ^3 ≤ τ := by
      have := pow_le_pow_of_le_one hτ.le hτ1 (show 1 ≤ 3 by norm_num)
      rwa [pow_one] at this
    exact (mul_le_mul_of_nonneg_left h2 hCT.le).trans hCTτ

private theorem penExtension_congr {T T' : Tests} {χ : PassProfile (2*T.σ^2) (4*T.σ^2)}
    {χ' : PassProfile (2*T'.σ^2) (4*T'.σ^2)} (h : T = T') (hχ : HEq χ χ') (s : ℝ) :
    penExtension T χ s = penExtension T' χ' s := by
  subst h
  rw [eq_of_heq hχ]

end SigmaModel.ConditionalInterpolation

namespace SigmaModel

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactMinimumComparison
open SigmaModel.ConditionalInterpolation
open scoped ENNReal NNReal

/-- The interpolation estimates, given the Taylor bounds of `ConditionalTaylor`. -/
theorem ConditionalInterpolation.proof_of (h₁ : ConditionalTaylor.Stmt) :
    ConditionalInterpolation.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  have hd0 : 0 < d := by omega
  obtain ⟨rateT, hrateT, hTaylor⟩ := h₁ d hd c B a hc hB ha trunc
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min rateT vh := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ lt_min hrateT hvh
  have hρT : ρ ≤ rateT := hρdef ▸ min_le_left _ _
  have hρv : ρ ≤ vh := hρdef ▸ min_le_right _ _
  obtain ⟨cstar, hcstar⟩ : ∃ cstar : ℝ, cstar = min (c/2) (min a (ρ/8)) := ⟨_, rfl⟩
  have hcs : 0 < cstar := hcstar ▸ lt_min (by positivity) (lt_min ha (by positivity))
  have hcsc : cstar ≤ c/2 := hcstar ▸ min_le_left _ _
  have hcsa : cstar ≤ a := hcstar ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcsρ : cstar ≤ ρ/8 := hcstar ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cstar, B+1, hcs, by linarith, fun csp hcsp => ?_⟩
  obtain ⟨L₀, hL₀, hTaylor⟩ := hTaylor csp hcsp
  refine ⟨L₀, hL₀, fun L hL h8 M M' p Cc ac hM hM' _ hCc hac => ?_⟩
  obtain ⟨CT, τT, hCT, hτT, hτT1, hTaylor⟩ := hTaylor L hL h8 M M' hM hM'
  have hL10 : 10 ≤ L := hL₀.trans hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  -- constants of the grid with block side L
  obtain ⟨Γ, Γ₂, hΓ, hΓ₂, hker⟩ := block_kernel hρ hcsρ L (by omega)
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = cstar / (L : ℝ)^2 := ⟨_, rfl⟩
  have hγ : 0 < γ := hγdef ▸ div_pos hcs (by positivity)
  have hrate : 0 < euclidRate (cstar / (L : ℝ)^2) (cstar / L) (B+1) := by
    unfold euclidRate
    exact lt_min (div_pos hcs hLr) (Real.sqrt_pos.mpr
      (div_pos (div_pos hcs (by positivity)) (by linarith)))
  obtain ⟨S0, hS0, hsite⟩ := graph_exp_mass hrate
  obtain ⟨β₀, hβ₀def⟩ : ∃ β₀ : ℝ, β₀ = min (c / (2 * (L:ℝ)^2 * Γ)) (1 / Γ₂) := ⟨_, rfl⟩
  have hβ₀ : 0 < β₀ := hβ₀def ▸ lt_min (div_pos hc (by positivity)) (div_pos one_pos hΓ₂)
  have hβ₀Γ : β₀ * Γ ≤ c / (2 * (L:ℝ)^2) := by
    have h0 : β₀ ≤ c / (2 * (L:ℝ)^2 * Γ) := hβ₀def ▸ min_le_left _ _
    have h2 := (le_div_iff₀ (show (0:ℝ) < 2 * (L:ℝ)^2 * Γ by positivity)).mp h0
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hβ₀Γ₂ : β₀ * Γ₂ ≤ 1 := (le_div_iff₀ hΓ₂).mp (hβ₀def ▸ min_le_right _ _)
  obtain ⟨Ea, hEa⟩ : ∃ Ea : ℝ, Ea = 4 * CompactMargins.expMass ac := ⟨_, rfl⟩
  have hE : 0 < Ea := hEa ▸ mul_pos (by norm_num) (CompactMargins.expMass_pos hac)
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ, K₀ = 4096 / γ := ⟨_, rfl⟩
  have hK₀ : 0 < K₀ := hK₀def ▸ div_pos (by norm_num) hγ
  obtain ⟨τ₀, hτ₀def⟩ : ∃ τ₀ : ℝ, τ₀ = min τT (min (1 / (CT+1)) (min (β₀ / (2*CT))
    (min (γ / (6 * K₀ * S0 * CT^2)) (1 / (16 * Cc * Ea * (1 + 2 * Ea)))))) := ⟨_, rfl⟩
  have hτ₀ : 0 < τ₀ := by
    rw [hτ₀def]
    refine lt_min hτT (lt_min (div_pos one_pos (by linarith))
      (lt_min (div_pos hβ₀ (by positivity)) (lt_min (div_pos hγ (by positivity))
        (div_pos one_pos (by positivity)))))
  refine ⟨τ₀, 1/200, hτ₀, by norm_num, by norm_num, ?_⟩
  intro tests htests hrad penCut wallCut j Ader Ch ch hCh hch
  have hτ : 0 < tests.τ := hrad.1
  have hττ₀ := hrad.2.1
  rw [hτ₀def] at hττ₀
  simp only [le_min_iff] at hττ₀
  obtain ⟨hτT', hτCT, hτβ, hτγ, hτc⟩ := hττ₀
  have hτ1 : tests.τ < 1 := hτT'.trans_lt hτT1
  obtain ⟨hCT2, hCT3⟩ := radius_facts hCT hτ hτ1.le hτCT hτβ
  have hsmall : 4096 / γ * S0 * CT^2 * tests.τ / γ ≤ 1/6 := by
    have h := (le_div_iff₀ (show (0:ℝ) < 6 * K₀ * S0 * CT^2 by positivity)).mp hτγ
    rw [← hK₀def, div_le_iff₀ hγ]
    linarith
  -- the site profiles and the chart
  obtain ⟨ηp, cp, Sp, hηp, hpen⟩ := penalty_hump htests penCut
  have hηw : ∀ m, Hump (wallSecond tests wallCut m) (tests.σ^2/2) (2 * tests.σ^2) :=
    wall_hump htests wallCut
  choose A hA0 hA using fun k : ℕ => wall_slope_bound htests wallCut (2 * (k:ℝ))
  obtain ⟨Mp, hMp0, hMp⟩ := site_second_bound (χ := radial) (d := d) hηp
  choose Mw hMw0 hMw using fun m => site_second_bound (χ := radial) (d := d) (hηw m)
  obtain ⟨K, hK, hK1, hK2⟩ := height_bounds (d := d) trunc hτ hτ1
  -- the strength threshold
  obtain ⟨b₀, hb₀def⟩ : ∃ b₀ : ℝ, b₀ = max 1 (max
      (-Real.log (min (β₀/2) 1 / (Ch * (4*K^2 + 2*K) + Ch * (2*K) + 1)) / ch)
      (max (6 * K₀ * d * S0 / tests.τ^2) (12 * K₀ / tests.τ^2))) := ⟨_, rfl⟩
  refine ⟨b₀, 2, Real.log 2 / (12 * K₀), hb₀def ▸ le_max_left _ _, two_pos,
    div_pos (Real.log_pos one_lt_two) (by positivity), momentC d γ S0 B A,
    momentC_pos hγ hS0.le hB.le hA0, ?_⟩
  intro g hgL D hDφ hDtests hDtrunc hDrad hDpen hDwall hDb hInput V₀ hV₀ V₁ hV₁ E₀ E₁
    hE₀ hE₁ t ht0 ht1 N
  have hgLr : (g.L : ℝ) = L := by rw [hgL]
  have hγg : cstar / (g.L : ℝ)^2 = γ := by rw [hgLr, hγdef]
  have hlegal : g.Legal := hInput.1
  have hbump : IsBump D.φ := hInput.2.1
  have hprec : D.Precision c B a := hInput.2.2.2.1
  have hquad : IsQuadratic c B csp D.incoming.K := hInput.2.2.2.2.1
  have hstep : Pred.StepRegular D.tests.τ csp D.b (fun _ => M) M' p D.incoming.U
    D.incoming.K := hInput.2.2.2.2.2.1
  have hbτ : (D.tests.τ^2)⁻¹ ≤ D.b := hInput.2.2.2.2.2.2.1
  have hbmax := hDb
  rw [hb₀def] at hbmax
  simp only [max_le_iff] at hbmax
  obtain ⟨hb1, hbh, hbt1, hbt2⟩ := hbmax
  have hτD : 0 < D.tests.τ := hDtests ▸ hτ
  have hτD1 : D.tests.τ < 1 := hDtests ▸ hτ1
  -- the Taylor bounds at both coarse fields
  have hfield : ∀ V ∈ chart (2 * D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      FieldData D V E ∧ SiteBounds (coreRem D V E) (CT * D.tests.τ^3)
        (fun x y => CT * D.tests.τ^2 * Real.exp (-ρ * siteDist (g.index x) (g.index y))) := by
    intro V hV E hE
    obtain ⟨hunit, hinside, hjet⟩ := hTaylor g hgL hlegal D hbump hDtrunc hτD
      (hDtests ▸ hτT') hbτ hprec hquad p hstep V hV E hE
    have hfd : FieldData D V E := ⟨hE, hτD, hτD1, hstep.1, hunit, hinside⟩
    exact ⟨hfd, core_siteBounds hfd hd0 hrateT.le hρT hCT.le hjet⟩
  have hres := data_estimates D hd0 (cstar := cstar) (S0 := S0) (A := A) (Mp := Mp) (Mw := Mw)
    hB ha hCc hac hCh hch hvh hρv hcs hcsc hcsa (hgLr ▸ hLr)
    (by rw [hgL]; exact hker g hlegal hgL)
    (fun x => by
      rw [hgLr]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hsite g.fine x)
      rw [show siteDist y x = siteDist x y from Bg.PathGeometry.dist_comm _ _])
    hS0 hβ₀ (by rw [hgLr]; exact hβ₀Γ) hβ₀Γ₂ hCT hτD hτD1 (by rw [hDtests]; exact hCT2)
    (by rw [hDtests]; exact hCT3) (by rw [hDtests, ← hEa]; exact hτc)
    (by rw [hγg, hDtests]; exact hsmall) hηp
    (fun s => (penExtension_congr hDtests hDpen s).trans (hpen s))
    (by rw [hDtests, hDwall]; exact hηw) hA0
    (by rw [hDtests, hDwall]; exact fun k m s h => hA k m s h) hMp0 hMw0
    (by rw [hDrad]; exact hMp) (by rw [hDtests, hDwall, hDrad]; exact hMw) hK
    (by rw [hDtrunc, hDtests]; exact hK1) (by rw [hDtrunc, hDtests]; exact hK2) hb1 hbh
    (by rw [hγg, hDtests, ← hK₀def]; exact hbt1) (by rw [hγg, hDtests, ← hK₀def]; exact hbt2)
    hInput hfield (by rw [hDtests]; exact hV₀) (by rw [hDtests]; exact hV₁) hE₀ hE₁ ht0 ht1 N
  rw [hγg, ← hK₀def, hDtests, hDwall, hDrad] at hres
  rw [← hγdef]
  exact hres

end SigmaModel
