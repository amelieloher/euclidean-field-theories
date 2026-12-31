module

public import Phi44Eps.Statements.S1314.GrowthRate
public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1314.GrowthRate.Basic

/-!
# Responses multiply

Paper `paper/phi44eps.tex`, lines 5244–5254 (e.therm.product). Lemma 14.3 is applied to `T_R = E_{R,h}[𝓑_{r₀}]/(M θ_{r₀,r})`, `R ≥ r`, where `M ≥ 1` is the constant of Proposition 14.2: at the length `r` it is
`F_{r₀,r}/M`. Then `ϑ_R = θ_{r₀,R}/(M θ_{r₀,r} θ_{r,R})` and `ϑ_r = 1/(M θ_{r,r})`. This gives the formula for `R < R₁`, if the law is weak on `[R_*,R₁)`. The closed end `R = R₁` follows by continuity in `R`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace GrowthRate

/-- The quotient minus one is a multiple of `ϑ_R - ϑ_r`. -/
private theorem abs_quotient_sub_le {M a b c d C₀ C₁ G : ℝ} (hM : 1 ≤ M) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hC : d ≤ C₀) (hG : 0 ≤ G)
    (h : |(M * a)⁻¹ * c / b - (M * a)⁻¹ * a / d| ≤ C₁ * G) : |c / (a * b / d) - 1| ≤ M * C₀ * |C₁| * G := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have e : c / (a * b / d) - 1 = M * d * ((M * a)⁻¹ * c / b - (M * a)⁻¹ * a / d) := by field_simp
  rw [e, abs_mul, abs_of_pos (mul_pos hM0 hd), mul_assoc _ |C₁|]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hC hM0.le) (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hG)) (abs_nonneg _) (mul_nonneg hM0.le (hd.le.trans hC))

/-- The formula for the lengths `R < R₁`, if the law is weak on `[R_*,R₁)`. -/
private theorem product_open (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.ResponseAtSources.Stmt) :
    ∀ᶠ Cw : ℝ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ),
      ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r₀ r R R₁ : ℝ, K.Rstar ≤ r₀ → r₀ ≤ r → r ≤ R → R < R₁ →
        WeakOn K ε g lam (Ico K.Rstar R₁) → ∀ G : ℝ, (∀ r' ∈ Icc r R, runningCoupling ε g lam r' ≤ G) →
          |response ε g lam R r₀ / (response ε g lam r r₀ * response ε g lam R r / response ε g lam r r) - 1| ≤ C * G := by
  filter_upwards [h1, h2, h3, exists_response] with Cw h1 h2 h3 h4
  obtain ⟨_, C₁, _, h1⟩ := h1
  obtain ⟨C₃, h3⟩ := h3
  obtain ⟨_, _, C₀, h4⟩ := h4
  refine ⟨max 1 C₃ * |C₀| * |C₁|, by positivity, ((h1.and h2).and (h3.and h4)).mono ?_⟩
  rintro K - ⟨⟨⟨e₁, he₁, h1⟩, e₂, he₂, h2⟩, ⟨e₃, he₃, h3⟩, e₄, he₄, h4⟩
  refine ⟨min (min e₁ e₂) (min e₃ e₄), by positivity, fun ε h0 hε g lam hgb r₀ r R R₁ hr₀ hr hrR hR hw G hG => ?_⟩
  simp only [lt_min_iff] at hε
  have hrs : K.Rstar ≤ r := hr₀.trans hr
  obtain ⟨s1, -, s2⟩ := h2 ε h0 hε.1.2 g lam hgb r₀ R₁ hr₀ (hr.trans_lt (hrR.trans_lt hR)) hw
  have hθ : ∀ ρ ∈ Ico r₀ R₁, jetResponse ε g lam ρ (insertionJet ε g lam ρ r₀) = response ε g lam ρ r₀ := by
    intro ρ hρ
    obtain ⟨-, k1, -, k2, -⟩ := s2 ρ hρ
    rw [jetResponse_responseJet] at k2
    exact (div_eq_one_iff_eq k1.ne').1 k2
  obtain ⟨p1, -, -, -⟩ := h4 ε h0 hε.2.2 g lam hgb r₀ r hr₀ hr fun x hx => hw x ⟨hr₀.trans hx.1, hx.2.trans_lt (hrR.trans_lt hR)⟩
  obtain ⟨p2, -, -, -⟩ := h4 ε h0 hε.2.2 g lam hgb r R hrs hrR fun x hx => hw x ⟨hrs.trans hx.1, hx.2.trans_lt hR⟩
  obtain ⟨p3, p4, -, ⟨-, p5⟩, -⟩ := h4 ε h0 hε.2.2 g lam hgb r r hrs le_rfl fun x hx => hw x ⟨hrs.trans hx.1, hx.2.trans_lt (hrR.trans_lt hR)⟩
  obtain ⟨q1, q2⟩ := h3 ε h0 hε.2.1 g lam hgb r₀ r R₁ hr₀ hr (hrR.trans_lt hR) hw
  have hM : 1 ≤ max 1 C₃ := le_max_left _ _
  have hM0 : 0 < max 1 C₃ := one_pos.trans_le hM
  set M := max 1 C₃ with hMdef
  have hMC : M⁻¹ * C₃ ≤ 1 := by
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact le_max_right _ _
  have hG0 : 0 ≤ G := p4.le.trans (hG r ⟨le_rfl, hrR⟩)
  -- the function of the lemma
  have eT : (fun l h q => (M * response ε g lam r r₀)⁻¹ * insertionJet ε g lam r r₀ l h q) = fun l h q => M⁻¹ * responseJet ε g lam r r₀ l h q := by
    funext l h q
    rw [responseJet]
    field_simp
  have eN : ∀ l, jetNorm ε r (fun l h q => (M * response ε g lam r r₀)⁻¹ * insertionJet ε g lam r r₀ l h q) l =
      ENNReal.ofReal M⁻¹ * jetNorm ε r (responseJet ε g lam r r₀) l := by
    intro l
    rw [eT, jetNorm_mul, abs_of_pos (inv_pos.2 hM0)]
  obtain ⟨-, k⟩ := h1 ε h0 hε.1.1 g lam hgb r R₁ hrs (hrR.trans_lt hR) hw _ (isSourceSolution_mul s1 hr (M * response ε g lam r r₀)⁻¹)
    (fun j hj => by
      rw [eN]
      refine (mul_le_mul_right (q1 j hj) _).trans ?_
      rw [← ENNReal.ofReal_mul (inv_pos.2 hM0).le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hMC)
    (fun ρ => jetResponse ε g lam ρ (fun l h q => (M * response ε g lam r r₀)⁻¹ * insertionJet ε g lam ρ r₀ l h q) / response ε g lam ρ r) fun _ => rfl
  have k := k (by
    rw [eN, eN, ← mul_add]
    refine (mul_le_mul_right q2 _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 hM0).le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left p4.le hMC)) R ⟨hrR, hR⟩ G hG
  simp only [jetResponse_mul, hθ R ⟨hr.trans hrR, hR⟩, hθ r ⟨hr, hrR.trans_lt hR⟩] at k
  exact abs_quotient_sub_le hM p1 p2 p3 (p5.trans (le_abs_self _)) hG0 k

end GrowthRate

open Phi44Eps.Proofs.GrowthRate

/-- **Responses multiply** (e.therm.product, line 5250). -/
theorem responseProduct_of (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.ResponseAtSources.Stmt)
    (_h4 : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) (_h5 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) : Phi44Eps.ResponseProduct.Stmt := by
  filter_upwards [product_open h1 h2 h3, exists_response] with Cw hp hq
  obtain ⟨C, hC, hp⟩ := hp
  obtain ⟨_, _, _, hq⟩ := hq
  refine ⟨C, (hp.and hq).mono ?_⟩
  rintro K - ⟨⟨e₁, he₁, hp⟩, e₂, he₂, hq⟩
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ε h0 hε g lam hgb r₀ r R hr₀ hr hrR hw => ?_⟩
  have hrs : K.Rstar ≤ r := hr₀.trans hr
  have Q := hq ε h0 (hε.trans_le (min_le_right _ _)) g lam hgb
  have W : ∀ {a b : ℝ}, K.Rstar ≤ a → b ≤ R → WeakOn K ε g lam (Icc a b) := fun ha hb x hx => hw x ⟨ha.trans hx.1, hx.2.trans hb⟩
  have p1 := (Q r₀ r hr₀ hr (W hr₀ hrR)).1
  have p2 := (Q r R hrs hrR (W hrs le_rfl)).1
  have p3 := Q r r hrs le_rfl (W hrs hrR)
  refine ⟨p1, p2, p3.1, fun G hG => ?_⟩
  have hG0 : 0 ≤ G := p3.2.1.le.trans (hG r ⟨le_rfl, hrR⟩)
  rcases hrR.eq_or_lt with rfl | hlt
  · rw [mul_div_assoc, div_self p3.1.ne', mul_one, div_self p1.ne', sub_self, abs_zero]
    positivity
  -- the closed end, by continuity
  have hcont : ∀ s, K.Rstar ≤ s → s ≤ r → Tendsto (fun ρ => response ε g lam ρ s) (𝓝[<] R) (𝓝 (response ε g lam R s)) := by
    intro s hs hsr
    obtain ⟨u1, -, -, -, u2, -⟩ := Q s R hs (hsr.trans hrR) (W hs le_rfl)
    have u3 := (Real.continuous_exp.tendsto _).comp (u2.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R)))
    rw [Real.exp_log u1] at u3
    refine u3.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with ρ hρ
    exact Real.exp_log (Q s ρ hs (hsr.trans hρ.1.le) (W hs hρ.2.le)).1
  have hlim := (((hcont r₀ hr₀ hr).div (((hcont r hrs le_rfl).const_mul (response ε g lam r r₀)).div_const (response ε g lam r r))
    (div_pos (mul_pos p1 p2) p3.1).ne').sub_const 1).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with ρ hρ
  exact hp ε h0 (hε.trans_le (min_le_left _ _)) g lam hgb r₀ r ρ R hr₀ hr hρ.1.le hρ.2 (fun x hx => hw x ⟨hx.1, hx.2.le⟩) G fun r' hr' => hG r' ⟨hr'.1, hr'.2.trans hρ.2.le⟩

end Phi44Eps.Proofs
