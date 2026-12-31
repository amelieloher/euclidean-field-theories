module

public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.SpecificHeat.Moments
import Phi44Eps.Proofs.S1314.MassDerivative.Main
import Phi44Eps.Proofs.S1314.SpecificHeat.CutLower
import Phi44Eps.Proofs.S1314.SpecificHeat.Rows
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S9.Transfer.Values
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The rate of growth of the variance at one length

Paper `paper/phi44eps.tex`, Proposition 14.5, Steps 4 and 5 (lines 5388–5410), e.therm.both: `c τ_R² θ_R² R^{-(3-α)} ≤ E[J_R(h_R)²] ≤ C θ_R² R^{-(3-α)}` on large tori, the lower bound for `R ≥ C_g R_*`. So the integrand in the formula for the variance is
between two multiples of `R^{-3} θ_R² / R` (`exists_rates`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

/-- The integrand of the statement: `R^{-3} θ_{R_*,R}² / R`. -/
@[expose] noncomputable def heatRate (ε : ℝ) (g : ℝ≥0∞) (lam R₀ R : ℝ) : ℝ := R ^ (-(3 : ℝ)) * response ε g lam R R₀ ^ 2 / R

/-- The integrand in the formula for the variance per volume on the torus of side `n + 1`. -/
@[expose] noncomputable def torusRate (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) (R : ℝ) : ℝ := alphaExp ε * cutMass ε R / R * meanSq ε g lam R n

private theorem rate_eq {ε R : ℝ} (hR : 0 < R) (θ : ℝ) :
    alphaExp ε * cutMass ε R / R * (θ ^ 2 * (R ^ (-((3 - alphaExp ε) / 2))) ^ 2) = alphaExp ε / Real.Gamma (1 - alphaExp ε / 2) * (R ^ (-(3 : ℝ)) * θ ^ 2 / R) := by
  have h : R ^ (-(3 : ℝ)) = R ^ (-alphaExp ε) * (R ^ (-((3 - alphaExp ε) / 2))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  rw [h, cutMass]
  ring

/-- At least half of the mass of the row is in a ball. -/
private theorem half_mass {P C ε : ℝ} {g : ℝ≥0∞} {lam R L : ℝ} {v : Field} (h : IsLinearRow P C ε g lam R v) (hR : 0 < R) (hL : 1 ≤ L) (hLC : 4 * C ≤ L)
    (hχ : 9 / 10 * R ^ alphaExp ε ≤ cutChi ε g lam R) {s : Finset Site} (hs : ∀ y, siteNorm y ≤ P * L * R → y ∈ s) : R ^ alphaExp ε / 2 ≤ ∑ y ∈ s, v y := by
  classical
  have hp : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  have hL0 : 0 < L := by linarith
  have h1 : C * R ^ alphaExp ε / L ≤ R ^ alphaExp ε / 4 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    nlinarith
  have h2 : cutChi ε g lam R ≤ ∑ y ∈ s, v y + R ^ alphaExp ε / 4 := by
    refine le_of_tendsto h.hasSum ?_
    filter_upwards [eventually_ge_atTop s] with T hT
    rw [← sum_sdiff hT, add_comm]
    refine add_le_add_right ((h.tail L hL (T \ s) fun y hy => ?_).trans h1) _
    by_contra h3
    exact (mem_sdiff.1 hy).2 (hs y (not_lt.1 h3))
  linarith

/-- In terms of `χ_R`: the running mass is near one. -/
private theorem chi_ge {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam R : ℝ} (hR : 0 < R) (hy : |runningMass ε g lam R - 1| ≤ 1 / 10) : 9 / 10 * R ^ alphaExp ε ≤ cutChi ε g lam R := by
  have h0 : 0 ≤ cutChi ε g lam R := ENNReal.toReal_nonneg
  have h1 := mul_le_mul_of_nonneg_right (ToIsing.cutMass_le hε hR) h0
  have h2 : 9 / 10 ≤ cutMass ε R * cutChi ε g lam R := by
    have := (abs_le.1 hy).1
    rw [runningMass] at this
    linarith
  have h3 : 9 / 10 ≤ R ^ (-alphaExp ε) * cutChi ε g lam R := h2.trans h1
  have hp : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  rw [Real.rpow_neg hR.le, inv_mul_eq_div, le_div_iff₀ hp] at h3
  exact h3

/-- The factor of `t` in the mass `λ_t`. -/
private noncomputable def massFactor (g : ℝ≥0∞) : ℝ := open Classical in if g = ⊤ then 1 else 1 + g.toReal

private theorem massFactor_pos (g : ℝ≥0∞) : 0 < massFactor g := by
  unfold massFactor
  split_ifs <;> positivity

/-- The response to the mass is at least a multiple of `θ`, where the multiple depends on `g`. -/
private theorem exists_jetResponse_ge (h2 : Phi44Eps.SourceFunctionals.Stmt) : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ c > (0 : ℝ), ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ g : ℝ≥0∞, 0 < g → ∀ t lam : ℝ, lam = nearCriticalMass ε g t → IsFerroParam g (-lam) → ∀ R R₁ : ℝ, K.Rstar ≤ R → R < R₁ → WeakOn K ε g lam (Set.Ico K.Rstar R₁) →
      0 < response ε g lam R K.Rstar ∧ c / massFactor g ≤ jetResponse ε g lam R (massJet ε g lam R) / response ε g lam R K.Rstar := by
  filter_upwards [h2, massDerivative] with Cw k1 k2
  refine (k1.and k2).mono fun K _ ⟨⟨ε₁, hε₁, H1⟩, c, C, hc, ε₂, hε₂, H2⟩ => ⟨c, hc, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' g hg t lam hlam hgp R R₁ hR hR₁ hw => ?_⟩
  obtain ⟨-, -, H3⟩ := H1 ε hε (hε'.trans_le (min_le_left _ _)) g lam hgp K.Rstar R₁ le_rfl (hR.trans_lt hR₁) hw
  obtain ⟨-, hθ, -, -, -, hd⟩ := H3 R ⟨hR, hR₁⟩
  subst hlam
  obtain ⟨-, D, hD, hD1, -⟩ := H2 ε hε (hε'.trans_le (min_le_right _ _)) g hg t R hR fun r hr => hw r ⟨hr.1, hr.2.trans_lt hR₁⟩
  refine ⟨hθ, ?_⟩
  have hm : HasDerivAt (nearCriticalMass ε g) (massFactor g) t := by
    have e : nearCriticalMass ε g = fun s => criticalMass ε g + massFactor g * s := by
      funext s
      rw [nearCriticalMass, massFactor]
    rw [e]
    simpa using ((hasDerivAt_id t).const_mul (massFactor g)).const_add (criticalMass ε g)
  have e := hD.unique (hd.comp t hm)
  have h3 := massFactor_pos g
  rw [div_le_div_iff₀ h3 hθ]
  nlinarith

private theorem siteNorm_sub (x y : Site) : siteNorm (x - y) ≤ siteNorm x + siteNorm y := by
  have h := Sources.siteNorm_add_le x (-y)
  rwa [← sub_eq_add_neg, show siteNorm (-y) = siteNorm y by simpa using Sources.siteNorm_sub_comm 0 y] at h

private theorem rpow_square {ε R : ℝ} (hR : 0 < R) : R ^ (-(3 + alphaExp ε)) * (R ^ alphaExp ε) ^ 2 = (R ^ (-((3 - alphaExp ε) / 2))) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  congr 1
  push_cast
  ring

/-- The square of the error. -/
private theorem error_sq {Z C G M x w c₀ τ τ₀ q : ℝ} (hZ : 0 ≤ Z) (hc₀ : 0 < c₀) (h1 : Z * C ^ 2 * G ^ 2 ≤ c₀ / 32) (h2 : Z * M ^ 2 * w ^ 2 ≤ c₀ / 32 * τ₀ ^ 2) (hx : 0 ≤ x) (hxw : x ≤ w)
    (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ ≤ τ) (hq : q = |τ| * C * G + M * x) : Z * q ^ 2 ≤ c₀ / 8 * τ ^ 2 := by
  have e1 : q ^ 2 ≤ 2 * (τ ^ 2 * C ^ 2 * G ^ 2 + M ^ 2 * x ^ 2) := by
    have h3 := add_sq_le (a := |τ| * C * G) (b := M * x)
    rw [hq]
    refine h3.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, mul_pow, sq_abs]
  have e3 : Z * M ^ 2 * x ^ 2 ≤ c₀ / 32 * τ ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxw 2) (by positivity)).trans (h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀ hτ 2) (by positivity)))
  have e4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg τ)
  have e5 := mul_le_mul_of_nonneg_left e1 hZ
  linarith

/-- The main term less the error. -/
private theorem lower_algebra {c₀ Z U W τ τ₀ θ ρ q T r S x : ℝ} (hc₀ : 0 < c₀) (hZ : Z = 8 * U ^ 2 * W) (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ ≤ τ) (hq : Z * q ^ 2 ≤ c₀ / 8 * τ ^ 2) (hT : 0 ≤ T) (hr : 0 ≤ r)
    (hS : T / 2 ≤ S) (hTr : r * T ^ 2 = ρ ^ 2) (hx : (θ * τ) ^ 2 * (c₀ * r * S ^ 2) / 2 - (U * (θ * ρ * q) + U * (θ * ρ * q)) ^ 2 * W ≤ x) : c₀ / 16 * τ₀ ^ 2 * (θ ^ 2 * ρ ^ 2) ≤ x := by
  have hmain : c₀ / 8 * τ ^ 2 * (θ ^ 2 * ρ ^ 2) ≤ (θ * τ) ^ 2 * (c₀ * r * S ^ 2) / 2 := by
    calc c₀ / 8 * τ ^ 2 * (θ ^ 2 * ρ ^ 2) = (θ * τ) ^ 2 * (c₀ * r) / 2 * (T / 2) ^ 2 := by rw [← hTr]; ring
      _ ≤ (θ * τ) ^ 2 * (c₀ * r) / 2 * S ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS 2) (by positivity)
      _ = _ := by ring
  have herr : (U * (θ * ρ * q) + U * (θ * ρ * q)) ^ 2 * W ≤ c₀ / 16 * τ ^ 2 * (θ ^ 2 * ρ ^ 2) := by
    calc (U * (θ * ρ * q) + U * (θ * ρ * q)) ^ 2 * W = Z * q ^ 2 / 2 * (θ ^ 2 * ρ ^ 2) := by rw [hZ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e1 : c₀ / 16 * τ₀ ^ 2 * (θ ^ 2 * ρ ^ 2) ≤ c₀ / 16 * τ ^ 2 * (θ ^ 2 * ρ ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀ hτ 2) (by positivity)) (by positivity)
  linarith

/-- **The rates at one length.** -/
theorem exists_rates (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.MassJetAtStart.Stmt) (h4 : Phi44Eps.ResponseAtSources.Stmt) :
    ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ A > (0 : ℝ), ∃ εstar > (0 : ℝ), ∀ g : ℝ≥0∞, 0 < g → ∃ a > (0 : ℝ), ∃ Cg : ℝ, 1 ≤ Cg ∧
      ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ t lam : ℝ, lam = nearCriticalMass ε g t → IsFerroParam g (-lam) → criticalMass ε g < lam → chiTop ε g lam ⊤ < ⊤ →
        ∀ R R₁ : ℝ, K.Rstar ≤ R → R < R₁ → WeakOn K ε g lam (Set.Ico K.Rstar R₁) →
          (∀ᶠ n : ℕ in atTop, torusRate ε g lam n R ≤ A * heatRate ε g lam K.Rstar R) ∧
          (Cg * K.Rstar ≤ R → ∀ᶠ n : ℕ in atTop, a * heatRate ε g lam K.Rstar R ≤ torusRate ε g lam n R) := by
  obtain ⟨m, hm, MΓ, hMΓ, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  obtain ⟨D, Cm, hD, hCm, HM⟩ := exists_meanSq
  filter_upwards [exists_row h1 h2 h3 h4, exists_jetResponse_ge h2] with Cw ⟨P, c, C, hP, hc, hC, k1⟩ k2
  set L := max 1 (4 * C) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have ha0 : 0 < 2 * (P * L) := by positivity
  obtain ⟨c₀, hc₀, R₂, hR₂, HK⟩ := exists_cutKernel_lower ha0
  set Z := 8 * (D ^ 122) ^ 2 * Cm (122 * 2) with hZ
  have hZ0 : 0 ≤ Z := by have := hCm (122 * 2); positivity
  have hG0 : 0 < min 1 (c₀ / (32 * (Z * C ^ 2 + 1))) := lt_min one_pos (by positivity)
  refine ((forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => min 1 (c₀ / (32 * (Z * C ^ 2 + 1)))) (fun _ _ => hG0) fun _ _ => max 2 R₂).and (k1.and k2)).mono
    fun K _ ⟨⟨⟨hδ, hδ'⟩, ⟨hgw, hgw'⟩, hRs⟩, ⟨M, hM, ε₁, hε₁, H1⟩, cD, hcD, ε₂, hε₂, H2⟩ => ?_
  have hRs2 : 2 ≤ K.Rstar := (le_max_left _ _).trans hRs
  have hgw2 : Z * C ^ 2 * K.gw ^ 2 ≤ c₀ / 32 := by
    have e1 : K.gw ^ 2 ≤ c₀ / (32 * (Z * C ^ 2 + 1)) := by
      have := hgw'.trans (min_le_left _ _)
      have := hgw'.trans (min_le_right _ _)
      nlinarith
    calc Z * C ^ 2 * K.gw ^ 2 ≤ (Z * C ^ 2 + 1) * (c₀ / (32 * (Z * C ^ 2 + 1))) := mul_le_mul (by linarith) e1 (sq_nonneg _) (by positivity)
      _ = c₀ / 32 := by field_simp
  have hD0 : 0 < D := by linarith
  refine ⟨2 / m * ((2 * (D ^ 40 * M)) ^ 2 * Cm (40 * 2) + 1), by have := hCm (40 * 2); positivity, min (1 / 10) (min ε₁ ε₂), by positivity, fun g hg => ?_⟩
  set τ₀ := cD / massFactor g with hτ₀
  have hτ₀0 : 0 < τ₀ := div_pos hcD (massFactor_pos g)
  obtain ⟨Cg, hCg1, hCg⟩ : ∃ Cg : ℝ, 1 ≤ Cg ∧ Z * M ^ 2 * (Cg ^ (-c)) ^ 2 ≤ c₀ / 32 * τ₀ ^ 2 := by
    have e1 : Tendsto (fun x : ℝ => Z * M ^ 2 * (x ^ (-c)) ^ 2) atTop (𝓝 (Z * M ^ 2 * 0 ^ 2)) := ((tendsto_rpow_neg_atTop hc).pow 2).const_mul _
    rw [zero_pow two_ne_zero, mul_zero] at e1
    obtain ⟨x, hx1, hx2⟩ := ((e1.eventually_le_const (by positivity : 0 < c₀ / 32 * τ₀ ^ 2)).and (eventually_ge_atTop 1)).exists
    exact ⟨x, hx2, hx1⟩
  refine ⟨1 / MΓ * (c₀ / 16 * τ₀ ^ 2), by positivity, Cg, hCg1, fun ε hε hε' t lam hlam hgp hcrit hχ R R₁ hR hR₁ hw => ?_⟩
  have hε1 : ε < 1 / 10 := hε'.trans_le (min_le_left _ _)
  have hε2 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.le, by linarith⟩
  have hα : 3 / 2 ≤ alphaExp ε ∧ alphaExp ε ≤ 8 / 5 := by rw [alphaExp]; constructor <;> linarith
  obtain ⟨g1, g2⟩ := hΓ (1 - alphaExp ε / 2) ⟨by linarith, by linarith⟩
  have hΓ0 : 0 < Real.Gamma (1 - alphaExp ε / 2) := hm.trans_le g1
  obtain ⟨hτM, v, hv, hrow⟩ := H1 ε hε (hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) g lam hgp R R₁ hR hR₁ hw
  obtain ⟨hθ, hτ⟩ := H2 ε hε (hε'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) g hg t lam hlam hgp R R₁ hR hR₁ hw
  set θ := response ε g lam R K.Rstar with hθdef
  set τ := jetResponse ε g lam R (massJet ε g lam R) / θ with hτdef
  set ρ := R ^ (-((3 - alphaExp ε) / 2)) with hρdef
  have hR2 : 2 ≤ R := hRs2.trans hR
  have hR0 : 0 < R := by linarith
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hR0 _
  have hτ0 : 0 < τ := hτ₀0.trans_le hτ
  obtain ⟨M1, M2, -⟩ := HM hε2 hgp hcrit hχ
  have hrate : 0 ≤ alphaExp ε * cutMass ε R / R := div_nonneg (mul_nonneg (by linarith) (div_nonneg (Real.rpow_nonneg hR0.le _) hΓ0.le)) hR0.le
  have hheat : 0 ≤ heatRate ε g lam K.Rstar R := by
    rw [heatRate]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hR0.le _) (sq_nonneg _)) hR0.le
  have hconv (E : ℝ) : alphaExp ε * cutMass ε R / R * (E * (θ ^ 2 * ρ ^ 2)) = alphaExp ε / Real.Gamma (1 - alphaExp ε / 2) * E * heatRate ε g lam K.Rstar R := by
    have := rate_eq (ε := ε) hR0 θ
    rw [heatRate, ← hθdef]
    linear_combination E * this
  constructor
  · have hQ : 0 < D ^ 40 * (M * θ * ρ) := by positivity
    filter_upwards [M1 hR2 (by positivity) (by norm_num) (fun f hf => (hrow f hf).1) hQ] with n hn
    have e1 : meanSq ε g lam R n ≤ ((2 * (D ^ 40 * M)) ^ 2 * Cm (40 * 2)) * (θ ^ 2 * ρ ^ 2) := hn.trans (le_of_eq (by ring))
    refine (mul_le_mul_of_nonneg_left e1 hrate).trans ?_
    rw [hconv]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (by linarith) (by have := hCm (40 * 2); positivity) (by positivity)) hheat
    exact div_le_div₀ (by norm_num) (by linarith) hm g1
  · intro hRg
    set q := |τ| * C * K.gw + M * (K.Rstar / R) ^ c with hq
    have hRR : 0 < K.Rstar / R := div_pos (by linarith) hR0
    have hq0 : 0 < q := by
      have : 0 < (K.Rstar / R) ^ c := Real.rpow_pos_of_pos hRR _
      positivity
    have hy : |runningMass ε g lam R - 1| ≤ 1 / 10 := (hw R ⟨hR, hR₁⟩).mass.trans hδ'
    set s := (Transfer.finite_sites (P * L * R)).toFinset with hs
    have hsm (y : Site) : y ∈ s ↔ siteNorm y ≤ P * L * R := by rw [hs, Set.Finite.mem_toFinset]; rfl
    have hhalf := half_mass hv hR0 hL1 (le_max_right _ _) (chi_ge hε2 hR0 hy) fun y hy => (hsm y).2 hy
    have hker (N : ℕ) [NeZero N] : ∀ y ∈ s, ∀ y' ∈ s, c₀ * R ^ (-(3 + alphaExp ε)) ≤ torusCutKernel N ε R (torusProj N (y - y')) := fun y hy y' hy' => by
      refine (HK ε hε2 R (((le_max_right _ _).trans hRs).trans hR) (y - y') ?_).2 N
      refine (siteNorm_sub y y').trans ?_
      linarith [(hsm y).1 hy, (hsm y').1 hy']
    have hQ : 0 < D ^ 122 * (θ * ρ * q) := by positivity
    filter_upwards [M2 hR2 (by positivity) (by norm_num) hv.hasSum.summable hv.nonneg hker (fun f hf => (hrow f hf).2) hQ] with n hn
    have e2 : (K.Rstar / R) ^ c ≤ Cg ^ (-c) := by
      rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
      refine Real.rpow_le_rpow hRR.le ?_ hc.le
      rw [div_le_iff₀ hR0, inv_mul_eq_div, le_div_iff₀ (by linarith), mul_comm]
      exact hRg
    have hq2 := error_sq hZ0 hc₀ hgw2 hCg (Real.rpow_nonneg hRR.le _) e2 hτ₀0.le hτ hq
    have hlow := lower_algebra hc₀ hZ hτ₀0.le hτ hq2 (Real.rpow_nonneg hR0.le (alphaExp ε)) (Real.rpow_nonneg hR0.le _) hhalf (rpow_square hR0) hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hrate)
    rw [hconv]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hheat
    exact div_le_div₀ (by linarith) (by linarith) hΓ0 g2

end Phi44Eps.Proofs.SpecificHeat
