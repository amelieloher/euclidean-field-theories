module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.SpecificHeat.MassRow
public import Phi44Eps.Proofs.S1314.SpecificHeat.Converge
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S1314.MassDerivative.Start
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingError
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingRow
import Phi44Eps.Proofs.S1314.SpecificHeat.MassRowIsing
import Phi44Eps.Proofs.S1314.SpecificHeat.RowFinite
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.Transfer.LogZControl

/-!
# The row of the energy on `ℤ³`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5381–5418). For every `0 < g ≤ ∞` the row of the energy is `∂T_R(h)[w_R]`, `T_R = -∂_λ log Z_R`; in the Ising model with an error that is smaller than `θ_{R_*,R}R^{-(3-α)/2}` by a power of
`R_*/R`, since `θ_{R_*,R} ≥ cR/R_*` and `(3-α)/2 < 1`. So the bounds of `exists_massRow` hold for the row of the energy (`exists_row`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

/-- `1 ≤ C θ R^{-(3-α)/2} (R_*/R)^{c}` for `c ≤ 1/4`. -/
private theorem one_le_size {ε R Rs c₀ c θ : ℝ} (hε : 0 ≤ ε) (hRs : 1 ≤ Rs) (hR : Rs ≤ R) (hc₀ : 0 < c₀) (hc : c ≤ 1 / 4) (hθ : c₀ * (R / Rs) ≤ θ) :
    1 ≤ Rs / c₀ * (θ * R ^ (-((3 - alphaExp ε) / 2)) * (Rs / R) ^ c) := by
  have hR0 : 0 < R := by linarith
  have hRs0 : 0 < Rs := by linarith
  have hq : 1 ≤ R / Rs := by rwa [one_le_div hRs0]
  have hq0 : 0 < R / Rs := by linarith
  have h1 : (Rs / R) ^ (1 / 4 : ℝ) ≤ (Rs / R) ^ c := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rwa [div_le_one hR0]) hc
  have h2 : R ^ (-(3 / 4) : ℝ) ≤ R ^ (-((3 - alphaExp ε) / 2)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [alphaExp]; linarith)
  have h3 : (Rs / R) ^ (1 / 4 : ℝ) = (R / Rs) ^ (-(1 / 4) : ℝ) := by rw [Real.rpow_neg hq0.le, ← Real.inv_rpow hq0.le, inv_div]
  have h4 : R ^ (-(3 / 4) : ℝ) = (R / Rs) ^ (-(3 / 4) : ℝ) * Rs ^ (-(3 / 4) : ℝ) := by rw [← Real.mul_rpow hq0.le hRs0.le, div_mul_cancel₀ _ hRs0.ne']
  have h5 : (R / Rs) * ((R / Rs) ^ (-(3 / 4) : ℝ) * (R / Rs) ^ (-(1 / 4) : ℝ)) = 1 := by
    rw [← Real.rpow_add hq0, show (-(3 / 4) + -(1 / 4) : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hq0.ne']
  have h6 : 1 ≤ Rs * Rs ^ (-(3 / 4) : ℝ) := by
    calc (1 : ℝ) ≤ Rs ^ (1 / 4 : ℝ) := Real.one_le_rpow hRs (by norm_num)
      _ = Rs ^ (1 : ℝ) * Rs ^ (-(3 / 4) : ℝ) := by rw [← Real.rpow_add hRs0]; norm_num
      _ = _ := by rw [Real.rpow_one]
  calc 1 ≤ Rs * Rs ^ (-(3 / 4) : ℝ) := h6
    _ = Rs / c₀ * (c₀ * (R / Rs) * R ^ (-(3 / 4) : ℝ) * (Rs / R) ^ (1 / 4 : ℝ)) := by
        rw [h3, h4]
        calc Rs * Rs ^ (-(3 / 4) : ℝ) = Rs * Rs ^ (-(3 / 4) : ℝ) * ((R / Rs) * ((R / Rs) ^ (-(3 / 4) : ℝ) * (R / Rs) ^ (-(1 / 4) : ℝ))) := by rw [h5, mul_one]
          _ = Rs / c₀ * c₀ * (Rs ^ (-(3 / 4) : ℝ) * ((R / Rs) * ((R / Rs) ^ (-(3 / 4) : ℝ) * (R / Rs) ^ (-(1 / 4) : ℝ)))) := by rw [div_mul_cancel₀ _ hc₀.ne']; ring
          _ = _ := by ring
    _ ≤ _ := by
        have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
        have hx : 0 ≤ (Rs / R) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
        have hy : 0 ≤ R ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hR0.le _
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hθ h2 hy hθ0) h1 hx (mul_nonneg hθ0 (hy.trans h2))) (by positivity)

private theorem exp_cut {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {k : Field} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hk : IsSource k) :
    HasExpMoments (cutLaw ε g lam R k) := by
  have h := (arbitraryFieldLattice ε hε g lam (ENNReal.ofReal R) k hg (ENNReal.ofReal_pos.2 hR) (.inr ⟨ENNReal.ofReal_lt_top, by rwa [chiTop_ofReal ε g lam hR], hk.choose, 1, hk.choose_spec⟩)).2.1
  have e : cutLawTop ε g lam (ENNReal.ofReal R) k = cutLaw ε g lam R k := by simp [cutLawTop, cutLaw, cutKernelTop, ENNReal.toReal_ofReal hR.le]
  rwa [e] at h

/-- **The row of the energy on `ℤ³`.** `P`, `c` and `C` are chosen before `δ`, `g_w` and `R_*`, but not `M`. -/
theorem exists_row (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.MassJetAtStart.Stmt) (h4 : Phi44Eps.ResponseAtSources.Stmt) :
    ∀ᶠ Cw : ℝ in atTop, ∃ P c C : ℝ, 0 < P ∧ 0 < c ∧ 0 ≤ C ∧ ForStaticConstants Cw fun K => ∃ M : ℝ, 1 ≤ M ∧ ∃ εstar > (0 : ℝ),
      ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R R₁ : ℝ, K.Rstar ≤ R → R < R₁ → WeakOn K ε g lam (Set.Ico K.Rstar R₁) →
        |jetResponse ε g lam R (massJet ε g lam R) / response ε g lam R K.Rstar| ≤ M ∧
        ∃ v : Field, IsLinearRow P C ε g lam R v ∧ ∀ f : Space → ℝ, IsC2Source f →
          |latticeRow ε g lam R (unitSource ε R f)| ≤ M * response ε g lam R K.Rstar * R ^ (-((3 - alphaExp ε) / 2)) * (1 + c2Amplitude f 0) ^ 40 ∧
          |latticeRow ε g lam R (unitSource ε R f) - response ε g lam R K.Rstar * (jetResponse ε g lam R (massJet ε g lam R) / response ε g lam R K.Rstar) * ∑' y, unitSource ε R f y * v y| ≤
            response ε g lam R K.Rstar * R ^ (-((3 - alphaExp ε) / 2)) *
              (|jetResponse ε g lam R (massJet ε g lam R) / response ε g lam R K.Rstar| * C * K.gw + M * (K.Rstar / R) ^ c) * (1 + c2Amplitude f 0) ^ 122 := by
  obtain ⟨_, hm₀, Γ₀, hΓ₀, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  filter_upwards [exists_massRow h1 h2 h3 h4, h3, GrowthRate.exists_response] with Cw h h3 h5
  obtain ⟨P, c, C, hP, hc, hC, h⟩ := h
  obtain ⟨c₀, hc₀, C₀, h5⟩ := h5
  refine ⟨P, min c (1 / 4), C, hP, lt_min hc (by norm_num), hC, ((h.and h3).and (h5.and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 2))).mono ?_⟩
  rintro K hKCw ⟨⟨⟨M, hM, e₁, he₁, h⟩, _, e₂, he₂, h3⟩, ⟨e₃, he₃, h5⟩, ⟨-, hδ⟩, ⟨hgw0, -⟩, hK2⟩
  have hK1 : 1 ≤ K.Rstar := by linarith
  have hKR : 0 < K.Rstar := by linarith
  obtain ⟨cb, hcb, Cb, hCb, hspin⟩ := MassDerivative.exists_spin_bounds hK1 K.Cw
  obtain ⟨E, hE, hising⟩ := exists_ising_error (le_max_right K.Cw 0) (2 * Γ₀) (by positivity)
  set M₂ := cb⁻¹ * (1 + √Cb) * E * (K.Rstar / c₀) with hM₂
  have hM₂0 : 0 ≤ M₂ := by positivity
  have hM0 : 0 < M := by linarith
  refine ⟨(C + 1) * M + M₂, by nlinarith, min (min e₁ e₂) (min e₃ (1 / 10)), by positivity, fun ε h0 hε g lam hg R R₁ hR hR₁ hw => ?_⟩
  simp only [lt_min_iff] at hε
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, by linarith [hε.2.2]⟩
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hweak := hw R ⟨hR, hR₁⟩
  obtain ⟨a1, v, hv, a2⟩ := h ε h0 hε.1.1 g lam hg R R₁ hR hR₁ hw
  obtain ⟨hθ, -, hχ0, -, -, hθR, -⟩ := h5 ε h0 hε.2.1 g lam hg K.Rstar R le_rfl hR fun x hx => hw x ⟨hx.1, hx.2.trans_lt hR₁⟩
  set θ := response ε g lam R K.Rstar with hθdef
  set τ := jetResponse ε g lam R (massJet ε g lam R) / θ with hτ
  set ρ := R ^ (-((3 - alphaExp ε) / 2)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hR0 _
  have hx0 : 0 ≤ K.Rstar / R := by positivity
  have hx1 : K.Rstar / R ≤ 1 := by rwa [div_le_one hR0]
  set x := (K.Rstar / R) ^ min c (1 / 4) with hx
  have hx0' : 0 ≤ x := Real.rpow_nonneg hx0 _
  have hxle : x ≤ 1 := Real.rpow_le_one hx0 hx1 (lt_min hc (by norm_num)).le
  have hcx : (K.Rstar / R) ^ c ≤ x := Real.rpow_le_rpow_of_exponent_ge (by positivity) hx1 (min_le_left _ _)
  -- the difference of the rows
  have key : ∀ f : Space → ℝ, IsC2Source f → |latticeRow ε g lam R (unitSource ε R f) - massRow ε g lam R (unitSource ε R f)| ≤ M₂ * (θ * ρ * x) * (1 + c2Amplitude f 0) := by
    intro f hf
    have hA := BackPath.c2Amplitude_nonneg f 0
    have hks : IsSource (unitSource ε R f) := Transfer.isSource_unitSource hR1 hf
    rcases eq_or_ne g ⊤ with rfl | hgt
    · have hlam : lam < 0 := neg_pos.1 (hg.2 rfl)
      have hstart := hw K.Rstar ⟨le_rfl, hR.trans_lt hR₁⟩
      obtain ⟨b1, b2, -⟩ := hspin ε ⊤ lam ⟨h0.le, hε.2.2.le, hg⟩ hstart.chi_lt_top (hstart.mass.trans hδ) hstart.bounds.profile
      have b3 : twoPoint (cutLaw ε ⊤ lam K.Rstar 0) 0 = -lam := by
        have hz : IsSource (0 : Field) := ⟨0, fun x => by simp⟩
        have hP : IsProbabilityMeasure (cutLaw ε ⊤ lam K.Rstar 0) := (exp_cut hε5 hg hKR hstart.chi_lt_top hz).1
        rw [twoPoint, integral_congr_ae (g := fun _ => -lam)]
        · simp
        · filter_upwards [ising_sq hε5 hlam hKR hstart.chi_lt_top hz] with φ hφ
          rw [← pow_two, hφ 0]
      rw [b3] at b1 b2
      have hy : runningMass ε ⊤ lam R ≤ 2 := by linarith [(abs_le.1 (hweak.mass.trans hδ)).2]
      have hχX : cutChi ε ⊤ lam R ≤ 2 * Γ₀ * R ^ alphaExp ε := by
        have g1 := hΓ (1 - alphaExp ε / 2) (by constructor <;> rw [alphaExp] <;> linarith [hε5.1, hε5.2])
        have g0 : 0 < Real.Gamma (1 - alphaExp ε / 2) := hm₀.trans_le g1.1
        have g4 : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR0 _
        rw [runningMass, cutMass, Real.rpow_neg hR0.le, inv_div_left, inv_mul_le_iff₀ (mul_pos g0 g4)] at hy
        calc cutChi ε ⊤ lam R ≤ Real.Gamma (1 - alphaExp ε / 2) * R ^ alphaExp ε * 2 := hy
          _ ≤ Γ₀ * R ^ alphaExp ε * 2 := by have := g1.2; gcongr
          _ = _ := by ring
      have hu := hising hε5 hlam hR1 hweak.chi_lt_top hχ0 (hweak.bounds.profile.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hy hχX f hf
      rw [← massRow_ising hε5 hlam hR1 hweak.chi_lt_top hks] at hu
      refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      have g2 : (-lam)⁻¹ * (1 + √(-lam)) * E ≤ cb⁻¹ * (1 + √Cb) * E := by
        have := inv_anti₀ hcb b1
        have := Real.sqrt_le_sqrt b2
        gcongr
      have g3 := one_le_size h0.le hK1 hR hc₀ (min_le_right c (1 / 4)) hθR
      calc _ ≤ cb⁻¹ * (1 + √Cb) * E := g2
        _ ≤ cb⁻¹ * (1 + √Cb) * E * (K.Rstar / c₀ * (θ * ρ * x)) := le_mul_of_one_le_right (by positivity) g3
        _ = _ := by rw [hM₂]; ring
    · have hgt' : g < ⊤ := lt_top_iff_ne_top.2 hgt
      obtain ⟨-, m⟩ := h3 ε h0 hε.1.2 g lam hg (hw K.Rstar ⟨le_rfl, hR.trans_lt hR₁⟩)
      have hexp : HasExpMoments (cutLaw ε g lam R (unitSource ε R f)) := exp_cut hε5 hg hR0 hweak.chi_lt_top hks
      rw [latticeRow_finite hgt' hexp fun q hq => (m hgt' R hR (hw.mono fun x hx => ⟨hx.1, hx.2.trans_lt hR₁⟩) 1 le_rfl _ hks q hq).2, sub_self, abs_zero]
      positivity
  refine ⟨a1.trans (by nlinarith), v, hv, fun f hf => ?_⟩
  obtain ⟨b1, -, b2⟩ := a2 f hf
  have b3 := key f hf
  have hA := BackPath.c2Amplitude_nonneg f 0
  set W := 1 + c2Amplitude f 0 with hWdef
  have hW : 1 ≤ W := by linarith
  have w1 : W ≤ W ^ 40 := le_self_pow₀ hW (by norm_num)
  have w2 : W ≤ W ^ 122 := le_self_pow₀ hW (by norm_num)
  generalize W ^ 40 = V at *
  generalize W ^ 122 = V' at *
  have hθρ : 0 < θ * ρ := mul_pos hθ hρ0
  constructor
  · have c1 : M₂ * (θ * ρ * x) * W ≤ M₂ * (θ * ρ) * V := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hθρ.le hxle) hM₂0) w1 (by linarith) (by positivity)
    calc |latticeRow ε g lam R (unitSource ε R f)| ≤ |latticeRow ε g lam R (unitSource ε R f) - massRow ε g lam R (unitSource ε R f)| + |massRow ε g lam R (unitSource ε R f)| := by
          simpa using abs_sub_le (latticeRow ε g lam R (unitSource ε R f)) (massRow ε g lam R (unitSource ε R f)) 0
      _ ≤ M₂ * (θ * ρ) * V + C * M * θ * ρ * V := add_le_add (b3.trans c1) b1
      _ ≤ M₂ * (θ * ρ) * V + (C + 1) * M * θ * ρ * V := by
        have hV : 0 ≤ V := by linarith
        have : 0 ≤ M * θ * ρ * V := by positivity
        linarith
      _ = _ := by ring
  · refine (abs_sub_le _ (massRow ε g lam R (unitSource ε R f)) _).trans ((add_le_add b3 b2).trans ?_)
    have d1 : |τ| * C * runningCoupling ε g lam R ≤ |τ| * C * K.gw := mul_le_mul_of_nonneg_left hweak.coupling (by positivity)
    have d2 : C * M * (K.Rstar / R) ^ c ≤ (C + 1) * M * x := mul_le_mul (by nlinarith) hcx (Real.rpow_nonneg hx0 _) (by positivity)
    have hV' : 0 ≤ V' := by linarith
    calc M₂ * (θ * ρ * x) * W + θ * ρ * (|τ| * C * runningCoupling ε g lam R + C * M * (K.Rstar / R) ^ c) * V'
        ≤ M₂ * (θ * ρ * x) * V' + θ * ρ * (|τ| * C * K.gw + (C + 1) * M * x) * V' := by gcongr
      _ = _ := by ring

end Phi44Eps.Proofs.SpecificHeat
