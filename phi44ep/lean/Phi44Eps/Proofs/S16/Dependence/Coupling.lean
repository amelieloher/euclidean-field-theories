module

public import Phi44Eps.Statements.S16.Size
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S16.Coupling.Main
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window

/-!
# The mean distance of two observations with different sources

Paper `paper/phi44eps.tex`, e.obs.thetabound, lines 6695–6699, in the proof of Lemma 16.12: for the coupling of Lemma 16.2(iii) of `E_{s,k}` and `E_{s,k'}`,
`E[Θ_x(h_ρ, h'_ρ)] ≤ C (ρ/s)^{(3-α)/2} ς_{s,x}(k-k')`. The kernel `1 + D_{ρ,s} G_s` has range `s` and mass `O((s/ρ)^α)`; the bound at a site `z` is the one in the proof of Lemma 16.2(i)
(`size_mean_le` in `S16/Size/Mean.lean`, from which the first part is taken), and the sum over `z` has the weight `e_ρ(x-z)(1 + |z-x|/ρ)`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Dependence

variable {M : ObsModel}

private theorem window_nonneg (hM : M.IsAdmissible) {s : ℝ} {R : ℝ≥0∞} (hs : 0 < s) (hsR : .ofReal s ≤ R) (x y : TorusSite M.N) : 0 ≤ M.window s R x y := by
  rcases hsR.lt_or_eq with h | h
  · exact ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hs h x y
  · rw [← h, ObsModel.window, ObsLaws.window_self hs]
    exact le_rfl

private theorem weight_le {N : ℕ} {s : ℝ} (hs : 0 < s) (z : TorusSite N) : √(Real.log (Real.exp 1 + torusNorm z / s)) ≤ 1 + torusNorm z / s := by
  set a := torusNorm z / s with ha
  have ha0 : 0 ≤ a := div_nonneg (FiniteSet.torusNorm_nonneg z) hs.le
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : Real.exp 1 + a ≤ Real.exp 1 * (1 + a) := by nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + a by positivity)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-- `∑ₓ e^{a|x|} D_{s,R}(x) ≤ C d_s` for `aR ≤ 1`. -/
private theorem mass_window_le (hM : M.IsAdmissible) {s R a : ℝ} (hs : 1 ≤ s) (hsR : s ≤ R) (ha : 0 ≤ a) (haR : a * R ≤ 1) :
    MobilityBounds.mass a (M.window s (.ofReal R)) ≤ MobilityBounds.momentConst * M.d s := by
  let M' : ObsModel := { M with s₀ := s }
  have hM' : M'.IsAdmissible := ⟨hM.ε_nonneg, hM.ε_le, hM.param, by change 0 < s; linarith⟩
  have hθ : 0 < M.d s := ObsLaws.θ_pos hM'
  have h1 : MobilityBounds.mass a (M'.mobility (.ofReal R)) ≤ MobilityBounds.momentConst := MobilityBounds.mass_mobility_le hM' hs hsR ha haR
  have h2 : MobilityBounds.mass a (M'.mobility (.ofReal R)) = (M.d s)⁻¹ * MobilityBounds.mass a (M.window s (.ofReal R)) := by
    rw [MobilityBounds.mass, MobilityBounds.mass, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    change Real.exp (a * torusNorm x) * ((M.d s)⁻¹ * M.window s (.ofReal R) x 0) = _
    ring
  rw [h2, inv_mul_le_iff₀ hθ, mul_comm] at h1
  exact h1

/-- **The kernel `1 + D_{s,R} G_R` applied to a source** (line 6695). -/
private theorem kernel_source_le : ForObsSettings fun _ C M _ Rmax => ∀ (R : ℝ) (h : M.Fld), M.s₀ < R → R ≤ Rmax → ∀ s : ℝ, M.s₀ ≤ s → s ≤ R → ∀ x z : TorusSite M.N,
    s ^ ((3 + M.α) / 2) * ((1 + M.window s (.ofReal R) * M.cov (.ofReal R)) *ᵥ absField h) z ≤ C * ((s / R) ^ ((3 - M.α) / 2) * M.size R x h) * (1 + torusNorm (z - x) / s) := by
  obtain ⟨γ, hγ, _, _, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine MobilityBounds.forObsSettings_of obsMass obsMass fun c₁ G _ hc hc1 hG _ => ?_
  have hC0 := MobilityBounds.momentConst_pos
  set L : ℝ := (1 + c₁⁻¹) * (MobilityBounds.momentConst * γ⁻¹ * G) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨1 + L, by positivity, fun M _ Rmax hM hs2 _ hmass _ R h hsR0 hR s hs hsR x z₀ => ?_⟩
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hRp : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR0
  have hsR' : ENNReal.ofReal s ≤ .ofReal R := ENNReal.ofReal_le_ofReal hsR
  obtain ⟨-, g0, g1⟩ := hmass R hsR0.le hR
  set a := c₁ / R with ha
  have ha0 : 0 ≤ a := by positivity
  have haR : a * R ≤ 1 := by rw [ha, div_mul_cancel₀ _ hR0.ne']; linarith
  have cD := MobilityBounds.isConv_window M s (.ofReal R)
  have cG := MobilityBounds.isConv_cov M (.ofReal R)
  have cP := cD.mul cG
  set A : M.Mat := M.window s (.ofReal R) * M.cov (.ofReal R) with hA
  have hD0 (x y : TorusSite M.N) := window_nonneg hM hs0 hsR' x y
  have hG0 (x y : TorusSite M.N) := NaturalSize.cov_nonneg hM hRp x y
  have hA0 (x y : TorusSite M.N) : 0 ≤ A x y := sum_nonneg fun z _ => mul_nonneg (hD0 x z) (hG0 z y)
  have hRs : 1 ≤ R / s := (one_le_div hs0).2 hsR
  have hα : 0 ≤ M.α := by unfold ObsModel.α alphaExp; linarith [hM.ε_nonneg]
  have hRα : 1 ≤ (R / s) ^ M.α := Real.one_le_rpow hRs hα
  -- the mass of `D_{s,R} G_R`
  have hd : M.d s ≤ γ⁻¹ * s ^ (-M.α) := by
    have h1 := (hΓ (1 - alphaExp M.ε / 2) ⟨by unfold alphaExp; linarith [hM.ε_le], by unfold alphaExp; linarith [hM.ε_nonneg]⟩).1
    change s ^ (-M.α) / Real.Gamma (1 - alphaExp M.ε / 2) ≤ _
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hγ h1) (Real.rpow_nonneg hs0.le _)
  have mG : MobilityBounds.mass a (M.cov (.ofReal R)) ≤ G * R ^ M.α := by
    refine (sum_le_sum fun x _ => ?_).trans g1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (g0 x)
    rw [ha, ← mul_div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    nlinarith [FiniteSet.torusNorm_nonneg x]
  have mG0 : 0 ≤ MobilityBounds.mass a (M.cov (.ofReal R)) := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (g0 x)
  have mA : MobilityBounds.mass a A ≤ MobilityBounds.momentConst * γ⁻¹ * G * (R / s) ^ M.α := by
    calc MobilityBounds.mass a A ≤ MobilityBounds.mass a (M.window s (.ofReal R)) * MobilityBounds.mass a (M.cov (.ofReal R)) := cD.mass_mul_le (fun x => hD0 x 0) g0 ha0
      _ ≤ (MobilityBounds.momentConst * (γ⁻¹ * s ^ (-M.α))) * (G * R ^ M.α) :=
          mul_le_mul ((mass_window_le hM (by linarith) hsR ha0 haR).trans (mul_le_mul_of_nonneg_left hd hC0.le)) mG mG0 (by positivity)
      _ = _ := by rw [Real.div_rpow hR0.le hs0.le, Real.rpow_neg hs0.le]; ring
  -- the kernel applied to the weight
  have hrow (z : TorusSite M.N) : ∑ y, A z y * (1 + torusNorm (y - z) / R) ≤ L * (R / s) ^ M.α := by
    have e (y : TorusSite M.N) : A z y * (1 + torusNorm (y - z) / R) = A (z - y) 0 * (1 + torusNorm (z - y) / R) := by
      rw [cP z y, ← ObsSize.torusNorm_neg (z - y), neg_sub]
    simp only [e]
    refine ((Equiv.subLeft z).sum_comp fun w => A w 0 * (1 + torusNorm w / R)).trans_le ?_
    calc ∑ w, A w 0 * (1 + torusNorm w / R) ≤ ∑ w, (1 + c₁⁻¹) * (Real.exp (a * torusNorm w) * A w 0) := sum_le_sum fun w _ => by
          have h1 : 0 ≤ torusNorm w / R := div_nonneg (FiniteSet.torusNorm_nonneg w) hR0.le
          have h2 := Real.add_one_le_exp (a * torusNorm w)
          have h3 : a * torusNorm w = c₁ * (torusNorm w / R) := by rw [ha]; ring
          have h4 : 1 + torusNorm w / R ≤ (1 + c₁⁻¹) * Real.exp (a * torusNorm w) := by
            have hci := inv_pos.2 hc
            have h5 : (1 + c₁⁻¹) * (a * torusNorm w + 1) = 1 + torusNorm w / R + (c₁⁻¹ + c₁ * (torusNorm w / R)) := by rw [h3]; field_simp; ring
            have h6 := mul_nonneg hc.le h1
            have h7 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + c₁⁻¹)
            linarith
          have h5 := mul_le_mul_of_nonneg_left h4 (hA0 w 0)
          linarith
      _ = (1 + c₁⁻¹) * MobilityBounds.mass a A := (mul_sum _ _ _).symm
      _ ≤ (1 + c₁⁻¹) * (MobilityBounds.momentConst * γ⁻¹ * G * (R / s) ^ M.α) := mul_le_mul_of_nonneg_left mA (by positivity)
      _ = _ := by rw [hL]; ring
  -- the bound at the site `z`
  set q : ℝ := (3 + M.α) / 2 with hq
  have hRq : 0 < R ^ q := Real.rpow_pos_of_pos hR0 _
  have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs0 _
  have hς : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR0.le x h)
  have key (z : TorusSite M.N) : R ^ q * ((1 + A) *ᵥ absField h) z ≤
      (1 + L) * (R / s) ^ M.α * M.size R x h * √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) := by
    set W := √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) with hW
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    have h1 : R ^ q * |h z| ≤ M.size R x h * W := abs_le_obsSize hR0 x z h
    have hz : M.size R z h ≤ W * M.size R x h := (obsSizeShift M.N M.ε R h z x hR0).1
    have h2 (y : TorusSite M.N) : R ^ q * |h y| ≤ W * M.size R x h * (1 + torusNorm (y - z) / R) :=
      (abs_le_obsSize hR0 z y h).trans (mul_le_mul hz (weight_le hR0 _) (Real.sqrt_nonneg _) (by positivity))
    have h3 : R ^ q * (A *ᵥ absField h) z ≤ W * M.size R x h * (L * (R / s) ^ M.α) := by
      calc R ^ q * (A *ᵥ absField h) z = ∑ y, A z y * (R ^ q * |h y|) := by
            rw [Matrix.mulVec, dotProduct, mul_sum]
            exact sum_congr rfl fun y _ => by rw [absField]; ring
        _ ≤ ∑ y, W * M.size R x h * (A z y * (1 + torusNorm (y - z) / R)) := sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (h2 y) (hA0 z y)).trans_eq (by ring)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow z) (by positivity)
    have h4 : R ^ q * ((1 + A) *ᵥ absField h) z = R ^ q * (|h z| + (A *ᵥ absField h) z) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
      rfl
    have h5 := mul_le_mul_of_nonneg_left hRα (by positivity : 0 ≤ M.size R x h * W)
    rw [mul_add] at h4
    linarith
  have hW : √(Real.log (Real.exp 1 + torusNorm (z₀ - x) / R)) ≤ 1 + torusNorm (z₀ - x) / s :=
    (weight_le hR0 _).trans (add_le_add le_rfl (div_le_div_of_nonneg_left (FiniteSet.torusNorm_nonneg _) hs0 hsR))
  have hp : s ^ q * (R ^ q)⁻¹ * (R / s) ^ M.α = (s / R) ^ ((3 - M.α) / 2) := by
    rw [← div_eq_mul_inv, ← Real.div_rpow hs0.le hR0.le, ← inv_div s R, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    rw [hq]
    ring
  have h1 := mul_le_mul_of_nonneg_left (key z₀) (by positivity : 0 ≤ s ^ q * (R ^ q)⁻¹)
  calc s ^ q * ((1 + A) *ᵥ absField h) z₀ = s ^ q * (R ^ q)⁻¹ * (R ^ q * ((1 + A) *ᵥ absField h) z₀) := by field_simp
    _ ≤ _ := h1
    _ = (1 + L) * ((s ^ q * (R ^ q)⁻¹ * (R / s) ^ M.α) * M.size R x h) * √(Real.log (Real.exp 1 + torusNorm (z₀ - x) / R)) := by ring
    _ ≤ _ := by
        rw [hp]
        exact mul_le_mul_of_nonneg_left hW (by positivity)

/-- **The coupled observations of two sources** (e.obs.thetabound, line 6697), with one coupling for all sites `x`. -/
theorem exists_source_coupling : ForObsSettings fun c₁ C M _ Rmax => ∀ ρ s : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ Rmax → ∀ k k' : M.Fld,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z Z' : Ω → M.Fld), IsProbabilityMeasure P ∧ Measurable Z ∧ Measurable Z' ∧
      P.map Z = M.obsLaw ρ (.ofReal s) k ∧ P.map Z' = M.obsLaw ρ (.ofReal s) k' ∧
      ∀ x, Integrable (fun ω => M.obsDist c₁ ρ x (Z ω) (Z' ω)) P ∧ ∫ ω, M.obsDist c₁ ρ x (Z ω) (Z' ω) ∂P ≤ C * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k')) := by
  refine MobilityBounds.forObsSettings_of kernel_source_le kernel_source_le fun c₁ C _ hc hc1 hC _ => ?_
  set A : ℝ := (1 + 2 / c₁) * (512 * (6 / (c₁ / 2)) ^ 3) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨C * A, by positivity, fun M _ Rmax hM hs2 _ hker _ ρ s hρ hρs hs k k' => ?_⟩
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := by linarith
  have hb (k : M.Fld) : M.IsBase (.ofReal s) k := ⟨⟨ENNReal.ofReal_pos.2 hs0, fun h => absurd h ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hs0).2 (by linarith)⟩
  have hmem : ρ ∈ chainLengths (ENNReal.ofReal s) := ⟨hρ0, ENNReal.ofReal_le_ofReal hρs⟩
  obtain ⟨Ω, _, P, φ, φ', H, H', hch, hch', -, hd, -⟩ := obsNaturalSizeCoupling M hM (.ofReal s) k k' (hb k) (hb k')
  refine ⟨Ω, _, P, H ρ, H' ρ, hch.isProbabilityMeasure, hch.measurable_obs ρ hmem, hch'.measurable_obs ρ hmem,
    Fluctuations.chain_map_obs hM.ε_nonneg hM.ε_le hM.param (hb k).chain hch hmem, Fluctuations.chain_map_obs hM.ε_nonneg hM.ε_le hM.param (hb k').chain hch' hmem, fun x => ?_⟩
  have hd' := hd ρ hmem
  have i1 (z : TorusSite M.N) : Integrable (fun ω => decayWeight c₁ ρ (x - z) * |H ρ ω z - H' ρ ω z|) P := (hd' z).1.const_mul _
  refine ⟨(integrable_finsetSum _ fun z _ => i1 z).const_mul _, ?_⟩
  have hp : 0 < ρ ^ (-((3 - M.α) / 2)) := Real.rpow_pos_of_pos hρ0 _
  have hq : 0 < ρ ^ ((3 + M.α) / 2) := Real.rpow_pos_of_pos hρ0 _
  have hς : 0 ≤ M.size s x (k - k') := zero_le_one.trans (one_le_obsSize hs0.le x _)
  set B := C * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k')) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 (z : TorusSite M.N) : ∫ ω, |H ρ ω z - H' ρ ω z| ∂P ≤ (ρ ^ ((3 + M.α) / 2))⁻¹ * (B * (1 + torusNorm (z - x) / ρ)) := by
    refine (hd' z).2.trans ?_
    rw [le_inv_mul_iff₀ hq]
    exact hker s (k - k') (by linarith) hs ρ (by linarith) hρs x z
  have e : ρ ^ (-((3 - M.α) / 2)) * (ρ ^ ((3 + M.α) / 2))⁻¹ * ρ ^ 3 = 1 := by
    rw [← Real.rpow_neg hρ0.le, ← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
    have : -((3 - M.α) / 2) + -((3 + M.α) / 2) + ((3 : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  calc ∫ ω, M.obsDist c₁ ρ x (H ρ ω) (H' ρ ω) ∂P = ρ ^ (-((3 - M.α) / 2)) * ∑ z, decayWeight c₁ ρ (x - z) * ∫ ω, |H ρ ω z - H' ρ ω z| ∂P := by
        simp only [ObsModel.obsDist]
        rw [integral_const_mul, integral_finsetSum _ fun z _ => i1 z]
        exact congrArg _ (sum_congr rfl fun z _ => integral_const_mul _ _)
    _ ≤ ρ ^ (-((3 - M.α) / 2)) * ∑ z, decayWeight c₁ ρ (x - z) * ((ρ ^ ((3 + M.α) / 2))⁻¹ * (B * (1 + torusNorm (z - x) / ρ))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h1 z) (decayWeight_pos _ _ _).le) hp.le
    _ = ρ ^ (-((3 - M.α) / 2)) * (ρ ^ ((3 + M.α) / 2))⁻¹ * B * ∑ z, decayWeight c₁ ρ (x - z) * (1 + torusNorm (z - x) / ρ) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun z _ => by ring
    _ ≤ ρ ^ (-((3 - M.α) / 2)) * (ρ ^ ((3 + M.α) / 2))⁻¹ * B * (A * ρ ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_decayWeight_mul_le hc (by linarith) (by linarith) x) (by positivity)
    _ = (ρ ^ (-((3 - M.α) / 2)) * (ρ ^ ((3 + M.α) / 2))⁻¹ * ρ ^ 3) * (B * A) := by ring
    _ = _ := by rw [e, hB]; ring

end Phi44Eps.Proofs.Dependence
