module

public import Phi44Eps.Statements.S16.Dependence
import Phi44Eps.Proofs.S16.Fast.Inputs
import Phi44Eps.Proofs.S16.Fast.OneSite
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Fast.Sum
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Variance.Gradient

/-!
# The fast part below its length (Proposition 16.14)

Paper `paper/phi44eps.tex`, `p.obs.slow`, lines 6734–6798. The target is `fastPartShort`. The conditional variance of `Y_v = X_v - E[X_v] - U_v` is at most twice that of `X_v` and twice that of `U_v`. The first is
at most `C s^α |v|²`. The second is a sum over pairs of sites, and Schur's bound is used with the two bounds of the mean conditional covariance: the static one, and the one by the variances of the sites (`oneSite`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace FastPart

open ObsForm ObsResponse

variable {M : ObsModel}

/-- `cov(f,g) ≤ (var f + var g)/2`. -/
private theorem covariance_le_half {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cov[f, g; μ] ≤ (Var[f; μ] + Var[g; μ]) / 2 := by
  have h1 := variance_nonneg (f - g) μ
  rw [variance_sub hf hg] at h1
  linarith

/-- `var(f - g) ≤ 2 var f + 2 var g`. -/
private theorem variance_sub_le {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Var[f - g; μ] ≤ 2 * Var[f; μ] + 2 * Var[g; μ] := by
  have h1 := variance_nonneg (f + g) μ
  rw [variance_add hf hg] at h1
  rw [variance_sub hf hg]
  linarith

/-- For almost every `h_s` the slow parts of all sites are square integrable. -/
private theorem ae_memLp_sites (hM : M.IsAdmissible) {ρ s : ℝ} (hs : 4 * M.s₀ ≤ s) (hsρ : s ≤ ρ) (h : M.Fld) (κ : ℝ) :
    ∀ᵐ k ∂M.obsLaw s (.ofReal ρ) h, ∀ z, MemLp (slowSite M ρ h κ z) 2 (M.etaLaw (.ofReal s) k) := by
  obtain ⟨ν, hν, hνe, hmix⟩ := exists_etaKernel hM (show M.s₀ ≤ s by linarith [hM.s₀_pos])
  refine ae_all_iff.2 fun z => ?_
  have h1 := memLp_slowSite (M := M) ρ h κ z
  rw [hmix _ h (isLongBase hM (hs.trans hsρ) h).base.chain (ENNReal.ofReal_le_ofReal hsρ)] at h1
  simpa only [hνe] using ae_memLp h1

/-- The conditional variance of `U_v` is a double sum over the sites (line 6796). -/
private theorem variance_sum {E X : Type*} [MeasurableSpace E] [Fintype X] {μ : Measure E} [IsFiniteMeasure μ] {F : X → E → ℝ} (hF : ∀ z, MemLp (F z) 2 μ) (u : X → ℝ) :
    MemLp (fun η => ∑ z, u z * F z η) 2 μ ∧ Var[fun η => ∑ z, u z * F z η; μ] = ∑ z, ∑ z', u z * u z' * cov[F z, F z'; μ] := by
  have h1 (z : X) : MemLp (fun η => u z * F z η) 2 μ := (hF z).const_mul _
  have h2 := memLp_finsetSum Finset.univ fun z _ => h1 z
  refine ⟨h2, ?_⟩
  rw [← covariance_self h2.aestronglyMeasurable.aemeasurable, covariance_fun_sum_fun_sum h1 h1]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end FastPart

open FastPart ObsForm ObsResponse

/-- **Proposition 16.14, The fast part below its length** (`Phi44Eps.FastPartShort.Stmt`, line 6734). -/
theorem fastPartShort : Phi44Eps.FastPartShort.Stmt := by
  refine MobilityBounds.forObsSettings_of inputs inputs fun c₁ C _ hc hc1 hC0 _ => ?_
  by_cases hC : 1 ≤ C
  swap
  · exact ⟨1, one_pos, fun M _ Rmax hM _ _ hI _ => absurd (hI hM).1 hC⟩
  obtain ⟨D₁, hD₁, hsite⟩ := oneSite hc hc1 hC
  obtain ⟨D₂, hD₂, hschur⟩ := schur_le hc hc1
  set K : ℝ := 2 * C + 2 * (D₂ * √(C * D₁)) + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ D₂ * √(C * D₁) := by positivity
    linarith
  refine ⟨K, by linarith, fun M _ Rmax hM hs2 _ hI _ ℓ ρ a 𝒩 hℓ hℓρ hR ha hN hcost h u s hs hsℓ => ?_⟩
  replace hI := (hI hM).2
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have hℓ0 : 0 < ℓ := hs0.trans_le hsℓ
  have hρ0 : 0 < ρ := hℓ0.trans_le hℓρ
  have hsρ := hsℓ.trans hℓρ
  have hss : M.s₀ < s := by linarith
  have hα : 3 / 2 ≤ M.α := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_nonneg]
  have hα2 : M.α ≤ 2 := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_le]
  have hκθ := rate_le_θ hM hℓ ha
  have hκ : 0 < 1 / (a * ℓ ^ M.α) := one_div_pos.2 (mul_pos (by linarith) (Real.rpow_pos_of_pos hℓ0 _))
  have hsite := fun z => hsite M Rmax hM hs2 hI s ℓ ρ a 𝒩 hs hsℓ hℓρ hR ha hN hcost hκθ h z
  set κ : ℝ := 1 / (a * ℓ ^ M.α)
  have hlb := isLongBase hM (hs.trans hsρ) h
  have hb := hlb.base
  have hbs := isBase_ofReal hM hss
  have hle : ENNReal.ofReal s ≤ .ofReal ρ := ENNReal.ofReal_le_ofReal hsρ
  have hPo : IsProbabilityMeasure (M.obsLaw s (.ofReal ρ) h) := ObsVariance.isProbabilityMeasure_obsLaw hM s _ h
  intro Y
  set v : M.Fld := M.smooth ρ *ᵥ u with hv
  have hYm : MemLp Y 2 (M.etaLaw (.ofReal ρ) h) := memLp_fast hM hb κ v
  have hint : Integrable (fun k => Var[Y; M.etaLaw (.ofReal s) k]) (M.obsLaw s (.ofReal ρ) h) := by
    have h1 := (ObsVariance.variance_eq hM hb.chain hss.le hle (MeanDeriv.memLp_comp_snd hYm)).1
    simpa only [variance_field hM hb hYm hss] using h1
  refine ⟨hint, ?_⟩
  -- the mean conditional covariances of the sites
  have hcond (z z' : TorusSite M.N) := obsOrderConditional M hM _ h hlb s hss hle _ _ (memLp_slowSite ρ h κ z) (memLp_slowSite ρ h κ z')
    (slowSite_mono hM (hs.trans hsρ) h hκ z) (slowSite_mono hM (hs.trans hsρ) h hκ z')
  let c : TorusSite M.N → TorusSite M.N → ℝ := fun z z' => ∫ k, cov[slowSite M ρ h κ z, slowSite M ρ h κ z'; M.etaLaw (.ofReal s) k] ∂M.obsLaw s (.ofReal ρ) h
  have hae := ae_memLp_sites hM hs hsρ h κ
  have hvar (z : TorusSite M.N) : Integrable (fun k => Var[slowSite M ρ h κ z; M.etaLaw (.ofReal s) k]) (M.obsLaw s (.ofReal ρ) h) := by
    refine (hcond z z).1.congr ?_
    filter_upwards [hae] with k hk using covariance_self (hk z).aestronglyMeasurable.aemeasurable
  -- the conditional variance of the fast part
  have hpt : ∀ᵐ k ∂M.obsLaw s (.ofReal ρ) h, Var[Y; M.etaLaw (.ofReal s) k] ≤
      2 * (C * s ^ M.α * sqNorm u) + 2 * ∑ z, ∑ z', u z * u z' * cov[slowSite M ρ h κ z, slowSite M ρ h κ z'; M.etaLaw (.ofReal s) k] := by
    filter_upwards [hae] with k hk
    have hP := isProbabilityMeasure_etaLaw hM (.ofReal s) k
    obtain ⟨b1, b2⟩ := variance_sum hk u
    have hX : MemLp (M.obs v) 2 (M.etaLaw (.ofReal s) k) := memLp_obs hM (hbs k) v
    have hXc : MemLp (M.centred (.ofReal ρ) h v) 2 (M.etaLaw (.ofReal s) k) := hX.sub (memLp_const _)
    have e1 : Y =ᵐ[M.etaLaw (.ofReal s) k] M.centred (.ofReal ρ) h v - fun η => ∑ z, u z * slowSite M ρ h κ z η := by
      filter_upwards [(etaLaw_ac hM (hbs k) hb).ae_eq (slow_eq_sum hM hb hκ u)] with η hη
      rw [Pi.sub_apply, ← hη]
      rfl
    have e2 : Var[M.centred (.ofReal ρ) h v; M.etaLaw (.ofReal s) k] = Var[M.obs v; M.etaLaw (.ofReal s) k] :=
      variance_sub_const hX.aestronglyMeasurable _
    rw [variance_congr e1, ← b2]
    refine (variance_sub_le hXc b1).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl)
    rw [e2]
    exact (hI.linear s k hs (hsρ.trans hR) v).trans (mul_le_mul_of_nonneg_left (sqNorm_smooth_le M ρ u) (by positivity))
  have i1 (z z' : TorusSite M.N) := (hcond z z').1.const_mul (u z * u z')
  have i2 := integrable_finsetSum Finset.univ fun z _ => integrable_finsetSum Finset.univ fun z' _ => i1 z z'
  have hmean : ∫ k, Var[Y; M.etaLaw (.ofReal s) k] ∂M.obsLaw s (.ofReal ρ) h ≤ 2 * (C * s ^ M.α * sqNorm u) + 2 * ∑ z, ∑ z', u z * u z' * c z z' := by
    refine (integral_mono_ae hint ((integrable_const _).add (i2.const_mul 2)) hpt).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (i2.const_mul 2), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => i1 z z']
    congr 2
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_finsetSum _ fun z' _ => i1 z z']
    exact Finset.sum_congr rfl fun z' _ => integral_const_mul _ _
  -- Schur's bound
  set w : ℝ := ρ ^ (M.α - 3) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hρ0 _
  set T : ℝ := (ρ / ℓ) ^ (M.α / 4) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos (div_pos hρ0 hℓ0) _
  set P : ℝ := (s / ℓ) ^ (M.α / 4) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos (div_pos hs0 hℓ0) _
  have hhalf {y : ℝ} (hy : 0 < y) : y ^ (M.α / 2) = (y ^ (M.α / 4)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    push_cast
    ring
  have hN0 : 0 < 𝒩 := by linarith
  set W : ℝ := D₁ * (𝒩 * w * T ^ 2) * P ^ 2 with hW
  have hV (z : TorusSite M.N) : ∫ k, Var[slowSite M ρ h κ z; M.etaLaw (.ofReal s) k] ∂M.obsLaw s (.ofReal ρ) h ≤ W * M.size ρ z h := by
    refine (hsite z).trans_eq ?_
    rw [hhalf (div_pos hρ0 hℓ0), hhalf (div_pos hs0 hℓ0)]
    ring
  have hS := hschur M ρ h u c (C * w) W (by linarith) (by positivity) (by positivity) (fun z z' => (hcond z z').2.1)
    (fun z z' => integral_congr_ae (.of_forall fun k => covariance_comm _ _)) (fun z z' => (hcond z z').2.2.trans (cov_slowSite_le hM hI (hs.trans hsρ) hR h hκ z z')) fun z z' => by
      have h1 : c z z' ≤ ∫ k, (Var[slowSite M ρ h κ z; M.etaLaw (.ofReal s) k] + Var[slowSite M ρ h κ z'; M.etaLaw (.ofReal s) k]) / 2 ∂M.obsLaw s (.ofReal ρ) h := by
        refine integral_mono_ae (hcond z z').1 (((hvar z).add (hvar z')).div_const 2) ?_
        filter_upwards [hae] with k hk
        have hP := isProbabilityMeasure_etaLaw hM (.ofReal s) k
        exact covariance_le_half (hk z) (hk z')
      rw [integral_div, integral_add (hvar z) (hvar z')] at h1
      linarith [hV z, hV z']
  have hroot : √(C * w * W) * ρ ^ 3 = √(C * D₁) * √𝒩 * T * P * ρ ^ M.α := by
    have e1 : C * w * W = C * D₁ * 𝒩 * (w * T * P) ^ 2 := by rw [hW]; ring
    have e2 : w * ρ ^ 3 = ρ ^ M.α := by
      rw [hw, ← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ0]
      norm_num
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← e2]
    ring
  -- the powers
  set Z : ℝ := ∑ z, √(M.size ρ z h) * u z ^ 2 with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun z _ => by positivity
  have hρα : 0 < ρ ^ M.α := Real.rpow_pos_of_pos hρ0 _
  have hN1 : 1 ≤ √𝒩 := Real.one_le_sqrt.2 hN
  have hratio : 1 ≤ ρ / ℓ := (one_le_div hℓ0).2 hℓρ
  have hTK : T ≤ (ρ / ℓ) ^ K := Real.rpow_le_rpow_of_exponent_le hratio (by linarith)
  have hTK1 : 1 ≤ (ρ / ℓ) ^ K := Real.one_le_rpow hratio (by linarith)
  have huZ : sqNorm u ≤ Z := Finset.sum_le_sum fun z _ => le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.2 (one_le_obsSize hρ0.le z h))
  have hsα : s ^ M.α ≤ P * ρ ^ M.α := by
    calc s ^ M.α = (s / ℓ) ^ M.α * ℓ ^ M.α := by rw [← Real.mul_rpow (div_pos hs0 hℓ0).le hℓ0.le, div_mul_cancel₀ _ hℓ0.ne']
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (div_pos hs0 hℓ0) ((div_le_one hℓ0).2 hsℓ) (by linarith)) (Real.rpow_le_rpow hℓ0.le hℓρ (by linarith))
          (Real.rpow_nonneg hℓ0.le _) hP0.le
  set B : ℝ := √𝒩 * (ρ / ℓ) ^ K * P * ρ ^ M.α * Z with hB
  have hB0 : 0 ≤ B := by positivity
  have t1 : s ^ M.α * sqNorm u ≤ B := by
    calc s ^ M.α * sqNorm u ≤ P * ρ ^ M.α * Z := mul_le_mul hsα huZ (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)
      _ = 1 * 1 * P * ρ ^ M.α * Z := by ring
      _ ≤ B := by rw [hB]; gcongr
  have t2 : ∑ z, ∑ z', u z * u z' * c z z' ≤ D₂ * √(C * D₁) * B := by
    refine hS.trans ?_
    calc _ = D₂ * (√(C * w * W) * ρ ^ 3) * Z := by ring
      _ = D₂ * √(C * D₁) * (√𝒩 * T * P * ρ ^ M.α * Z) := by rw [hroot]; ring
      _ ≤ _ := by rw [hB]; gcongr
  calc _ ≤ 2 * (C * s ^ M.α * sqNorm u) + 2 * ∑ z, ∑ z', u z * u z' * c z z' := hmean
    _ ≤ 2 * (C * B) + 2 * (D₂ * √(C * D₁) * B) := by
        rw [mul_assoc C]
        gcongr
    _ ≤ K * B := by
        rw [hK]
        linarith
    _ = _ := by rw [hB]; ring

end Phi44Eps.Proofs
