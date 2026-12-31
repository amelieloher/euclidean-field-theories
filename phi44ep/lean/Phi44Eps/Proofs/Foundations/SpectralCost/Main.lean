module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.FormDomain.Rules
import Phi44Eps.Proofs.Foundations.Spectral.Main
import Phi44Eps.Proofs.Foundations.SpectralCost.Graph
import Phi44Eps.Proofs.Foundations.SpectralCost.Limits

/-!
# Energy and cost by the spectral measure

Proofs of `SpectralMeasure.partEnergy.Stmt` (e.vol.spectral, paper, line 5737, and lines 6144, 6180) and `SpectralMeasure.partCost.Stmt` (line 6250).

Let `R_κ = κ(κ − 𝓛)⁻¹`. The energy of `R_κ f` is `κ⟨f − R_κ f, R_κ f⟩ = ∫ κ²u/(u+κ)² dσ`. By the resolvent identity the gradients of `R_κ f` satisfy `‖∇R_l f − ∇R_κ f‖² ≤ ‖∇R_l f‖² − ‖∇R_κ f‖²` for `κ ≤ l`,
so they converge strongly as `κ → ∞` if the energies are bounded. In the same way `R_κ f` converges as `κ ↓ 0`, to a function without energy, that is, to the mean of `f`.
For the cost, `⟨f − R_κ f, F⟩ = κ⁻¹⟨∇R_κ f, ∇F⟩` gives one direction, and the test function `F = R_κ f` the other one.
-/

public section

open MeasureTheory Filter Set
open scoped Matrix ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs

namespace SpectralCost

open Phi44Eps.Proofs.Semigroup (resolventCLM)

section Monotone

variable {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)} (B : Matrix X X ℝ)

private theorem norm_flux_sq {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) :
    ‖flux B μ κ f‖ ^ 2 = κ * (⟪f, resolventCLM B μ κ f⟫_ℝ - ‖resolventCLM B μ κ f‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, flux_inner B f (flux_mem B hκ f), inner_sub_left, real_inner_self_eq_norm_sq]

/-- The gradients of the resolvents are controlled by the increments of the energy. -/
private theorem norm_flux_sub_sq_le {κ l : ℝ} (hκ : 0 < κ) (hl : κ ≤ l) (f : Lp ℝ 2 μ) :
    ‖flux B μ l f - flux B μ κ f‖ ^ 2 ≤ ‖flux B μ l f‖ ^ 2 - ‖flux B μ κ f‖ ^ 2 := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  have hl₀ := hκ.trans hl
  have h₁ := flux_inner B (κ := κ) f (flux_mem B hl₀ f)
  have h₂ := flux_inner B (κ := κ) f (flux_mem B hκ f)
  have h₃ := flux_inner B (κ := l) f (flux_mem B hκ f)
  have h₄ := flux_inner B (κ := l) f (flux_mem B hl₀ f)
  have h₅ := norm_sub_sq_real (flux B μ l f) (flux B μ κ f)
  rw [real_inner_comm] at h₃
  rw [real_inner_comm, h₁] at h₅
  rw [h₁] at h₃
  rw [real_inner_self_eq_norm_sq] at h₂ h₄
  have h₆ := sq_nonneg ‖flux B μ l f - flux B μ κ f‖
  have h₇ := sq_nonneg ‖resolventCLM B μ l f - resolventCLM B μ κ f‖
  rw [← real_inner_self_eq_norm_sq] at h₇
  simp only [inner_sub_left, inner_sub_right] at h₁ h₂ h₃ h₄ h₅ h₇
  rw [real_inner_comm (resolventCLM B μ κ f) (resolventCLM B μ l f)] at h₃ h₇
  generalize ⟪f, resolventCLM B μ κ f⟫_ℝ = a at *
  generalize ⟪f, resolventCLM B μ l f⟫_ℝ = b at *
  generalize ⟪resolventCLM B μ κ f, resolventCLM B μ κ f⟫_ℝ = c at *
  generalize ⟪resolventCLM B μ κ f, resolventCLM B μ l f⟫_ℝ = d at *
  generalize ⟪resolventCLM B μ l f, resolventCLM B μ l f⟫_ℝ = e at *
  have h₈ : 0 ≤ (l - κ) * (b - d - (a - c)) := by
    have := mul_nonneg hl₀.le h₇
    linarith only [this, h₅, h₂, h₃, h₄, h₆]
  have h₉ := mul_nonneg hκ.le (nonneg_of_mul_nonneg_right h₈ (sub_pos.2 hl))
  linarith only [h₅, h₂, h₉]

/-- The resolvents are controlled by the increments of their norms. -/
private theorem norm_resolvent_sub_sq_le [IsFiniteMeasure μ] {κ l : ℝ} (hκ : 0 < κ) (hl : κ ≤ l) (f : Lp ℝ 2 μ) :
    ‖resolventCLM B μ κ f - resolventCLM B μ l f‖ ^ 2 ≤ ‖resolventCLM B μ l f‖ ^ 2 - ‖resolventCLM B μ κ f‖ ^ 2 := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  have hl₀ := hκ.trans hl
  let h := resolventCLM B μ l f
  let A := resolventCLM B μ κ h
  have e₀ : l • resolventCLM B μ κ f - κ • h = (l - κ) • A :=
    congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L f) ((Semigroup.isResolventFamily_resolventCLM (μ := μ) B).identity κ l hκ hl₀)
  have e₁ : l • resolventCLM B μ κ f = κ • h + (l - κ) • A := by rw [← e₀]; abel
  have e₂ : l • (h - resolventCLM B μ κ f) = (l - κ) • (h - A) := by rw [smul_sub, e₁]; module
  have h₁ : l * (l * ⟪resolventCLM B μ κ f, h - resolventCLM B μ κ f⟫_ℝ) = (l - κ) * (κ * ‖h - A‖ ^ 2 + l * ⟪A, h - A⟫_ℝ) := by
    rw [← real_inner_smul_right, ← real_inner_smul_left, e₁, e₂, real_inner_smul_right, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left, inner_sub_right]
    ring
  have h₂ : 0 ≤ ⟪A, h - A⟫_ℝ := by
    have h₃ := flux_inner B (κ := κ) h (flux_mem B hκ h)
    rw [real_inner_comm]
    exact nonneg_of_mul_nonneg_right (h₃ ▸ real_inner_self_nonneg) hκ
  have h₃ : 0 ≤ ⟪resolventCLM B μ κ f, h - resolventCLM B μ κ f⟫_ℝ := by
    refine nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁ ▸ ?_) hl₀) hl₀
    have := sub_pos.2 hl
    positivity
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h₃
  change ‖resolventCLM B μ κ f - h‖ ^ 2 ≤ ‖h‖ ^ 2 - _
  rw [norm_sub_sq_real]
  linarith only [h₃]

end Monotone

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {f : Lp ℝ 2 (gibbsMeasure U)} {σ : Measure ℝ}

/-- The energy of the resolvent. -/
private theorem norm_flux_sq_eq_integral (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) (hσ : IsSpectralMeasure B (gibbsMeasure U) f σ) {κ : ℝ} (hκ : 0 < κ) :
    ‖flux B (gibbsMeasure U) κ f‖ ^ 2 = ∫ u, κ ^ 2 * u / (u + κ) ^ 2 ∂σ := by
  have := hσ.isFiniteMeasure
  obtain ⟨h₁, h₂, -⟩ := (spectralMeasureResolvent X B U hB hU hP f).2 σ hσ κ hκ
  rw [norm_flux_sq B hκ, Semigroup.resolventCLM_apply, h₁, h₂, integral_sq_multiplier hσ.nonneg hκ, sub_sub_cancel, mul_inv_cancel_left₀ hκ.ne']

/-- The gradient in the form domain is the one in the closed graph of `B ∂`. -/
private theorem matMul_eq (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) {V W : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)}
    (hV : InFormDomain (gibbsMeasure U) f V) (hW : WithLp.toLp 2 (f, W) ∈ formGraph B (gibbsMeasure U) 1) : matMul (gibbsMeasure U) B V = W := by
  have h := Submodule.sub_mem _ (mem_of_inFormDomain B hV) hW
  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] at h
  exact sub_eq_zero.1 (eq_zero_of_mem hB hU hP _ h)

/-- If the first moment is finite, the gradients of the resolvents converge, and `f` is in the form domain. -/
private theorem exists_gradient (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) (hσ : IsSpectralMeasure B (gibbsMeasure U) f σ)
    (h : Integrable (fun u : ℝ => u) σ) : ∃ W, WithLp.toLp 2 (f, W) ∈ formGraph B (gibbsMeasure U) 1 ∧ ‖W‖ ^ 2 = ∫ u, u ∂σ := by
  have hκ (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h₁ : Tendsto (fun n : ℕ => ‖flux B (gibbsMeasure U) ((n : ℝ) + 1) f‖ ^ 2) atTop (𝓝 (∫ u, u ∂σ)) :=
    (tendsto_integral_energy hσ.nonneg h).congr fun n => (norm_flux_sq_eq_integral hB hU hP hσ (hκ n)).symm
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_sq_le h₁ fun m n hmn =>
    (norm_flux_sub_sq_le B (hκ m) (by gcongr) f).trans (le_abs_self _))
  refine ⟨W, ?_, tendsto_nhds_unique (hW.norm.pow 2) h₁⟩
  have h₂ := ((Semigroup.isResolventFamily_resolventCLM (μ := gibbsMeasure U) B).tendsto_resolvent f).comp tendsto_rate_atTop
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h₂.prodMk_nhds hW)) (Eventually.of_forall fun n => flux_mem B (hκ n) f)

/-- The mass of the point `0` is the limit of the norms of the resolvents. -/
private theorem tendsto_norm_resolvent (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) (hσ : IsSpectralMeasure B (gibbsMeasure U) f σ) :
    Tendsto (fun n : ℕ => ‖resolventCLM B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f‖ ^ 2) atTop (𝓝 (σ.real {0})) := by
  have := hσ.isFiniteMeasure
  exact (tendsto_integral_mass hσ.nonneg).congr fun n => ((spectralMeasureResolvent X B U hB hU hP f).2 σ hσ _ (by positivity)).2.1.symm

/-- As the rate tends to zero, the resolvents converge to the mean. -/
private theorem mass_zero (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) (hσ : IsSpectralMeasure B (gibbsMeasure U) f σ) :
    σ.real {0} = (∫ φ, f φ ∂gibbsMeasure U) ^ 2 := by
  have hκ (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have h₁ := tendsto_norm_resolvent hB hU hP hσ
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_sq_le h₁ fun m n hmn =>
    (norm_resolvent_sub_sq_le B (hκ n) (by gcongr) f).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
  have h₂ : Tendsto (fun n : ℕ => flux B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f) atTop (𝓝 0) := by
    have h₃ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ‖f‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_rate_atTop).mul_const (‖f‖ ^ 2)
    have h₄ : Tendsto (fun n : ℕ => ‖flux B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h₃
      rw [norm_flux_sq B (hκ n)]
      refine mul_le_mul_of_nonneg_left ?_ (hκ n).le
      have h₅ := (Semigroup.isResolventFamily_resolventCLM (μ := gibbsMeasure U) B).apply_le (hκ n) f
      have h₆ := (real_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left h₅ (norm_nonneg f))
      linarith only [h₆, sq_nonneg ‖resolventCLM B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f‖]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa using h₄.sqrt
  have h₃ : WithLp.toLp 2 (g, (0 : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U))) ∈ formGraph B (gibbsMeasure U) 1 :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hg.prodMk_nhds h₂)) (Eventually.of_forall fun n => flux_mem B (hκ n) f)
  obtain ⟨c, hc⟩ := (formDomainRules X U hU hP g _ (inFormDomain_of_mem hB h₃)).1 (map_zero _)
  have h₄ : ∫ φ, g φ ∂gibbsMeasure U = c := by
    rw [integral_congr_ae hc]
    simp
  have h₅ : ‖g‖ ^ 2 = c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae (g := fun _ => c ^ 2) (by
      filter_upwards [hc] with φ hφ
      rw [hφ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])]
    simp
  have h₆ : ⟪g, Lp.const 2 (gibbsMeasure U) (1 : ℝ)⟫_ℝ = ⟪f, Lp.const 2 (gibbsMeasure U) (1 : ℝ)⟫_ℝ :=
    tendsto_nhds_unique (hg.inner tendsto_const_nhds) (tendsto_const_nhds.congr fun n => (resolvent_inner_one (FormDomain.gibbsMeasure_ac U) B (hκ n) f).symm)
  rw [inner_one, inner_one, h₄] at h₆
  rw [← h₆, ← h₅]
  exact tendsto_nhds_unique h₁ (hg.norm.pow 2)

end SpectralCost

open SpectralCost
open Phi44Eps.Proofs.Semigroup (resolventCLM)

/-- The first moment of the spectral measure is the energy, and the point `0` carries the square of the mean. -/
theorem spectralMeasureEnergy : Phi44Eps.SpectralMeasure.partEnergy.Stmt := by
  intro X _ _ B U hB hU hP f σ hσ
  have := hσ.isFiniteMeasure
  have h₁ (V) (hV : InFormDomain (gibbsMeasure U) f V) : Integrable (fun u : ℝ => u) σ := by
    refine integrable_id_of_bound hσ.nonneg (M := ‖matMul (gibbsMeasure U) B V‖ ^ 2) fun n => ?_
    have hκ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← norm_flux_sq_eq_integral hB hU hP hσ hκ]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_flux_le B hκ (mem_of_inFormDomain B hV)) 2
  refine ⟨⟨fun ⟨V, hV⟩ => h₁ V hV, fun h => ?_⟩, fun V hV => ?_, mass_zero hB hU hP hσ, fun κ hκ V hV => ?_⟩
  · obtain ⟨W, hW, -⟩ := exists_gradient hB hU hP hσ h
    exact ⟨_, inFormDomain_of_mem hB hW⟩
  · obtain ⟨W, hW, h₂⟩ := exists_gradient hB hU hP hσ (h₁ V hV)
    rw [gradientEnergy_eq, matMul_eq hB hU hP hV hW, h₂]
  · rw [gradientEnergy_eq, matMul_eq hB hU hP hV (flux_mem B hκ f), norm_flux_sq_eq_integral hB hU hP hσ hκ]

/-- The cost is the integral of `u⁻¹` over the spectral measure. -/
theorem spectralMeasureCost : Phi44Eps.SpectralMeasure.partCost.Stmt := by
  intro X _ _ B U hB hU hP f σ hσ S hS
  have := hσ.isFiniteMeasure
  have hκ (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  constructor
  · intro h
    refine lintegral_inv_le hσ.nonneg fun n => ?_
    set κ : ℝ := ((n : ℝ) + 1)⁻¹
    have hk : 0 < κ := hκ n
    have h₁ := h _ _ (inFormDomain_of_mem hB (flux_mem B hk f))
    rw [gradientEnergy_eq, matMul_inv hB, norm_flux_sq B hk] at h₁
    have h₂ : ⟪f, resolventCLM B (gibbsMeasure U) κ f⟫_ℝ = κ * ∫ u, (u + κ)⁻¹ ∂σ := by
      rw [← integral_const_mul]
      exact ((spectralMeasureResolvent X B U hB hU hP f).2 σ hσ κ hk).1
    rw [h₂] at h₁
    set I := ∫ u, (u + κ)⁻¹ ∂σ
    by_contra hI
    rw [not_le] at hI
    have hI₀ : 0 < I := hS.trans_lt hI
    have h₃ : 0 ≤ S * κ * ‖resolventCLM B (gibbsMeasure U) κ f‖ ^ 2 := by positivity
    have h₄ : 0 < κ ^ 2 * I * (I - S) := mul_pos (by positivity) (sub_pos.2 hI)
    linarith only [h₁, h₃, h₄]
  · intro h F V hV
    have h₀ : Tendsto (fun n : ℕ => resolventCLM B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f) atTop (𝓝 0) := by
      have h₁ := tendsto_norm_resolvent hB hU hP hσ
      rw [mass_zero_of_lintegral_inv h] at h₁
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simpa using h₁.sqrt
    have h₁ : Tendsto (fun n : ℕ => ⟪f - resolventCLM B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f, F⟫_ℝ ^ 2) atTop (𝓝 (⟪f, F⟫_ℝ ^ 2)) := by
      simpa using ((h₀.const_sub f).inner (tendsto_const_nhds (x := F))).pow 2
    refine le_of_tendsto h₁ (Eventually.of_forall fun n => ?_)
    set κ : ℝ := ((n : ℝ) + 1)⁻¹
    have hk : 0 < κ := hκ n
    have h₂ := flux_inner B (κ := κ) f (mem_of_inFormDomain B hV)
    have h₃ := abs_real_inner_le_norm (flux B (gibbsMeasure U) κ f) (matMul (gibbsMeasure U) B V)
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs, h₂, mul_pow, mul_pow, norm_flux_sq_eq_integral hB hU hP hσ hk, ← gradientEnergy_eq] at h₄
    have hE : 0 ≤ gradientEnergy B (gibbsMeasure U) V := by
      rw [gradientEnergy_eq]
      positivity
    have h₅ := h₄.trans (mul_le_mul_of_nonneg_right (integral_flux_le hσ.nonneg hS h hk) hE)
    rw [mul_assoc] at h₅
    exact le_of_mul_le_mul_left h₅ (pow_pos hk 2)

end Phi44Eps.Proofs
