module

public import Phi44.Defs.S8b.BareDerivative
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S8b.Shoot.EntryReference
import Phi44.Proofs.S8b.Shoot.SiteJets
import Phi44.Proofs.S8b.Shoot.SiteMass
import Phi44.Proofs.S8b.Shoot.SiteMarked
public import Phi44.Proofs.S7.Entry.Diagonal
import Phi44.Proofs.S7.Entry.FieldEstimates
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Level-zero field jets, their Gaussian averages and the derivative
of the energy in the bare mass (paper lines 2291–2295). -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory Finset Entry
open scoped Matrix ContDiff

/-- At the first observation the field derivatives of order at least
three are the site derivatives on the full diagonal. -/
public theorem shooting_entry_jet {N : ℕ} [NeZero N] {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    {k : ℕ} (hk : 3 ≤ k) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (firstEnergy N mass g) φ xs =
      ∑ x, iteratedDeriv k (singleSitePotential mass g) (φ x) *
        ∏ j, (Pi.single (xs j) (1 : ℝ) : TorusField N) x := by
  rw [firstEnergy_eq_siteEnergy]
  exact siteEnergy_iteratedFDeriv _ (shooting_site_jets hmass hg).1 hk _ _

/-- The averaged level-zero Hessian is the fine precision plus a constant
diagonal. -/
public theorem shooting_entry_avgHessian {b N : ℕ} [NeZero b] [NeZero N]
    {mass g ν t : ℝ} (hmass : -1 ≤ mass) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hC : (refCov b 0 N ν t).PosDef) :
    refAvgHessian b 0 N ν t (firstEnergy N mass g) =
      entryPrecision N + (∫ φ, iteratedDeriv 2 (singleSitePotential mass g) (φ 0)
        ∂refLaw b 0 N ν t) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := by
  let v := singleSitePotential mass g
  let μ := refLaw b 0 N ν t
  have vSmooth : ContDiff ℝ ∞ v := (shooting_site_jets hmass hg.le).1
  have : IsProbabilityMeasure μ := by
    unfold μ refLaw
    exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance
  let p : Parameters := ⟨mass, hmass, g, hg, hg₁⟩
  let V := (refCov b 0 N ν t 0 0).toNNReal
  obtain ⟨C, hC₀, hbound⟩ := siteDerivative_bound 0
  have hi (x : TorusSite N) : Integrable (fun φ => iteratedDeriv 2 v (φ x)) μ := by
    refine (integrable_const C : Integrable (fun _ : TorusField N => C) μ).mono'
      (((vSmooth.continuous_iteratedDeriv _ (by simp)).comp (continuous_apply x)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs]
    simpa only [pow_zero, mul_one] using hbound p (φ x)
  have he (x : TorusSite N) :
      (∫ φ, iteratedDeriv 2 v (φ x) ∂μ) = ∫ s, iteratedDeriv 2 v s ∂gaussianReal 0 V := by
    rw [← integral_map (μ := μ) (φ := fun φ : TorusField N => φ x) (f := iteratedDeriv 2 v) (continuous_apply x).measurable.aemeasurable
      (vSmooth.continuous_iteratedDeriv _ (by simp)).aestronglyMeasurable,
      shooting_refLaw_coordinate b N 0 hC x]
  rw [firstEnergy_eq_siteEnergy]
  ext x y
  simp only [refAvgHessian, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hpoint (φ : TorusField N) := congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y)
    (hessian_siteEnergy (entryPrecision N) (entryPrecision_symm N)
      (v := singleSitePotential mass g) vSmooth φ)
  simp_rw [hpoint, Matrix.add_apply]
  by_cases hxy : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    rw [integral_add (integrable_const _) (hi x), integral_const, probReal_univ, one_smul,
      he x, he 0]
  · simp only [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]

/-- At the first observation the quartic and higher averaged jets are
constant on the diagonal, with scalar coefficient given by the reference
one-site average. -/
public theorem shooting_entry_avgJet {b N : ℕ} [NeZero b] [NeZero N]
    {mass g ν t : ℝ} (hmass : -1 ≤ mass) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hC : (refCov b 0 N ν t).PosDef) {k : ℕ} (hk : 3 ≤ k) (xs : Fin k → TorusSite N) :
    refAvgDeriv b 0 N ν t k (firstEnergy N mass g) xs =
      (∫ φ, iteratedDeriv k (singleSitePotential mass g) (φ 0) ∂refLaw b 0 N ν t) *
        ∑ x : TorusSite N, ∏ i, (Pi.single (xs i) (1 : ℝ) : TorusField N) x := by
  let v := singleSitePotential mass g
  let μ := refLaw b 0 N ν t
  have vSmooth : ContDiff ℝ ∞ v := (shooting_site_jets hmass hg.le).1
  have : IsProbabilityMeasure μ := by
    unfold μ refLaw
    exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance
  let p : Parameters := ⟨mass, hmass, g, hg, hg₁⟩
  let V := (refCov b 0 N ν t 0 0).toNNReal
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨C, hC₀, hbound⟩ := siteDerivative_bound j
  have hi (x : TorusSite N) : Integrable (fun φ => iteratedDeriv (j + 2) v (φ x)) μ := by
    refine (integrable_const (C * √g ^ j) : Integrable (fun _ : TorusField N => C * √g ^ j) μ).mono'
      (((vSmooth.continuous_iteratedDeriv _ (by simp)).comp (continuous_apply x)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs]
    exact hbound p (φ x)
  have he (x : TorusSite N) :
      (∫ φ, iteratedDeriv (j + 2) v (φ x) ∂μ) = ∫ s, iteratedDeriv (j + 2) v s ∂gaussianReal 0 V := by
    rw [← integral_map (μ := μ) (φ := fun φ : TorusField N => φ x) (f := iteratedDeriv (j + 2) v) (continuous_apply x).measurable.aemeasurable
      (vSmooth.continuous_iteratedDeriv _ (by simp)).aestronglyMeasurable,
      shooting_refLaw_coordinate b N 0 hC x]
  unfold refAvgDeriv
  have hpoint (φ : TorusField N) := shooting_entry_jet hmass hg.le hk φ xs
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun x _ => (hi x).mul_const _), mul_sum]
  apply sum_congr rfl
  intro x _
  rw [integral_mul_const, he x, he 0]

/-- The bare derivative of the first observation energy is a sum of the
actual derivatives of the site potentials. -/
public theorem shooting_entry_bareDeriv {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hmass : mass ∈ Set.Ioo (-1 : ℝ) 1) (hg : 0 ≤ g) :
    bareDeriv b 0 (fun l => flowEnergy b Q M l g 0) mass =
      siteEnergy 0 (fun t => deriv (fun l => singleSitePotential l g t) mass) := by
  funext φ
  simp only [bareDeriv, pow_zero, inv_one, one_pow, one_mul, flowEnergy, siteEnergy,
    Matrix.zero_mulVec, dotProduct_zero, zero_div, zero_add]
  have h (x : TorusSite (levelSide Q b M 0)) := shooting_site_mass_deriv hmass hg (φ x)
  have hsum := HasDerivAt.fun_sum (u := univ) (fun x _ => h x)
  have he := (hsum.const_add ((1 / 2) * φ ⬝ᵥ
    ((-laplacian (levelSide Q b M 0) * (smoothing (levelSide Q b M 0))⁻¹) *ᵥ φ))).deriv
  change deriv (fun l => firstEnergy _ l g φ) mass = _
  simp only [firstEnergy]
  rw [he]
  exact sum_congr rfl fun x _ => (h x).deriv.symm

/-- The bare derivative of the one-site potential is smooth in the
observed field. -/
public theorem shooting_entry_site_bare_smooth (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g : ℝ} (hmass : mass ∈ Set.Ioo (-1 : ℝ) 1) (hg : 0 ≤ g) :
    ContDiff ℝ ∞ (fun t => deriv (fun l => singleSitePotential l g t) mass) := by
  have he : (fun t => deriv (fun l => singleSitePotential l g t) mass) =
      fun t => ∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior mass g t :=
    funext fun t => (shooting_site_mass_deriv hmass hg t).deriv
  rw [he]
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _ u
  have hh (t : ℝ) := shooting_site_marked_deriv hc hmass.1.le hg (1 / 2) 2 k t
  rw [funext hh]
  let c : Fin (k + 1) → ℝ := Fin.snoc (fun _ : Fin k => 1) (1 / 2)
  let d : Fin (k + 1) → ℕ := Fin.snoc (fun _ : Fin k => 1) 2
  have hF : (fun i (s : ℝ) => c i * s ^ d i) =
      Fin.snoc (fun _ : Fin k => id) (fun s : ℝ => 1 / 2 * s ^ 2) := by
    funext i s
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [c, d, Fin.snoc_last]
    · simp only [c, d, Fin.snoc_castSucc, one_mul, pow_one, id_eq]
  rw [← hF]
  exact ((shooting_site_field_cumulant_deriv hc hmass.1.le hg (by omega) c d (u := u)).2.const_mul
    _).differentiableAt

end Phi44.Proofs
