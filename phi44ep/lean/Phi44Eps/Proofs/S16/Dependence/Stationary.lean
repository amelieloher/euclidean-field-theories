module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.OrderedCoupling.Coupling
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S16.Coupling.Mean
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Stationary.Coupled
import Phi44Eps.Proofs.S16.Dependence.Coupled

/-!
# Coupled stationary diffusions of two observations, with their laws

Paper `paper/phi44eps.tex`, lines 6683–6687, in the proof of Lemma 16.12. This is the proof of `stationaryCoupling` in `S16/Stationary/Main.lean`, applied to `exists_coupling_laws`: the coupling
`exists_stationary_coupling` has the clauses of `StationaryCoupling.Stmt` and in addition the laws of its four fields. The drift of the diffusion of `(ρ,h)` is `θ(h - η) + θ D m(η)`, with `D = D_{s₀,ρ}` and the mean
`m` of the spins at the length `s₀`. It increases with `h`, and `m` is increasing. The ordered coupling of the spins for all fields at once gives stationary initial values for `h`, `h'` and
`h'' = h ∨ h'` on one space, so the two couplings of the paper need not be joined. The stationary means of `η'' - η` are at most `(1 + D G_ρ)(h'' - h)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace Dependence

open ObsForm StationaryPair

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

/-- The mean of the spins increases with the field. -/
private theorem fieldMean_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {h h' : X → ℝ} (hh : h ≤ h') : fieldMean (ferroLaw g b J h) ≤ fieldMean (ferroLaw g b J h') := by
  obtain ⟨F, _, Q, T, hQ, hTm, hTl, hmono⟩ := orderedCoupling X g b J hgb hJ
  have hi (k : X → ℝ) (x : X) : Integrable (fun ω => T k ω x) Q ∧ ∫ ω, T k ω x ∂Q = fieldMean (ferroLaw g b J k) x := by
    have hP := isProbabilityMeasure_ferroLaw hgb.1 b J k
    exact hasLaw_eval (hTl k) ((ObsCoupling.memLp_spin hgb.1 b J k x).integrable one_le_two)
  intro x
  rw [← (hi h x).2, ← (hi h' x).2]
  exact integral_mono (hi h x).1 (hi h' x).1 fun ω => hmono ω h h' hh x

variable {M : ObsModel}

private theorem isFerromagnetic (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : 0 < R) : IsFerromagnetic (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) :=
  ((interactionIncreases M.ε ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam).2.2 M.N).1 R hR

private theorem spinMean_le (hM : M.IsAdmissible) {k k' : M.Fld} (hk : k ≤ k') : fieldMean (torusCutLaw M.N M.ε M.g M.lam M.s₀ k) ≤ fieldMean (torusCutLaw M.N M.ε M.g M.lam M.s₀ k') := by
  have hJ := isFerromagnetic hM (ENNReal.ofReal_pos.2 hM.s₀_pos)
  rw [torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM.s₀_pos.le] at hJ
  exact fieldMean_le hM.param hJ hk

private theorem energyRoot_sq {R : ℝ≥0∞} {h : M.Fld} (hM : M.IsAdmissible) (hb : M.IsBase R h) : (M.energyRoot R)ᵀ * M.energyRoot R = M.θ • M.window M.s₀ R := by
  rw [ObsModel.energyRoot, Matrix.transpose_smul, mobilityRoot_transpose, Matrix.smul_mul, Matrix.mul_smul, mobilityRoot_mul_self hM hb, M.θ_smul_mobility (θ_pos hM).ne']

/-- The drift of the diffusion of `(R,h)`: `θ(h - η) + θ D m(η)` (e.obs.sde, line 6141). -/
private theorem drift_eq {R : ℝ≥0∞} {h : M.Fld} (hM : M.IsAdmissible) (hb : M.IsBase R h) (η : M.Fld) (x : TorusSite M.N) :
    diffusionDrift (M.energyRoot R) (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h) η x =
      M.θ * (h x - η x) + M.θ * (M.window M.s₀ R *ᵥ fieldMean (torusCutLaw M.N M.ε M.g M.lam M.s₀ η)) x := by
  obtain ⟨hD, -, -, -, -, hk⟩ := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam R h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hb.lt
  have hu : IsUnit (M.window M.s₀ R).det := (Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit
  have e : M.window M.s₀ R *ᵥ ((torusWindowMatrix M.N M.ε M.s₀ R)⁻¹ *ᵥ (η - h)) = η - h := by
    rw [Matrix.mulVec_mulVec]
    exact (congrArg (· *ᵥ (η - h)) (Matrix.mul_nonsing_inv _ hu)).trans (Matrix.one_mulVec _)
  rw [diffusionDrift, energyRoot_sq hM hb, (hk η).1, Matrix.smul_mulVec, Matrix.mulVec_sub, e]
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The drift increases with the observation. -/
private theorem driftBelow {R : ℝ≥0∞} {h h' : M.Fld} (hM : M.IsAdmissible) (hb : M.IsBase R h) (hb' : M.IsBase R h') (hh : h ≤ h') :
    DriftBelow (M.energyRoot R) (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h) (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h') := by
  intro φ ψ x hφ hx
  obtain ⟨-, hD, -⟩ := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam R h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hb.lt
  rw [drift_eq hM hb, drift_eq hM hb', hx]
  have hθ := (θ_pos hM).le
  refine add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right (hh x) _) hθ) (mul_le_mul_of_nonneg_left ?_ hθ)
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (spinMean_le hM hφ y) (hD x y)

/-- **Coupled stationary diffusions** (lines 6683–6687), with the laws of the four fields. -/
theorem exists_stationary_coupling (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (h h' : M.Fld) {t : ℝ} (ht : 0 ≤ t) :
    ∃ π : Measure ((M.Fld × M.Fld) × (M.Fld × M.Fld)), IsProbabilityMeasure π ∧
      (∀ f g : Lp ℝ 2 (M.etaLaw (.ofReal ρ) h), Integrable (fun p => f p.1.1 * g p.1.2) π ∧
        ∫ p, f p.1.1 * g p.1.2 ∂π = ∫ η, f η * diffusionSemigroup (M.energyRoot (.ofReal ρ)) (M.etaLaw (.ofReal ρ) h) t g η ∂M.etaLaw (.ofReal ρ) h) ∧
      (∀ f g : Lp ℝ 2 (M.etaLaw (.ofReal ρ) h'), Integrable (fun p => f p.2.1 * g p.2.2) π ∧
        ∫ p, f p.2.1 * g p.2.2 ∂π = ∫ η, f η * diffusionSemigroup (M.energyRoot (.ofReal ρ)) (M.etaLaw (.ofReal ρ) h') t g η ∂M.etaLaw (.ofReal ρ) h') ∧
      (π.map (fun p => p.1.1) = M.etaLaw (.ofReal ρ) h ∧ π.map (fun p => p.1.2) = M.etaLaw (.ofReal ρ) h ∧ π.map (fun p => p.2.1) = M.etaLaw (.ofReal ρ) h' ∧
        π.map (fun p => p.2.2) = M.etaLaw (.ofReal ρ) h') ∧
      ∀ x, Integrable (fun p => |p.1.1 x - p.2.1 x|) π ∧ Integrable (fun p => |p.1.2 x - p.2.2 x|) π ∧
        ∫ p, |p.1.1 x - p.2.1 x| ∂π ≤ ((1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) *ᵥ absField (h - h')) x ∧
        ∫ p, |p.1.2 x - p.2.2 x| ∂π ≤ ((1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) *ᵥ absField (h - h')) x := by
  have hs := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  let R : ℝ≥0∞ := .ofReal ρ
  have hb (k : M.Fld) : M.IsBase R k := ⟨⟨ENNReal.ofReal_pos.2 hρ0, fun h => absurd h ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)⟩
  have hE (k : M.Fld) := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam R k M.s₀ hM.ε_nonneg hM.ε_le hM.param (hb k).chain hs (hb k).lt
  have hJ := isFerromagnetic hM (hb h).chain.pos
  let D : M.Mat := M.window M.s₀ R
  have hD (x y : TorusSite M.N) : 0 ≤ D x y := (hE h).2.1 x y
  let U (k : M.Fld) : M.Fld → ℝ := Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R k
  have hU (k : M.Fld) : IsGibbsEnergy (U k) := (hE k).2.2.1
  have hlaw (k : M.Fld) : M.etaLaw R k = gibbsMeasure (U k) := (hE k).2.2.2.2.1
  -- the initial values
  obtain ⟨F, _, Q, T, hQ, hTm, hTl, hmono⟩ := orderedCoupling (TorusSite M.N) M.g (-M.lam) _ hM.param hJ
  have hT (k : M.Fld) : Measurable (T k) := hTm.comp measurable_prodMk_left
  have hν := ObsEnergy.isGaussian_centredGaussian D
  let P₀ : Measure (F × M.Fld) := Q.prod (centredGaussian D)
  let η (k : M.Fld) (q : F × M.Fld) : M.Fld := k + D *ᵥ T k q.1 + q.2
  have hsh (k : M.Fld) : Measurable fun p : M.Fld × M.Fld => k + D *ᵥ p.1 + p.2 := (by fun_prop : Continuous fun p : M.Fld × M.Fld => k + D *ᵥ p.1 + p.2).measurable
  have hTp (k : M.Fld) : Measurable (Prod.map (T k) id : F × M.Fld → M.Fld × M.Fld) := (hT k).prodMap measurable_id
  have hηm (k : M.Fld) : Measurable (η k) := (hsh k).comp (hTp k)
  have hη (k : M.Fld) : P₀.map (η k) = gibbsMeasure (U k) := by
    have e : (Q.map (T k)).prod ((centredGaussian D).map id) = P₀.map (Prod.map (T k) id) := Measure.map_prod_map Q _ (hT k) measurable_id
    rw [Measure.map_id, (hTl k).map_eq] at e
    rw [← hlaw k]
    refine Eq.trans ?_ (ObsEnergy.torusObsLaw_eq_map M.ε M.g M.lam M.s₀ R k).symm
    exact (Measure.map_map (hsh k) (hTp k)).symm.trans (congrArg (Measure.map _) e.symm)
  have hηo {k k' : M.Fld} (hk : k ≤ k') (q : F × M.Fld) : η k q ≤ η k' q := fun x =>
    add_le_add (add_le_add (hk x) (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmono q.1 k k' hk y) (hD x y))) le_rfl
  -- the differences of the means
  have hmean {k k' : M.Fld} (hk : k ≤ k') (x : TorusSite M.N) :
      ∫ φ, φ x ∂gibbsMeasure (U k') - ∫ φ, φ x ∂gibbsMeasure (U k) ≤ ((1 + D * M.cov R) *ᵥ (k' - k)) x := by
    have hi (j : M.Fld) : Integrable (fun q => η j q x) P₀ ∧ ∫ q, η j q x ∂P₀ = ∫ φ, φ x ∂gibbsMeasure (U j) := by
      have h1 : HasLaw (η j) (gibbsMeasure (U j)) P₀ := ⟨(hηm j).aemeasurable, hη j⟩
      exact hasLaw_eval h1 (integrable_eval (hU j) x)
    have hj (j : M.Fld) (y : TorusSite M.N) : Integrable (fun q : F × M.Fld => T j q.1 y) P₀ ∧ ∫ q : F × M.Fld, T j q.1 y ∂P₀ = fieldMean (M.spinLaw R j) y := by
      have hP := isProbabilityMeasure_ferroLaw hM.param.1 (-M.lam) (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) j
      have h1 : HasLaw (fun q : F × M.Fld => T j q.1) (M.spinLaw R j) P₀ := (hTl j).comp measurePreserving_fst.hasLaw
      exact hasLaw_eval h1 ((ObsCoupling.memLp_spin hM.param.1 _ _ j y).integrable one_le_two)
    have hdiff (q : F × M.Fld) : η k' q x - η k q x = (k' x - k x) + ∑ y, D x y * (T k' q.1 y - T k q.1 y) := by
      simp only [η, Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      ring
    have hd (y : TorusSite M.N) : Integrable (fun q : F × M.Fld => D x y * (T k' q.1 y - T k q.1 y)) P₀ := ((hj k' y).1.sub (hj k y).1).const_mul (D x y)
    rw [← (hi k').2, ← (hi k).2, ← integral_sub (hi k').1 (hi k).1]
    simp only [hdiff]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun y _ => hd y), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun y _ => hd y, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
    rw [integral_const_mul, integral_sub (hj k' y).1 (hj k y).1, (hj k' y).2, (hj k y).2]
    refine mul_le_mul_of_nonneg_left ?_ (hD x y)
    have h1 := ObsCoupling.fieldMean_sub_le hM.param hJ k (sub_nonneg.2 hk) y
    rwa [add_sub_cancel] at h1
  -- the three diffusions
  let K : Fin 3 → M.Fld := ![h, h', h ⊔ h']
  lift t to ℝ≥0 using ht
  obtain ⟨π, hπ, h1, h2, hl, h3⟩ := exists_coupling_laws (isUnit_det_energyRoot hM (hb h)) (U := fun i => U (K i)) (fun i => hU _) (driftBelow hM (hb h) (hb _) le_sup_left)
    (driftBelow hM (hb h') (hb _) le_sup_right) (P₀ := P₀) (η := fun i => η (K i)) (fun i => hηm _) (fun i => hη _) (hηo le_sup_left) (hηo le_sup_right) t
  have hle (x : TorusSite M.N) : (∫ φ, φ x ∂gibbsMeasure (U (h ⊔ h')) - ∫ φ, φ x ∂gibbsMeasure (U h)) + (∫ φ, φ x ∂gibbsMeasure (U (h ⊔ h')) - ∫ φ, φ x ∂gibbsMeasure (U h')) ≤
      ((1 + M.θ • (M.mobility R * M.cov R)) *ᵥ absField (h - h')) x := by
    refine (add_le_add (hmean le_sup_left x) (hmean le_sup_right x)).trans_eq ?_
    have e : absField (h - h') = (h ⊔ h' - h) + (h ⊔ h' - h') := by
      funext y
      simp only [absField, Pi.add_apply, Pi.sub_apply, Pi.sup_apply]
      rcases le_total (h y) (h' y) with h4 | h4
      · rw [sup_eq_right.2 h4, abs_of_nonpos (sub_nonpos.2 h4)]
        ring
      · rw [sup_eq_left.2 h4, abs_of_nonneg (sub_nonneg.2 h4)]
        ring
    rw [e, Matrix.mulVec_add, ← Matrix.smul_mul, M.θ_smul_mobility (θ_pos hM).ne']
    rfl
  refine ⟨π, hπ, ?_, ?_, ?_, fun x => ⟨(h3 x).1, (h3 x).2.1, (h3 x).2.2.1.trans (hle x), (h3 x).2.2.2.trans (hle x)⟩⟩
  · change ∀ f g : Lp ℝ 2 (M.etaLaw R h), _
    rw [hlaw h]
    exact h1
  · change ∀ f g : Lp ℝ 2 (M.etaLaw R h'), _
    rw [hlaw h']
    exact h2
  · change _ = M.etaLaw R h ∧ _ = M.etaLaw R h ∧ _ = M.etaLaw R h' ∧ _ = M.etaLaw R h'
    rw [hlaw h, hlaw h']
    exact hl

end Dependence

end Phi44Eps.Proofs
