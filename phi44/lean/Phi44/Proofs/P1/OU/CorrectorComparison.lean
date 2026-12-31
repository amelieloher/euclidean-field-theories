module

public import Phi44.Statements.S1314.Columns
public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.P1.OU.CorrectorCoercivity
import Phi44.Proofs.P1.OU.CorrectorPhase
import Phi44.Proofs.P1.OU.MomentumCharacter
import Phi44.Proofs.P1.DynExist.Moments

/-!
# Comparison of the zero-mode and phased correctors

Subtract the weak equations after multiplying the zero-mode equation by the
torus character. The forcing of the difference is the bounded Hessian
commutator, giving the fixed-radius estimate in paper line 4971.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem ou_phaseError_norm {μ : Measure (TorusField L)}
    (j : TorusSite L) (v : TorusField L → TorusSite L → ℂ)
    (hv : ∀ x, MemLp (fun φ => v φ x) 2 μ) (hV : ∀ x, lpNorm (fun φ => v φ x) 2 μ ≤ 1)
    (x : TorusSite L) :
    let c := fun x => Complex.exp (wavePhase j x * Complex.I)
    MemLp (fun φ => ouCorrectorPhaseError c v φ x) 2 μ ∧
      lpNorm (fun φ => ouCorrectorPhaseError c v φ x) 2 μ ≤ 8 * momNorm j := by
  intro c
  let f (k : Fin 4) (φ : TorusField L) :=
    (c x - c (x + unitSite k)) * v φ (x + unitSite k)
  let h (k : Fin 4) (φ : TorusField L) :=
    (c x - c (x - unitSite k)) * v φ (x - unitSite k)
  have hf (k : Fin 4) : MemLp (f k) 2 μ := (hv _).const_mul _
  have hh (k : Fin 4) : MemLp (h k) 2 μ := (hv _).const_mul _
  have he : (fun φ => ouCorrectorPhaseError c v φ x) = ∑ k, (f k + h k) := by
    funext φ
    rw [ouCorrectorPhaseError, Finset.sum_apply]
    rfl
  refine ⟨?_, ?_⟩
  · unfold ouCorrectorPhaseError
    exact memLp_finsetSum Finset.univ (fun k _ => (hf k).add (hh k))
  rw [he]
  have hp (k : Fin 4) : |torusMomentumBZ j k| ≤ momNorm j := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    change |torusMomentumBZ j k| ^ 2 ≤ (Real.sqrt (∑ i, torusMomentumBZ j i ^ 2)) ^ 2
    rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (torusMomentumBZ j i)) (Finset.mem_univ _)
  have hterm (k : Fin 4) : lpNorm (f k + h k) 2 μ ≤ 2 * momNorm j := by
    have hc := ou_phase_bond_sub_le j x k
    have hf' : lpNorm (f k) 2 μ ≤ |torusMomentumBZ j k| := by
      change lpNorm ((c x - c (x + unitSite k)) • fun φ => v φ (x + unitSite k)) 2 μ ≤ _
      rw [lpNorm_const_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hV _)).trans hc.1
    have hh' : lpNorm (h k) 2 μ ≤ |torusMomentumBZ j k| := by
      change lpNorm ((c x - c (x - unitSite k)) • fun φ => v φ (x - unitSite k)) 2 μ ≤ _
      rw [lpNorm_const_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hV _)).trans hc.2
    exact (lpNorm_add_le (hf k) (by norm_num)).trans
      ((add_le_add (hf'.trans (hp k)) (hh'.trans (hp k))).trans_eq (two_mul _).symm)
  exact (lpNorm_sum_le (fun k _ => (hf k).add (hh k)) (by norm_num)).trans <|
    (Finset.sum_le_sum fun k _ => hterm k).trans_eq (by simp; ring)

private theorem ou_l2InnerField_sub {μ : Measure (TorusField L)}
    (z v w : TorusField L → TorusSite L → ℂ)
    (hz : ∀ x, MemLp (fun φ => z φ x) 2 μ)
    (hv : ∀ x, MemLp (fun φ => v φ x) 2 μ)
    (hw : ∀ x, MemLp (fun φ => w φ x) 2 μ) :
    l2InnerField μ z (fun φ x => v φ x - w φ x) =
      l2InnerField μ z v - l2InnerField μ z w := by
  rw [ou_l2InnerField_eq_sum (k := fun φ x => v φ x - w φ x) hz (fun x => (hv x).sub (hw x)),
    ou_l2InnerField_eq_sum hz hv, ou_l2InnerField_eq_sum hz hw, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change l2Inner μ (fun φ => z φ x) ((fun φ => v φ x) - fun φ => w φ x) = _
  rw [ou_l2Inner_eq_inner (hz x) ((hv x).sub (hw x)), ou_l2Inner_eq_inner (hz x) (hv x),
    ou_l2Inner_eq_inner (hz x) (hw x)]
  change inner ℂ ((hz x).toLp _) (((hv x).sub (hw x)).toLp
    ((fun φ => v φ x) - fun φ => w φ x)) = _
  rw [MemLp.toLp_sub, inner_sub_right]

private theorem ou_corrector_phase_domain {μ : Measure (TorusField L)}
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : HVecDomain μ u U) (c : TorusSite L → ℂ) :
    HVecDomain μ (fun φ x => c x * u φ x) (fun x φ y => c x * U x φ y) := by
  simpa only [zero_mul, add_zero] using ou_corrector_domain_lincomb hu hu c (fun _ => 0)

/-- The zero-momentum resolvent maps the constant forcing of one to a
single-site corrector of norm at most one. -/
public theorem ou_corrector_zero_component_le_one (mass g : ℝ) (hg : 0 < g)
    {r : ℝ} (hr : 0 < r)
    {v : TorusField L → TorusSite L → ℂ}
    {V : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hv : IsCorrector (torusGibbs L mass g) mass g r v V)
    (hvS : ∀ x, ∀ᵐ φ ∂torusGibbs L mass g, v φ x = torusShift L x (fun ψ => v ψ 0) φ) :
    lpNorm (fun φ => v φ 0) 2 (torusGibbs L mass g) ≤ 1 := by
  let μ := torusGibbs L mass g
  let s := (r ^ 2)⁻¹
  have hV := hv.2.2.1
  have hVnorm := ou_corrector_component_norm mass g v (fun _ => 1)
    (fun x => (hV x).1.1) (fun _ => norm_one)
    (fun x => by simpa only [one_mul] using hvS x)
  let _ : IsProbabilityMeasure μ := DynExist.isProbabilityMeasure_torusGibbs L mass g hg
  have hVeq := hv.2.2.2 v V hV
  have hPair : l2InnerField μ v (fun _ _ => (s : ℂ)) =
      (s : ℂ) * l2InnerField μ v (fun _ _ => 1) := by
    unfold l2InnerField
    simp only [← integral_const_mul, Finset.mul_sum]
    congr 1
    funext φ
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : 0 ≤ s := inv_nonneg.mpr (sq_nonneg r)
  have hF (_x : TorusSite L) : lpNorm (fun _ : TorusField L => (s : ℂ)) 2 μ ≤ s := by
    simpa only [lpNorm_const' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs]
      using (le_refl s)
  have hb := ou_corrector_resolvent_component_le mass g hg hr hV hVnorm
    (fun _ _ => (s : ℂ)) (fun _ => memLp_const _) s hF (hVeq.trans hPair.symm)
  rwa [show r ^ 2 * s = 1 from mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')] at hb

/-- The single-site resolvent comparison for zero and nonzero momentum.
The sector hypotheses are supplied by the two instances of
`TorusSectorResponseBridge.Stmt`. -/
public theorem ou_corrector_momentum_diff_le (mass g : ℝ) (hg : 0 < g) (j : TorusSite L)
    {r : ℝ} (hr : 0 < r)
    {u v : TorusField L → TorusSite L → ℂ}
    {U V : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : IsHResolvent (torusGibbs L mass g) mass g r
      (fun _ x => Complex.exp (wavePhase j x * Complex.I)) u U)
    (hv : IsCorrector (torusGibbs L mass g) mass g r v V)
    (huS : ∀ x, ∀ᵐ φ ∂torusGibbs L mass g,
      u φ x = Complex.exp (wavePhase j x * Complex.I) * torusShift L x (fun ψ => u ψ 0) φ)
    (hvS : ∀ x, ∀ᵐ φ ∂torusGibbs L mass g, v φ x = torusShift L x (fun ψ => v ψ 0) φ) :
    lpNorm (fun φ => u φ 0 - v φ 0) 2 (torusGibbs L mass g) ≤ 8 * r ^ 2 * momNorm j := by
  let μ := torusGibbs L mass g
  let c := fun x => Complex.exp (wavePhase j x * Complex.I)
  let s := (r ^ 2)⁻¹
  let E := fun φ x => c x * v φ x
  let Q := fun x φ y => c x * V x φ y
  let d := fun φ x => u φ x - E φ x
  let D := fun x φ y => U x φ y - Q x φ y
  let f := fun φ x => -ouCorrectorPhaseError c v φ x
  have hc (x : TorusSite L) : ‖c x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hc₀ : c 0 = 1 := by simp [c, wavePhase]
  have hU := hu.2.2.1
  have hV := hv.2.2.1
  have hE : HVecDomain μ E Q := ou_corrector_phase_domain hV c
  have hD : HVecDomain μ d D := by
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg, d, D] using
      ou_corrector_domain_lincomb hU hE (fun _ => 1) (fun _ => -1)
  have hVnorm := ou_corrector_component_norm mass g v (fun _ => 1)
    (fun x => (hV x).1.1) (fun _ => norm_one)
    (fun x => by simpa only [one_mul] using hvS x)
  have hV₀ := ou_corrector_zero_component_le_one mass g hg hr hv hvS
  have hf (x : TorusSite L) : MemLp (fun φ => f φ x) 2 μ ∧ lpNorm (fun φ => f φ x) 2 μ ≤ 8 * momNorm j := by
    obtain ⟨hm, hb⟩ := ou_phaseError_norm j v (fun x => (hV x).1.1)
      (fun x => (hVnorm x).trans_le hV₀) x
    exact ⟨hm.neg, (lpNorm_fun_neg _ _ _).trans_le hb⟩
  have hdS (x : TorusSite L) : ∀ᵐ φ ∂μ, d φ x = c x * torusShift L x (fun ψ => d ψ 0) φ := by
    filter_upwards [huS x, hvS x] with φ hp hq
    change u φ x = c x * torusShift L x (fun ψ => u ψ 0) φ at hp
    simp only [d, E, hp, hq, hc₀, one_mul, torusShift, mul_sub]
  have hdnorm := ou_corrector_component_norm mass g d c (fun x => (hD x).1.1) hc hdS
  have hDc := ou_corrector_phase_domain hD (fun x => conj (c x))
  have hGauge := ou_corrector_form_phase mass g c hD hV hDc hE
  have heU := hu.2.2.2 d D hD
  have heV := hv.2.2.2 _ _ hDc
  have hφ := ou_l2InnerField_phase (μ := μ) c d v
  have hφ₁ := ou_l2InnerField_phase (μ := μ) c d (fun _ _ => 1)
  simp only [mul_one] at hφ₁
  have he : hForm μ mass g d D d D + (s : ℂ) * l2InnerField μ d d = l2InnerField μ d f := by
    have hdsub := ou_l2InnerField_sub d u E (fun x => (hD x).1.1)
      (fun x => (hU x).1.1) (fun x => (hE x).1.1)
    have heNeg : l2InnerField μ d f = -l2InnerField μ d (ouCorrectorPhaseError c v) := by
      unfold l2InnerField
      simp only [f, mul_neg, Finset.sum_neg_distrib, integral_neg]
    rw [ou_corrector_form_sub mass g hD hU hE, hdsub, heNeg, mul_sub]
    change hForm μ mass g d D u U - hForm μ mass g d D E Q +
      ((s : ℂ) * l2InnerField μ d u - (s : ℂ) * l2InnerField μ d E) = _
    change hForm μ mass g d D u U + (s : ℂ) * l2InnerField μ d u =
      (s : ℂ) * l2InnerField μ d (fun _ x => c x) at heU
    change l2InnerField μ d E = _ at hφ
    change hForm μ mass g (fun φ x => conj (c x) * d φ x)
        (fun x φ y => conj (c x) * D x φ y) v V +
      (s : ℂ) * l2InnerField μ (fun φ x => conj (c x) * d φ x) v =
        (s : ℂ) * l2InnerField μ (fun φ x => conj (c x) * d φ x) (fun _ _ => 1) at heV
    rw [hφ]
    rw [← hφ₁] at heV
    linear_combination heU - heV - hGauge
  have hb := ou_corrector_resolvent_component_le mass g hg hr hD hdnorm f
    (fun x => (hf x).1) (8 * momNorm j) (fun x => (hf x).2) he
  simpa only [d, E, hc₀, one_mul, mul_left_comm (r ^ 2) 8, mul_assoc] using hb

/-- Specialization of the estimate at line 4971 to the resolvents in the
sector bridge, without separate sector assumptions. -/
public theorem ou_response_corrector_momentum_diff_le (hBridge : TorusSectorResponseBridge.Stmt)
    (mass g : ℝ) (hg : 0 < g) (j : TorusSite L) {r : ℝ} (hr : 0 < r)
    (A A₀ : ℝ) (Z Z₀ : TorusField L → ℂ) (G G₀ : TorusField L → TorusSite L → ℂ)
    (hZ : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) r A Z G)
    (hZ₀ : IsResponse (torusGibbs L mass g) (wave 0) (waveCoeff 0) r A₀ Z₀ G₀)
    {u v : TorusField L → TorusSite L → ℂ}
    {U V : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : IsHResolvent (torusGibbs L mass g) mass g r
      (fun _ x => Complex.exp (wavePhase j x * Complex.I)) u U)
    (hv : IsCorrector (torusGibbs L mass g) mass g r v V) :
    lpNorm (fun φ => u φ 0 - v φ 0) 2 (torusGibbs L mass g) ≤ 8 * r ^ 2 * momNorm j := by
  have h₀ (x : TorusSite L) : Complex.exp (wavePhase (0 : TorusSite L) x * Complex.I) = 1 := by
    simp [wavePhase]
  have hv' : IsHResolvent (torusGibbs L mass g) mass g r
      (fun _ x => Complex.exp (wavePhase (0 : TorusSite L) x * Complex.I)) v V := by
    simpa only [h₀, IsCorrector] using hv
  exact ou_corrector_momentum_diff_le mass g hg j hr hu hv
    (hBridge L mass g hg r hr j A Z G hZ u U hu).2.1
    (fun x => by simpa only [h₀, one_mul] using (hBridge L mass g hg r hr 0 A₀ Z₀ G₀ hZ₀ v V hv').2.1 x)

end Phi44.Proofs
