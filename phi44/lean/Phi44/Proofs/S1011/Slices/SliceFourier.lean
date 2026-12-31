module

public import Phi44.Proofs.S1011.Slices.Coordinates
public import Phi44.Proofs.S1011.Slices.Fourier
public import Phi44.Proofs.S1011.Slices.Representation
public import Phi44.Proofs.S1011.Slices.SiteGeometry
public import Phi44.Proofs.S1011.Slices.ReflectionLimit
import Phi44.Proofs.S1011.Slices.Hankel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Lattice layers and transverse Fourier variables

Axial layers carry arbitrary trigonometric polynomials in the transverse
variables. In a diagonal layer the same polynomials appear with a phase
depending on its layer index (paper, lines 3157–3161).
-/

noncomputable section

open MeasureTheory Set Finset Filter Complex
open scoped ComplexConjugate

namespace Phi44.Proofs.Poisson

/-- The three plane reflections used in the slice argument. -/
public inductive SliceReflection
  | axisSite
  | axisBond
  | diagonalSite

namespace SliceReflection

@[expose] public def reflect : SliceReflection → Site → Site
  | .axisSite => siteReflection 0 0
  | .axisBond => Poisson.axisBond
  | .diagonalSite => siteReflection 0 1

@[expose] public def shift : SliceReflection → ℤ
  | .axisBond => 1
  | _ => 0

/-- For the diagonal the first transverse coordinate is twice `p'₁`. -/
@[expose] public def coordinates : SliceReflection → (Fin 4 → ℝ) → (Fin 4 → ℝ)
  | .diagonalSite => diagCoordinates
  | _ => id

/-- The corresponding slice as a function of its normal parameter. -/
@[expose] public def slice (r : SliceReflection) (G : (Fin 4 → ℝ) → ℝ)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ := G (r.coordinates (Fin.cons t u))

/-- Sites parametrized by layer index and transverse lattice point. The
minus sign in the transverse parametrization matches the Fourier tests. -/
@[expose] public def layerSite (r : SliceReflection) (j : ℤ) (z : Fin 3 → ℤ) : Site :=
  match r with
  | .axisSite => Fin.cons j (-z)
  | .axisBond => Fin.cons (j + 1) (-z)
  | .diagonalSite => ![j - z 0, z 0, -z 1, -z 2]

private def char (k : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * k * t)

private theorem char_add (k l : ℤ) (t : ℝ) : char k t * char l t = char (k + l) t := by
  rw [char, char, char, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem char_conj (k : ℤ) (t : ℝ) : conj (char k t) = char (-k) t := by
  simp only [char, ← Complex.exp_conj, map_mul, Complex.conj_I, map_intCast,
    Complex.conj_ofReal, Int.cast_neg, neg_mul, mul_neg]

private theorem char_norm (k : ℤ) (t : ℝ) : ‖char k t‖ = 1 := by
  simp [char, Complex.norm_exp, Complex.mul_re]

private def phase (r : SliceReflection) (j : ℤ) (u : Fin 3 → ℝ) : ℂ :=
  match r with
  | .diagonalSite => char j (u 0 / 2)
  | _ => 1

private theorem phase_norm (r : SliceReflection) (j : ℤ) (u : Fin 3 → ℝ) :
    ‖phase r j u‖ = 1 := by cases r <;> simp [phase, char_norm]

private def transverseWave (z : Fin 3 → ℤ) (u : Fin 3 → ℝ) : ℂ :=
  Complex.exp (-((∑ i, u i * (z i : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem cons_two {A : Type*} (t : A) (u : Fin 3 → A) :
    Fin.cons (α := fun _ : Fin 4 => A) t u 2 = u 1 := @Fin.cons_succ 3 (fun _ => A) t u (1 : Fin 3)

private theorem cons_three {A : Type*} (t : A) (u : Fin 3 → A) :
    Fin.cons (α := fun _ : Fin 4 => A) t u 3 = u 2 := @Fin.cons_succ 3 (fun _ => A) t u (2 : Fin 3)

private theorem wave_layer (r : SliceReflection) (j : ℤ) (z : Fin 3 → ℤ) (t : ℝ) (u : Fin 3 → ℝ) :
    wave (r.layerSite j z) (r.coordinates (Fin.cons t u)) =
      (phase r j u * char (j + r.shift) t) * transverseWave z u := by
  cases r <;>
    simp only [wave, momentumDot, phase, char, coordinates, layerSite, shift, transverseWave,
      one_mul, ← Complex.exp_add]
  all_goals
    congr 1
    simp [Fin.sum_univ_four, Fin.sum_univ_three, diagCoordinates, cons_two, cons_three]
    ring

private theorem wave_layer_reflected (r : SliceReflection) (j : ℤ) (z : Fin 3 → ℤ)
    (t : ℝ) (u : Fin 3 → ℝ) :
    wave (r.reflect (r.layerSite j z)) (r.coordinates (Fin.cons t u)) =
      (phase r j u * char (-j) t) * transverseWave z u := by
  cases r <;>
    simp only [wave, momentumDot, phase, char, coordinates, layerSite, transverseWave,
      one_mul, ← Complex.exp_add, reflect]
  all_goals
    congr 1
    simp [Fin.sum_univ_four, Fin.sum_univ_three, diagCoordinates, cons_two, cons_three, siteReflection, Poisson.axisBond,
      Equiv.swap_apply_of_ne_of_ne]
    ring

/-- The weight of a transverse polynomial times a layer polynomial factors
as their product in the momentum coordinates. -/
private theorem wave_sum (r : SliceReflection) {M : ℕ} (ξ : Fin M → ℂ)
    (a : (Fin 3 → ℤ) →₀ ℂ) (t : ℝ) (u : Fin 3 → ℝ)
    (b : Bool) :
    (∑ k : Fin M × a.support,
      ξ k.1 * a k.2 * wave ((if b then r.reflect else id) (r.layerSite (k.1 : ℕ) k.2))
        (r.coordinates (Fin.cons t u))) =
      (∑ j : Fin M, ξ j * phase r (j : ℕ) u *
        char (if b then -(j : ℕ) else (j : ℕ) + r.shift) t) * trigPoly a u := by
  have hw (j : ℤ) (z : Fin 3 → ℤ) :
      wave ((if b then r.reflect else id) (r.layerSite j z)) (r.coordinates (Fin.cons t u)) =
        phase r j u * char (if b then -j else j + r.shift) t * transverseWave z u := by
    cases b
    · exact wave_layer r j z t u
    · exact wave_layer_reflected r j z t u
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold trigPoly Finsupp.sum
  rw [← Finset.sum_coe_sort a.support, mul_sum]
  exact sum_congr rfl fun z _ => by
    rw [hw]
    simp only [transverseWave]
    ring

private theorem char_continuous (k : ℤ) : Continuous (char k) := by
  unfold char
  fun_prop

private theorem phase_continuous (r : SliceReflection) (k : ℤ) : Continuous (phase r k) := by
  cases r
  · exact continuous_const
  · exact continuous_const
  · exact (char_continuous k).comp ((continuous_apply _).div_const _)

public abbrev timeMeasure := (volume : Measure ℝ).restrict (Ico (-Real.pi) Real.pi)
public abbrev transverseMeasure := (volume : Measure (Fin 3 → ℝ)).restrict (fourierBox 3)

private theorem coeff_eq (F : ℝ → ℝ) (k : ℤ) :
    sliceCoeff F k = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t, char k t * (F t : ℂ) ∂timeMeasure := by
  rw [sliceCoeff, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← integral_Ico_eq_integral_Ioc]
  rfl

private theorem coordinates_integral (r : SliceReflection) {F : (Fin 4 → ℝ) → ℂ}
    (hF : IntegrableOn F (fourierBox 4))
    (hper : ∀ (z : Site) p, F ((fun i => (z i : ℝ) * (2 * Real.pi)) + p) = F p) :
    IntegrableOn (F ∘ r.coordinates) (fourierBox 4) ∧
      ∫ p in fourierBox 4, F p = ∫ p in fourierBox 4, (F ∘ r.coordinates) p := by
  cases r
  · exact ⟨hF, rfl⟩
  · exact ⟨hF, rfl⟩
  · exact diagonal_change hper hF

private theorem slice_prod_integrable (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (k : ℤ) :
    Integrable (fun p : ℝ × (Fin 3 → ℝ) => char k p.1 * (r.slice G p.2 p.1 : ℂ))
      (timeMeasure.prod transverseMeasure) := by
  have hGc : IntegrableOn (fun p => (G p : ℂ)) (fourierBox 4) := by
    have h : Integrable G (volume.restrict (fourierBox 4)) := fourierBox_restrict.symm ▸ hG.1
    exact h.ofReal
  have hC := (r.coordinates_integral hGc (fun z p => by rw [periodic_lattice hG.2.1 z p])).1
  have hp := (integral_box4_split hC).1
  exact hp.bdd_mul (c := 1) ((char_continuous k).comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun p => (char_norm k p.1).le)

private theorem slice_coeff_integrable (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (k : ℤ) :
    Integrable (fun u => sliceCoeff (r.slice G u) k) transverseMeasure := by
  simp_rw [coeff_eq]
  exact ((r.slice_prod_integrable hG k).integral_prod_right).const_mul _

/-- Fubini gives integrability on almost every slice of the fundamental box. -/
public theorem slice_ae_integrable (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) :
    ∀ᵐ u ∂transverseMeasure, IntervalIntegrable (r.slice G u) volume (-Real.pi) Real.pi := by
  filter_upwards [(r.slice_prod_integrable hG 0).prod_left_ae] with u hu
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith [Real.pi_pos])).2
  have hh : Integrable (fun t => (char 0 t * (r.slice G u t : ℂ)).re) timeMeasure := hu.re
  change Integrable (r.slice G u) timeMeasure
  exact hh.congr (ae_of_all _ fun t => by
    simp only [char, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_re])

private def layerForm (r : SliceReflection) (G : (Fin 4 → ℝ) → ℝ) (u : Fin 3 → ℝ)
    {M : ℕ} (ξ : Fin M → ℂ) : ℂ :=
  ∑ j : Fin M, ∑ k : Fin M,
    conj (ξ j * phase r (j : ℕ) u) * (ξ k * phase r (k : ℕ) u) *
      sliceCoeff (r.slice G u) (-((j : ℕ) + (k : ℕ) + r.shift))

private theorem layerForm_integrable (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) {M : ℕ} (ξ : Fin M → ℂ) :
    Integrable (fun u => layerForm r G u ξ) transverseMeasure := by
  unfold layerForm
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
  refine (r.slice_coeff_integrable hG _).bdd_mul (c := ‖ξ j‖ * ‖ξ k‖)
    (((Complex.continuous_conj.comp (continuous_const.mul (phase_continuous r _))).mul
      (continuous_const.mul (phase_continuous r _))).aestronglyMeasurable)
    (ae_of_all _ fun u => ?_)
  simp only [norm_mul, Complex.norm_conj, phase_norm, mul_one, le_refl]

private theorem wave_form_integrable {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) {T : Type*} [Fintype T]
    (x y : T → Site) (v : T → ℂ) :
    IntegrableOn (fun p => conj (∑ k, v k * wave (x k) p) *
      (∑ k, v k * wave (y k) p) * (G p : ℂ)) (fourierBox 4) := by
  have hGc : IntegrableOn (fun p => (G p : ℂ)) (fourierBox 4) := by
    have h : Integrable G (volume.restrict (fourierBox 4)) := fourierBox_restrict.symm ▸ hG.1
    exact h.ofReal
  have hc (z : T → Site) : Continuous (fun p => ∑ k, v k * wave (z k) p) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (wave_continuous _)
  have hb (z : T → Site) (p : Fin 4 → ℝ) : ‖∑ k, v k * wave (z k) p‖ ≤ ∑ k, ‖v k‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun k _ => by rw [norm_mul, wave_norm, mul_one])
  refine hGc.bdd_mul (c := (∑ k, ‖v k‖) ^ 2)
    ((Complex.continuous_conj.comp (hc x)).mul (hc y)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul (hb x p) (hb y p) (norm_nonneg _) (sum_nonneg fun k _ => norm_nonneg _)

private theorem wave_form_periodic {g : ℝ} {G : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g G)
    {T : Type*} [Fintype T] (x y : T → Site) (v : T → ℂ) (z : Site) (p : Fin 4 → ℝ) :
    let F (p : Fin 4 → ℝ) := conj (∑ k, v k * wave (x k) p) *
      (∑ k, v k * wave (y k) p) * (G p : ℂ)
    F ((fun i => (z i : ℝ) * (2 * Real.pi)) + p) = F p := by
  dsimp only
  simp_rw [wave_periodic _ z p, periodic_lattice hG.2.1 z p]

private theorem twoPi_mul_coeff (F : ℝ → ℝ) (k : ℤ) :
    (2 * Real.pi : ℂ) * sliceCoeff F k = ∫ t, char k t * (F t : ℂ) ∂timeMeasure := by
  rw [coeff_eq, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast Real.two_pi_pos.ne'

/-- The box integral of a layered test from reflection positivity is the
transverse integral of its Hankel form against the squared polynomial. -/
private theorem layer_integral (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) {M : ℕ} (ξ : Fin M → ℂ) (a : (Fin 3 → ℤ) →₀ ℂ) :
    let x (k : Fin M × a.support) := r.layerSite (k.1 : ℕ) k.2
    let v (k : Fin M × a.support) := ξ k.1 * a k.2
    (∫ p in fourierBox 4, conj (∑ k, v k * wave (x k) p) *
      (∑ k, v k * wave (r.reflect (x k)) p) * (G p : ℂ)) =
      (2 * Real.pi : ℂ) * ∫ u, ((‖trigPoly a u‖ ^ 2 : ℝ) : ℂ) * layerForm r G u ξ ∂transverseMeasure := by
  intro x v
  let F (p : Fin 4 → ℝ) := conj (∑ k, v k * wave (x k) p) *
      (∑ k, v k * wave (r.reflect (x k)) p) * (G p : ℂ)
  obtain ⟨hFi, he⟩ := r.coordinates_integral (F := F)
    (wave_form_integrable hG x (r.reflect ∘ x) v) (wave_form_periodic hG x (r.reflect ∘ x) v)
  rw [he, (integral_box4_split hFi).2, ← integral_const_mul]
  apply integral_congr_ae
  have hint : ∀ᵐ u ∂transverseMeasure, ∀ j k : Fin M,
      Integrable (fun t => char (-((j : ℕ) + (k : ℕ) + r.shift)) t *
        (r.slice G u t : ℂ)) timeMeasure :=
    eventually_all.2 fun j => eventually_all.2 fun k => (r.slice_prod_integrable hG _).prod_left_ae
  filter_upwards [hint] with u hu
  let W := ((‖trigPoly a u‖ ^ 2 : ℝ) : ℂ)
  let A (j : Fin M) := ξ j * phase r (j : ℕ) u
  let C (j k : Fin M) := W * (conj (A j) * A k)
  have hExpand (t : ℝ) : (F ∘ r.coordinates) (Fin.cons t u) =
      ∑ j : Fin M, ∑ k : Fin M, C j k *
        (char (-((j : ℕ) + (k : ℕ) + r.shift)) t * (r.slice G u t : ℂ)) := by
    have h₁ := r.wave_sum ξ a t u false
    have h₂ := r.wave_sum ξ a t u true
    dsimp only [F, Function.comp_apply, x, v]
    rw [show (∑ k : Fin M × a.support, ξ k.1 * a k.2 * wave (r.layerSite (k.1 : ℕ) k.2)
          (r.coordinates (Fin.cons t u))) = _ from h₁,
      show (∑ k : Fin M × a.support, ξ k.1 * a k.2 * wave (r.reflect (r.layerSite (k.1 : ℕ) k.2))
          (r.coordinates (Fin.cons t u))) = _ from h₂]
    simp only [Bool.false_eq_true, ite_false, ite_true, map_mul, map_sum, char_conj]
    generalize hU : (∑ j : Fin M, conj (ξ j) * conj (phase r (j : ℕ) u) *
      char (-((j : ℕ) + r.shift)) t) = U
    generalize hV : (∑ k : Fin M, ξ k * phase r (k : ℕ) u * char (-(k : ℕ)) t) = V
    calc
      _ = (conj (trigPoly a u) * trigPoly a u) * (U * V) * (r.slice G u t : ℂ) := by
        unfold slice
        ring
      _ = _ := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← hU, ← hV, sum_mul]
        simp only [mul_sum, sum_mul]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        have hc : char (-((j : ℕ) + r.shift)) t * char (-(k : ℕ)) t =
            char (-((j : ℕ) + (k : ℕ) + r.shift)) t := by
          rw [char_add]
          congr 1
          ring
        rw [← hc]
        simp only [A, C, W, map_mul]
        ring

  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => (hu j k).const_mul _)]
  simp_rw [integral_finsetSum _ (fun k _ => (hu _ k).const_mul _),
    integral_const_mul, ← twoPi_mul_coeff]
  simp only [C, W, A, layerForm, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- For a real slice the coefficients at opposite indices are conjugates. -/
public theorem sliceCoeff_neg (F : ℝ → ℝ) (k : ℤ) :
    sliceCoeff F (-k) = conj (sliceCoeff F k) := by
  rw [coeff_eq, coeff_eq, map_mul, ← integral_conj]
  congr 1
  · simp [map_inv₀, Complex.conj_ofReal, map_ofNat]
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [map_mul, char_conj, Complex.conj_ofReal]

private theorem layer_localized (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) {M : ℕ} (ξ : Fin M → ℂ)
    (hs : ∀ x y, twoPoint g (r.reflect y - x) = twoPoint g (r.reflect x - y))
    (hrp : ∀ (a : (Fin 3 → ℤ) →₀ ℂ) (v : Fin M × a.support → ℝ),
      0 ≤ ∑ j, ∑ k, (v j * v k) *
        twoPoint g (r.reflect (r.layerSite (k.1 : ℕ) k.2) - r.layerSite (j.1 : ℕ) j.2)) :
    ∀ᵐ u ∂transverseMeasure, (layerForm r G u ξ).im = 0 ∧ 0 ≤ (layerForm r G u ξ).re := by
  apply ae_real_nonneg_of_trig (layerForm_integrable r hG ξ)
  intro a
  let x (k : Fin M × a.support) := r.layerSite (k.1 : ℕ) k.2
  let v (k : Fin M × a.support) := ξ k.1 * a k.2
  obtain ⟨c, hc, he⟩ := complex_quadratic_nonneg
    (fun j k => twoPoint g (r.reflect (x k) - x j)) (fun j k => hs (x j) (x k)) (hrp a) v
  have h := wave_pairing hG x (r.reflect ∘ x) v
  change _ = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) *
    ∑ j, ∑ k, conj (v j) * v k * (twoPoint g (r.reflect (x k) - x j) : ℂ) at h
  have hw := (r.layer_integral hG ξ a)
  change (∫ p in fourierBox 4, conj (∑ k, v k * wave (x k) p) *
      (∑ k, v k * wave ((r.reflect ∘ x) k) p) * (G p : ℂ)) = _ at hw
  rw [he, hw] at h
  have hfinal : (∫ u, ((‖trigPoly a u‖ ^ 2 : ℝ) : ℂ) * layerForm r G u ξ ∂transverseMeasure) =
      (((2 * Real.pi) ^ 3 * c : ℝ) : ℂ) := by
    have hn : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    apply mul_left_cancel₀ hn
    rw [h]
    push_cast
    ring
  simp_rw [← Complex.ofReal_pow]
  rw [hfinal, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg (by positivity) hc⟩

/-- After localization remove the diagonal layer phases, a unitary diagonal
change of weights. The countable set of rational complex tests suffices. -/
public theorem layer_forms (r : SliceReflection) {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G)
    (hs : ∀ x y, twoPoint g (r.reflect y - x) = twoPoint g (r.reflect x - y))
    (hrp : ∀ (M : ℕ) (a : (Fin 3 → ℤ) →₀ ℂ) (v : Fin M × a.support → ℝ),
      0 ≤ ∑ j, ∑ k, (v j * v k) *
        twoPoint g (r.reflect (r.layerSite (k.1 : ℕ) k.2) - r.layerSite (j.1 : ℕ) j.2)) :
    ∀ᵐ u ∂transverseMeasure, ∀ (M : ℕ) (x : Fin M → ℝ),
      let d := ∑ j : Fin M, ∑ k : Fin M, conj ((x j : ℂ)) * (x k : ℂ) *
        sliceCoeff (r.slice G u) (-((j : ℕ) + (k : ℕ) + r.shift))
      d.im = 0 ∧ 0 ≤ d.re := by
  let rat (q : ℚ × ℚ) : ℂ := (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I)
  have haq : ∀ᵐ u ∂transverseMeasure, ∀ (M : ℕ) (q : Fin M → ℚ × ℚ),
      (layerForm r G u (rat ∘ q)).im = 0 ∧ 0 ≤ (layerForm r G u (rat ∘ q)).re :=
    ae_all_iff.2 fun M => ae_all_iff.2 fun q => layer_localized r hG (rat ∘ q) hs (hrp M)
  filter_upwards [haq] with u hu M x
  let K (j k : Fin M) := conj (phase r (j : ℕ) u) * phase r (k : ℕ) u *
      sliceCoeff (r.slice G u) (-((j : ℕ) + (k : ℕ) + r.shift))
  have hre (v : Fin M → ℂ) : (∑ j, ∑ k, conj (v j) * v k * K j k) = layerForm r G u v := by
    unfold K layerForm
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [map_mul]; ring
  let v (j : Fin M) : ℂ := (x j : ℂ) * conj (phase r (j : ℕ) u)
  have hv := forms_of_rational K (fun q => by
    change (∑ j, ∑ k, conj ((rat ∘ q) j) * (rat ∘ q) k * K j k).im = 0 ∧
      0 ≤ (∑ j, ∑ k, conj ((rat ∘ q) j) * (rat ∘ q) k * K j k).re
    rw [hre]
    exact hu M q) v
  rw [hre] at hv
  have hv' (j : Fin M) : v j * phase r (j : ℕ) u = (x j : ℂ) := by
    dsimp only [v]
    rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      phase_norm, one_pow, Complex.ofReal_one, mul_one]
  simpa only [layerForm, hv'] using hv

private theorem coordinates_measurePreserving (r : SliceReflection) :
    MeasurePreserving r.coordinates volume volume := by
  cases r
  · exact MeasurePreserving.id volume
  · exact MeasurePreserving.id volume
  · exact diagCoordinates_measurePreserving

/-- Global nonnegativity of the density restricts to almost every slice. -/
public theorem slice_ae_nonneg (r : SliceReflection) {G : (Fin 4 → ℝ) → ℝ}
    (hG : ∀ᵐ p ∂volume, 0 ≤ G p) :
    ∀ᵐ u ∂transverseMeasure, ∀ᵐ t : ℝ ∂volume, t ∈ Ioc (-Real.pi) Real.pi → 0 ≤ r.slice G u t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have he : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) := by
    simpa only [volume_pi] using measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) 0
  have hes : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) volume := he.symm e
  have heq (p : ℝ × (Fin 3 → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    change Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 = _
    exact Fin.insertNth_zero' _ _
  have h := ((r.coordinates_measurePreserving).comp hes).quasiMeasurePreserving.ae hG
  have hprod : ∀ᵐ p ∂timeMeasure.prod transverseMeasure, 0 ≤ r.slice G p.2 p.1 := by
    rw [Measure.prod_restrict]
    apply ae_restrict_of_ae
    simpa only [Function.comp_apply, heq, slice] using h
  have hswap := (Measure.measurePreserving_swap (μ := transverseMeasure)
    (ν := timeMeasure)).quasiMeasurePreserving.ae hprod
  have htwo := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [htwo] with u hu
  rw [← ae_restrict_iff' measurableSet_Ioc, ← restrict_Ico_eq_restrict_Ioc]
  exact hu

end SliceReflection

end Phi44.Proofs.Poisson
