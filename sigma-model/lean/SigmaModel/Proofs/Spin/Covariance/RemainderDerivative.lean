module

public import SigmaModel.Proofs.Spin.Prediction.Basic
public import SigmaModel.Proofs.Spin.Output.Pole
public import SigmaModel.Proofs.Spin.Cutoff.Geometry
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator

/-!
# Site derivatives from a fixed-centre seminorm

L3704–L3707. A unit velocity at a noncentral site costs the reciprocal
of the seminorm's quadratic spatial weight. At the centre the common
rotation supplies the value term.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinPredictionBounds
open scoped ENNReal

/-- A noncentral tangent site derivative has precisely the inverse-square
spatial weight in the seminorm. -/
theorem noncentral_site_derivative {S : Finset Lattice} {n m : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o y : S) (hyo : y ≠ o) (b J A : ℝ) (hg : 0 < spinNoise b) (hA : 0 ≤ A)
    (F : (S → Amb n) → E) (hsemi : spinSemi o b J m F ≤ ENNReal.ofReal A)
    (q : Config S n) (hq : spinGood b 3 q) :
    spinSiteDeriv F q y ≤ ENNReal.ofReal
      (A * (spinSize o b J q).toReal ^ m / (spinNoise b * euclNorm (y.1 - o.1)^2)) := by
  classical
  have hdist : 0 < euclNorm (y.1 - o.1) := by
    have hn := ObsTorus.euclNorm_nonneg (y.1 - o.1)
    by_contra! hz
    have hzero := le_antisymm hz hn
    apply hyo
    apply Subtype.ext
    apply sub_eq_zero.mp
    funext j
    have hh := ObsTorus.coord_abs_le (y.1 - o.1) j
    rw [hzero, abs_le] at hh
    exact_mod_cast (le_antisymm hh.2 (by linarith [hh.1]) :
      ((y.1 - o.1) j : ℝ) = 0)
  let d := spinNoise b * euclNorm (y.1 - o.1)^2
  have hd : 0 < d := mul_pos hg (pow_pos hdist _)
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
  let u : S → Amb n := Pi.single y (d • v)
  have hu : SpinVelocity o b q u := by
    intro z
    by_cases hz : z = y
    · subst z
      simp only [u, Pi.single_eq_same, real_inner_smul_right, ht, mul_zero]
      refine ⟨trivial, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hd.le]
      exact mul_le_of_le_one_right hd.le hv
    · simpa [u, Pi.single_eq_of_ne hz] using mul_nonneg hg.le
        (sq_nonneg (euclNorm (z.1 - o.1)))
  have h := semi_read_real hA hsemi q hq u hu
  have he : u = d • Pi.single y v := by
    funext z
    by_cases hz : z = y
    · subst z
      simp [u]
    · simp [u, Pi.single_eq_of_ne hz]
  rw [he, map_smul, norm_smul, Real.norm_of_nonneg hd.le] at h
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ hd).2 (by rwa [mul_comm])

/-- For the centre velocity the fixed-pole estimate and equivariance give
a bound comprising the seminorm term and the value of the test. -/
theorem central_site_derivative {S : Finset Lattice} {n l m : ℕ}
    (o : S) (b J A : ℝ) (hg : 0 < spinNoise b) (hA : 0 ≤ A)
    (F : (S → Amb n) → Tensor n l) (heq : SpinTensorEquivariant F)
    (hsemi : spinSemi o b J m F ≤ ENNReal.ofReal A)
    (q : Config S n) (hq : spinGood b 3 q)
    (hF : DifferentiableAt ℝ F (ambientConfig q)) :
    spinSiteDeriv F q o ≤ ENNReal.ofReal
      (2 * (A * (spinSize o b J q).toReal ^ m / spinNoise b) +
        ((Fintype.card (Fin l → Fin n) : ℝ)^2 * l) * ‖F (ambientConfig q)‖) := by
  classical
  have hB (v : S → Amb n) (hv₀ : v o = 0) (hv : ‖v‖ ≤ 1)
      (ht : ∀ z, inner ℝ (q z : Amb n) (v z) = 0) :
      ‖fderiv ℝ F (ambientConfig q) v‖ ≤
        A * (spinSize o b J q).toReal ^ m / spinNoise b := by
    let u := spinNoise b • v
    have hu : SpinVelocity o b q u := by
      intro y
      refine ⟨by simp only [u, Pi.smul_apply, real_inner_smul_right, ht y, mul_zero], ?_⟩
      by_cases hyo : y = o
      · subst y
        simp [u, hv₀, euclNorm]
      · have hd : 1 ≤ euclNorm (y.1 - o.1) := by
          have hz : y.1 - o.1 ≠ 0 := fun h => hyo (Subtype.ext (sub_eq_zero.mp h))
          obtain ⟨j, hj⟩ : ∃ j : Fin 2, (y.1 - o.1) j ≠ 0 := by
            by_contra! hn
            exact hz (funext hn)
          have ha : (1 : ℤ) ≤ |(y.1 - o.1) j| := by
            have hp : 0 < |(y.1 - o.1) j| := abs_pos.mpr hj
            omega
          exact (by exact_mod_cast ha : (1 : ℝ) ≤ |((y.1 - o.1) j : ℝ)|).trans
            (ObsTorus.coord_abs_le _ j)
        change ‖spinNoise b • v y‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg hg.le]
        refine mul_le_mul_of_nonneg_left ?_ hg.le
        exact ((norm_le_pi_norm v y).trans hv).trans (one_le_pow₀ hd)
    have h := semi_read_real hA hsemi q hq u hu
    change ‖fderiv ℝ F (ambientConfig q) (spinNoise b • v)‖ ≤ _ at h
    rw [map_smul, norm_smul, Real.norm_of_nonneg hg.le] at h
    exact (le_div_iff₀ hg).2 (by rwa [mul_comm])
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
  exact ENNReal.ofReal_le_ofReal (SpinOutput.site_derivative_le heq q o o hF le_rfl hB v hv ht)

/-- Tangent derivatives agree on the interior of a good-chord region. -/
theorem tangent_agreement_good {S : Finset Lattice} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (q : Config S n) (v : S → Amb n)
    (hv : ∀ y, inner ℝ (q y : Amb n) (v y) = 0)
    (F G : (S → Amb n) → E)
    (hF : DifferentiableAt ℝ F (ambientConfig q))
    (hG : DifferentiableAt ℝ G (ambientConfig q)) {b a a' : ℝ}
    (hb : 1 < b) (haa : a < a') (hq : spinGood b a q)
    (he : ∀ r : Config S n, spinGood b a' r → F (ambientConfig r) = G (ambientConfig r)) :
    fderiv ℝ F (ambientConfig q) v = fderiv ℝ G (ambientConfig q) v := by
  let A (y : S) := spinGenerator (q y : Amb n) (v y)
  have hA (y : S) : SpinSkew (A y) :=
    (HorizontalGenerator.proof n (q y) (v y) (hv y)).1
  have hAv (y : S) : A y (q y) = v y :=
    (HorizontalGenerator.proof n (q y) (v y) (hv y)).2.1
  let c (t : ℝ) : Config S n := fun y =>
    ⟨rotationExpIso (A y) (hA y) t (q y), by
      rw [Metric.mem_sphere, dist_zero_right]
      rw [(rotationExpIso (A y) (hA y) t).norm_map]
      simp⟩
  let cf (t : ℝ) := ambientConfig (c t)
  have hzero : cf 0 = ambientConfig q := by
    funext y
    change (NormedSpace.exp ((0 : ℝ) • A y)) (q y) = q y
    rw [rotationExp_zero]
    rfl
  have hcurve : HasDerivAt cf v 0 := by
    apply hasDerivAt_pi.mpr
    intro y
    have h := hasDerivAt_rotationExp_apply (A y) 0 (q y)
    rw [rotationExp_zero] at h
    change HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A y)) (q y)) (v y) 0
    rw [← hAv y]
    exact h
  have hscale : 0 < spinNoise b * Real.log b ^ 2 :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) (pow_pos (Real.log_pos hb) _)
  have hnear (e : S × S) (he' : e ∈ spinBonds S) :
      ∀ᶠ t : ℝ in nhds 0, ‖cf t e.2 - cf t e.1‖ ≤ a' * spinNoise b * Real.log b ^ 2 := by
    have hc := hcurve.continuousAt
    have h := (((continuous_apply e.2).continuousAt.comp hc).sub
      ((continuous_apply e.1).continuousAt.comp hc)).norm
    have hlt : ‖cf 0 e.2 - cf 0 e.1‖ < a' * spinNoise b * Real.log b ^ 2 := by
      rw [hzero]
      exact (hq e he').trans_lt (by nlinarith only [mul_pos (sub_pos.mpr haa) hscale])
    exact (h.eventually_lt continuousAt_const hlt).mono fun _ ht => ht.le
  have hgood : ∀ᶠ t : ℝ in nhds 0, spinGood b a' (c t) :=
    (Finset.eventually_all (spinBonds S)).2 hnear
  have hf := hF.hasFDerivAt
  have hg := hG.hasFDerivAt
  rw [← hzero] at hf hg
  have hf' := hf.comp_hasDerivAt 0 hcurve
  have hg' := hg.comp_hasDerivAt 0 hcurve
  have heq : F ∘ cf =ᶠ[nhds 0] G ∘ cf := hgood.mono fun t ht => he (c t) ht
  rw [hzero] at hf' hg'
  exact (hf'.congr_of_eventuallyEq heq.symm).unique hg'

/-- The good-event derivative estimate for a cut-off remainder, with its
value contribution at the centre made explicit. The smaller good event
lies inside the plateau of the original cutoff. -/
theorem remainder_site_good {S : Finset Lattice} {n l m : ℕ}
    (o : S) (b J A : ℝ) (hb : 1 < b) (hA : 0 ≤ A)
    (N R : (S → Amb n) → Tensor n l)
    (hN : SpinCOne N) (hR : SpinTestNear b R) (heq : SpinTensorEquivariant R)
    (hsemi : spinSemi o b J m R ≤ ENNReal.ofReal (A * spinNoise b ^ 3))
    (he : ∀ q : Config S n, spinGood b 1 q → N (ambientConfig q) = R (ambientConfig q))
    (q : Config S n) (hq : spinGood b (1/2) q) (y : S) :
    spinSiteDeriv N q y ≤ ENNReal.ofReal
      (4 * A * spinNoise b ^ 2 * (spinSize o b J q).toReal ^ m /
        (1 + euclNorm (y.1-o.1))^2 +
          if y = o then ((Fintype.card (Fin l → Fin n) : ℝ)^2 * l) *
            ‖N (ambientConfig q)‖ else 0) := by
  classical
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hscale : 0 < spinNoise b * Real.log b ^ 2 :=
    mul_pos hg (pow_pos (Real.log_pos hb) _)
  have h₁ : spinGood b 1 q := fun e h => (hq e h).trans (by linarith)
  have h₃ : spinGood b 3 q := fun e h => (h₁ e h).trans (by linarith)
  obtain ⟨U,hU,hNc,hqU⟩ := hN
  obtain ⟨V,hV,hRc,hqV⟩ := hR
  have hNd := (hNc.contDiffAt (hU.mem_nhds (hqU q))).differentiableAt (by norm_num)
  have hRd := (hRc.contDiffAt (hV.mem_nhds (hqV q h₃))).differentiableAt (by norm_num)
  have hder : spinSiteDeriv N q y = spinSiteDeriv R q y := by
    unfold spinSiteDeriv
    refine iSup_congr fun v => iSup_congr fun hv => iSup_congr fun ht => ?_
    have htan (z : S) :
        inner ℝ (q z : Amb n) ((Pi.single (M := fun _ : S => Amb n) y v) z) = 0 := by
      by_cases hz : z = y
      · subst z; simpa using ht
      · simp [Pi.single_eq_of_ne hz]
    rw [tangent_agreement_good q (Pi.single y v) htan N R hNd hRd hb
      (by norm_num : (1/2 : ℝ) < 1) hq he]
  rw [hder]
  have hnonneg : 0 ≤ A * spinNoise b^3 := by positivity
  by_cases hy : y = o
  · subst y
    refine (central_site_derivative o b J _ hg hnonneg R heq hsemi q h₃ hRd).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [he q h₁, ite_eq_left rfl]
    norm_num [euclNorm]
    have hpos : 0 ≤ A * spinNoise b ^ 2 * (spinSize o b J q).toReal ^ m := by positivity
    rw [show A * spinNoise b ^ 3 * (spinSize o b J q).toReal ^ m / spinNoise b =
      A * spinNoise b ^ 2 * (spinSize o b J q).toReal ^ m by field_simp]
    linarith
  · refine (noncentral_site_derivative o y hy b J _ hg hnonneg R hsemi q h₃).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [ite_eq_right hy, add_zero]
    have hdist : 1 ≤ euclNorm (y.1-o.1) :=
      SpinCutoffBounds.one_le_distance (fun hh => hy (Subtype.ext hh))
    have hd : 0 < euclNorm (y.1-o.1) := by linarith
    rw [show A * spinNoise b ^ 3 * (spinSize o b J q).toReal ^ m /
        (spinNoise b * euclNorm (y.1-o.1)^2) =
        (A * spinNoise b ^ 2 * (spinSize o b J q).toReal ^ m) /
          euclNorm (y.1-o.1)^2 by field_simp]
    have hsq : (1+euclNorm (y.1-o.1))^2 ≤ 4*euclNorm (y.1-o.1)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdist) (by linarith :
        0 ≤ 3 * euclNorm (y.1-o.1) + 1)]
    apply (div_le_div_iff₀ (sq_pos_of_pos hd) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ A * spinNoise b ^ 2 * (spinSize o b J q).toReal ^ m by positivity)]

end SigmaModel.SpinCovarianceProof
