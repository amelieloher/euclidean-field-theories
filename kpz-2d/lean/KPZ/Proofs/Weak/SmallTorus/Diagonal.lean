module

public import KPZ.Proofs.Sec08.Resolvent.BlockKernel
import KPZ.Proofs.Sec08.Resolvent.Convolution
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
public import KPZ.Proofs.Sec08.Resolvent.Cutoff
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.ParticleHeat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import KPZ.Proofs.Weak.SmallTorus.HeatBounds
import KPZ.Proofs.Weak.SmallTorus.Convolution

/-!
# The diagonal and large-cutoff bounds for the pair blocks

Copy of `lean/KPZ/Proofs/Sec08/Resolvent/Diagonal.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

The diagonal Schur estimate is Step 2 of the proof of Lemma 8.4. The bound from
the supremum of the interaction density works for every block and is used
in the large-cutoff case of Step 3.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

public theorem resolvent_diagonal_row (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hdl : ENNReal.ofReal d ≤ l) (lam : ℝ) {n : ℕ} (hn : n = 2 ∨ n = 3)
    (e : ResolventPair n) (x : Fin n → Plane) :
    (∫⁻ y, freeResolventKernel lam x y * (ENNReal.ofReal (pairFactor η d l e y)) ^ (2 : ℕ)) ≤
      ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-lam * s) * resolventCutoff η d s) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hm : Measurable (fun y : Fin n → Plane =>
      (ENNReal.ofReal (pairFactor η d l e y)) ^ (2 : ℕ)) :=
    (resolvent_measurable_pairFactor η hd hl₀ e).pow_const (2 : ℕ)
  rw [resolvent_freeResolvent_row lam x hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hF : Measurable (fun z => ENNReal.ofReal (periodize l (rescale d η.autocorr) z)) :=
    (resolvent_continuous_periodize_autocorr η hd hl₀).measurable.ennreal_ofReal
  simp_rw [resolvent_pairFactor_sq η hd hl₀ hdl]
  rw [resolvent_particleHeat_pair hs hn x e.2.ne hF]
  exact mul_le_mul' le_rfl (resolvent_periodized_convolution_le η hl hd hs hdl _)

public theorem resolvent_block_row_small (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hdl : ENNReal.ofReal d ≤ l) {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (e : ResolventPair n) (x : Fin n → Plane) :
    (∫⁻ y, freeResolventKernel lam x y * (ENNReal.ofReal (pairFactor η d l e y)) ^ (2 : ℕ)) ≤
      ENNReal.ofReal (η.autocorr 0 / (lam * d ^ 2)) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let D := rescale d η.autocorr 0
  have hD : 0 ≤ D := resolvent_rescale_autocorr_nonneg η 0
  have hm : Measurable (fun y : Fin n → Plane =>
      (ENNReal.ofReal (pairFactor η d l e y)) ^ (2 : ℕ)) :=
    (resolvent_measurable_pairFactor η hd hl₀ e).pow_const (2 : ℕ)
  rw [resolvent_freeResolvent_row lam x hm]
  calc
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-lam * s)) * ENNReal.ofReal D := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hY : (∫⁻ y : Fin n → Plane,
          (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) *
            (ENNReal.ofReal (pairFactor η d l e y)) ^ (2 : ℕ)) ≤ ENNReal.ofReal D := by
        calc
          _ ≤ ∫⁻ y : Fin n → Plane,
              (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) * ENNReal.ofReal D := by
            apply lintegral_mono
            intro y
            change _ * (ENNReal.ofReal (pairFactor η d l e y)) ^ (2 : ℕ) ≤
              (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) * ENNReal.ofReal D
            rw [resolvent_pairFactor_sq η hd hl₀ hdl]
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
              (resolvent_periodize_autocorr_bounds η hd hl₀ hdl _).2)
          _ = _ := by
            have hh : Measurable (fun y : Fin n → Plane =>
                ∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) := by
              apply Finset.measurable_prod
              intro i _
              have hproj : Measurable (fun y : Fin n → Plane => y i) := measurable_pi_apply i
              exact ENNReal.measurable_ofReal.comp (resolvent_measurable_heatKernel.comp
                ((measurable_const (a := s)).prodMk (hproj.sub (measurable_const (a := x i)))))
            rw [lintegral_mul_const _ hh, resolvent_lintegral_particle_heat hs x, one_mul]
      exact mul_le_mul' le_rfl hY
    _ = _ := by
      have hi := integrableOn_exp_mul_Ioi (a := -lam) (c := 0) (neg_neg_of_pos hlam)
      have hm' : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-lam * s))) := by fun_prop
      rw [lintegral_mul_const _ hm',
        ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
        integral_exp_mul_Ioi (neg_neg_of_pos hlam), mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [D, rescale, smul_zero]
      ring

end KPZ.SmallTorus
