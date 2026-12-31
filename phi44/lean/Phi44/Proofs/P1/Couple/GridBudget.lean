module

public import Phi44.Proofs.P1.Couple.CutoffWeight
import Phi44.Proofs.P1.Couple.TorusCutoff

/-! The sum of the cutoff wave bounds, including the zero mode, in
the infinite-volume passage at paper line 3352. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped Topology

/-- On tori of side (Qb^M), the Fourier-tested finite-size cutoff
budget has the upper limit given by the spectral integral. -/
public theorem coupling_cutoff_grid_upper {b Q : ℕ} [NeZero b] [NeZero Q]
    (hb : 1 < b) (hQ : Even Q) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (v : Site →₀ ℝ)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) :
    let N (M : ℕ) := Q * b ^ M
    let W (M : ℕ) (j : TorusSite (N M)) :=
      let ω := omegaSymbol (torusMomentum j)
      let ρ := (Real.sqrt (ω + (((b ^ M : ℕ) : ℝ)⁻¹) ^ 2))⁻¹
      ‖latticeFourier v (torusMomentumBZ j)‖ ^ 2 * (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2
    ∀ ε > 0, ∀ᶠ M in atTop,
      (N M : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite (N M), W M j) ≤
        (1 + Real.log (1 + (Q : ℝ))) ^ 2 * ((2 * Real.pi)⁻¹ ^ 4 *
            ∫ p in brillouinZone, coupling_testWeight g v p) + ε := by
  intro N W ε hε
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos _)
  have hN : Tendsto N atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa only [N, Nat.cast_mul, Nat.cast_pow] using
      (tendsto_pow_atTop_atTop_of_one_lt hb').const_mul_atTop hQ'
  have he : ∀ᶠ M in atTop, Even (N M) := Eventually.of_forall fun _ => hQ.mul_right _
  let A := (1 + Real.log (1 + (Q : ℝ))) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hδ : 0 < ε / (2 * (A + 1)) := by positivity
  have ht := coupling_testWeight_grid_upper hN he hg v hω _ hδ
  let Z := ‖latticeFourier v 0‖ ^ 2
  have hz := (coupling_zero_mode_vanishes hb' hQ').const_mul Z
  simp only [mul_zero] at hz
  have hze := hz.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [ht, hze] with M htest hzero
  let s := b ^ M
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hzero' : W M 0 ≤ Z * (s : ℝ) ^ 2 := by
    have hzBZ : torusMomentumBZ (0 : TorusSite (N M)) = 0 := by
      funext i
      simp only [torusMomentumBZ, Pi.zero_apply, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero, zero_div]
    have hzω : omegaSymbol (torusMomentum (0 : TorusSite (N M))) = 0 := by
      simp [omegaSymbol, torusMomentum, ZMod.val_zero]
    dsimp only [W]
    rw [hzBZ, hzω, zero_add]
    change Z * (((Real.sqrt (((s : ℝ)⁻¹) ^ 2))⁻¹) /
      (g⁻¹ + Real.log (2 + (Real.sqrt (((s : ℝ)⁻¹) ^ 2))⁻¹))) ^ 2 ≤ Z * (s : ℝ) ^ 2
    rw [Real.sqrt_sq (inv_nonneg.mpr hs.le), inv_inv]
    have ht' : 1 ≤ g⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hg).2 (by simpa only [one_mul] using hg₁)
    have hlog : 0 ≤ Real.log (2 + (s : ℝ)) := Real.log_nonneg (by linarith only [hs])
    have hd := le_add_of_nonneg_right (a := g⁻¹) hlog
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_self hs.le (ht'.trans hd)) 2) (sq_nonneg _)
  have hterm (j : TorusSite (N M)) : W M j ≤
      A * coupling_testWeight g v (torusMomentumBZ j) +
        if j = 0 then Z * (s : ℝ) ^ 2 else 0 := by
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left (by rfl)]
      have hW0 : coupling_testWeight g v (torusMomentumBZ (0 : TorusSite (N M))) = 0 := by
        have hω0 : latticeSymbol (torusMomentumBZ (0 : TorusSite (N M))) = 0 := by
          simp [latticeSymbol, torusMomentumBZ]
        simp only [coupling_testWeight, hω0, div_zero, zero_mul]
      rwa [hW0, mul_zero, zero_add]
    · rw [ite_eq_right hj, add_zero]
      exact coupling_cutoff_testWeight (s := s) (Q := Q) hj hg hg₁ v
  have hsums := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq'] at hsums
  simp only [Finset.mem_univ, ite_true] at hsums
  have hbtest := mul_le_mul_of_nonneg_left htest hA
  have hzero'' : (N M : ℝ)⁻¹ ^ 4 * (Z * (s : ℝ) ^ 2) < ε / 2 := by
    have h00 : (N M : ℝ) = (Q : ℝ) * (b : ℝ) ^ M := by simp only [N, Nat.cast_mul, Nat.cast_pow]
    rw [h00, show (s : ℝ) = (b : ℝ) ^ M from Nat.cast_pow _ _]
    rw [mul_left_comm]
    exact hzero
  have herror : A * (ε / (2 * (A + 1))) ≤ ε / 2 := by
    have hh : A / (A + 1) ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)
    calc
      _ = ε / 2 * (A / (A + 1)) := by
        field_simp [show A + 1 ≠ 0 by positivity]
      _ ≤ _ := mul_le_of_le_one_right (half_pos hε).le hh
  calc
    _ ≤ (N M : ℝ)⁻¹ ^ 4 * (A * ∑ j : TorusSite (N M), coupling_testWeight g v (torusMomentumBZ j) +
        Z * (s : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsums (by positivity)
    _ = A * ((N M : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (N M), coupling_testWeight g v (torusMomentumBZ j)) +
        (N M : ℝ)⁻¹ ^ 4 * (Z * (s : ℝ) ^ 2) := by ring
    _ ≤ _ := by
      rw [mul_add] at hbtest
      linarith only [hbtest, herror, hzero'']

end Phi44.Proofs
