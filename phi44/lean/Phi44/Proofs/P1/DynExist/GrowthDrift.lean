module

public import Phi44.Proofs.P1.DynExist.PairBound
public import Phi44.Proofs.P1.DynExist.DriftMoment

/-!
# The second moment of the drift of the torus solutions

Under a uniform bound on the sixth Gibbs moments, `𝔼 (drift(s,x))² ≤ 27((256 + m²) C₂ + g² C₆)`.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]
  {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

theorem TorusSys.lintegral_ext_pow_le (h : TorusSys P ξ lam g φT C) {k : ℕ} {Ck : ℝ}
    (hk : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ k) ∂torusGibbs (L M) (lam M) g ≤ ENNReal.ofReal Ck)
    (M : ℕ) {s : ℝ} (hs : 0 ≤ s) (z : Site) :
    ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) s ω z ^ k) ∂P ≤ ENNReal.ofReal Ck := by
  have : (fun ω => ENNReal.ofReal (ext (L M) (φT M) s ω z ^ k)) =
      fun ω => (fun φ : TorusField (L M) => ENNReal.ofReal (φ (toTorusSite (L M) z) ^ k)) (φT M s ω) :=
    funext fun ω => by rw [ext_apply_of_nonneg _ hs ω z]
  rw [this, ← lintegral_map' (f := fun φ : TorusField (L M) => ENNReal.ofReal (φ (toTorusSite (L M) z) ^ k))
    (by rw [(h.law M s hs).map_eq]; exact (by fun_prop : Measurable _).aemeasurable)
    (h.law M s hs).aemeasurable, (h.law M s hs).map_eq]
  exact hk M _

theorem TorusSys.lintegral_drift_sq_le (h : TorusSys P ξ lam g φT C) {C6 : ℝ} (hC6 : 0 ≤ C6)
    (h6 : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 6) ∂torusGibbs (L M) (lam M) g ≤
      ENNReal.ofReal C6) (M : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : Site) :
    ∫⁻ ω, ENNReal.ofReal (langevinDrift (lam M) g (ext (L M) (φT M) s ω) x ^ 2) ∂P ≤
      ENNReal.ofReal (27 * ((256 + lam M ^ 2) * C + g ^ 2 * C6)) := by
  set N := driftNbhd x with hN
  set m := lam M with hm
  have h256 : (0 : ℝ) ≤ 256 + m ^ 2 := add_nonneg (by norm_num) (sq_nonneg m)
  have hX2 : ∀ y ∈ N, AEMeasurable (fun ω => ext (L M) (φT M) s ω y ^ 2) P := fun y _ =>
    (h.aemeasurable_ext M hs y).pow_const 2
  have hX6 : ∀ y ∈ N, AEMeasurable (fun ω => ext (L M) (φT M) s ω y ^ 6) P := fun y _ =>
    (h.aemeasurable_ext M hs y).pow_const 6
  have hS2 : ∀ j ω, 0 ≤ ext (L M) (φT M) s ω j ^ 2 := fun j ω => sq_nonneg _
  have hS6 : ∀ j ω, 0 ≤ ext (L M) (φT M) s ω j ^ 6 := fun j ω => by positivity
  have hA : AEMeasurable (fun ω => (256 + m ^ 2) * ∑ y ∈ N, ext (L M) (φT M) s ω y ^ 2) P :=
    (Finset.aemeasurable_fun_sum _ hX2).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal (langevinDrift m g (ext (L M) (φT M) s ω) x ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (3 * ((256 + m ^ 2) * ∑ y ∈ N, ext (L M) (φT M) s ω y ^ 2 +
          g ^ 2 * ∑ y ∈ N, ext (L M) (φT M) s ω y ^ 6)) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (drift_sq_le m g _ x)
    _ = ENNReal.ofReal 3 * (ENNReal.ofReal (256 + m ^ 2) * ∑ y ∈ N, ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) s ω y ^ 2) ∂P +
          ENNReal.ofReal (g ^ 2) * ∑ y ∈ N, ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) s ω y ^ 6) ∂P) := by
        rw [lintegral_ofReal_const_mul (by norm_num),
          lintegral_ofReal_add (fun ω => mul_nonneg h256 (Finset.sum_nonneg fun j _ => hS2 j ω))
            (fun ω => mul_nonneg (sq_nonneg g) (Finset.sum_nonneg fun j _ => hS6 j ω)) hA,
          lintegral_ofReal_const_mul h256, lintegral_ofReal_const_mul (sq_nonneg g),
          lintegral_ofReal_sum hS2 hX2, lintegral_ofReal_sum hS6 hX6]
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (256 + m ^ 2) * (9 * ENNReal.ofReal C) +
          ENNReal.ofReal (g ^ 2) * (9 * ENNReal.ofReal C6)) := by
        have c9 : ((N.card : ℕ) : ℝ≥0∞) ≤ 9 := by exact_mod_cast card_driftNbhd_le x
        have e2 : ∑ y ∈ N, ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) s ω y ^ 2) ∂P ≤ 9 * ENNReal.ofReal C :=
          (Finset.sum_le_card_nsmul _ _ _ fun y _ => h.lintegral_ext_pow_le h.moment M hs y).trans
            (by rw [nsmul_eq_mul]; exact mul_le_mul_left c9 _)
        have e6 : ∑ y ∈ N, ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) s ω y ^ 6) ∂P ≤ 9 * ENNReal.ofReal C6 :=
          (Finset.sum_le_card_nsmul _ _ _ fun y _ => h.lintegral_ext_pow_le h6 M hs y).trans
            (by rw [nsmul_eq_mul]; exact mul_le_mul_left c9 _)
        gcongr
    _ = ENNReal.ofReal (27 * ((256 + m ^ 2) * C + g ^ 2 * C6)) := by
        have hC : 0 ≤ C := h.C_nonneg
        have h27 : ENNReal.ofReal 27 = ENNReal.ofReal 3 * 9 := by
          rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27), ENNReal.ofReal_add (mul_nonneg h256 hC)
          (mul_nonneg (sq_nonneg g) hC6), ENNReal.ofReal_mul h256, ENNReal.ofReal_mul (sq_nonneg g), h27]
        ring

end Phi44.Proofs.DynExist
