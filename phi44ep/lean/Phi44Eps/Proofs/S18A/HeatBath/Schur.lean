module

public import Phi44Eps.Statements.S18A.HeatBathStatements
public import Phi44Eps.Proofs.S18A.HeatBath.KernelForm
import Phi44Eps.Proofs.Foundations.HeatBath.Kernel
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S18A.HeatBath.Relabel

/-!
# Lemma A.2(ii): the response is at most that of the zero wave

Paper `paper/phi44eps.tex`, `l.heatbath.facts`(ii), lines 9367 and 9394–9396: "So `Γ^H_κ` has a nonnegative kernel that is invariant under translations and has the row sums `L^H(κ)^α`. This
gives (ii)."

* `torusDelay ε lam N t`: the kernel `I_t` on the torus. It is nonnegative and invariant under translations.
* `response_zeroWave_form`: `⟨v₀, I_t v₀⟩ = ∑_y I_t(0,y)`.
* `heatBathResponseSchur`: the target.
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace IsingResponse

/-! ### Kernels that are invariant under translations -/

section Schur

variable {X : Type*} [AddCommGroup X] [Fintype X] {G : X → X → ℝ}

private theorem row_sum (hG : ∀ x y a, G (x + a) (y + a) = G x y) (x : X) : ∑ y, G x y = ∑ y, G 0 y := by
  rw [← Equiv.sum_comp (Equiv.addRight x) fun y => G x y]
  exact Finset.sum_congr rfl fun y _ => by simpa using hG 0 y x

private theorem column_sum (hG : ∀ x y a, G (x + a) (y + a) = G x y) (y : X) : ∑ x, G x y = ∑ x, G 0 x := by
  rw [← Equiv.sum_comp (Equiv.subLeft y) fun x => G 0 x]
  exact Finset.sum_congr rfl fun x _ => by simpa using hG 0 (y - x) x

private theorem schur (h0 : ∀ x y, 0 ≤ G x y) (hG : ∀ x y a, G (x + a) (y + a) = G x y) (v : X → ℝ) :
    ∑ x, ∑ y, v x * v y * G x y ≤ (∑ y, G 0 y) * ∑ x, v x ^ 2 := by
  have h1 : ∑ x, ∑ y, v x * v y * G x y ≤ ∑ x, ∑ y, (v x ^ 2 / 2 * G x y + v y ^ 2 / 2 * G x y) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (v x - v y)]) (h0 x y)
  refine h1.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => v y ^ 2 / 2 * G x y)]
  simp only [← Finset.mul_sum, row_sum hG, column_sum hG]
  rw [← Finset.sum_mul, ← Finset.sum_div]
  ring

end Schur

/-! ### The torus -/

variable {N : ℕ} [NeZero N] {ε lam : ℝ}

/-- The kernel `I_t` of the heat-bath dynamics on the torus of side `N`, without cutoff and source. -/
@[expose] noncomputable def torusDelay (N : ℕ) [NeZero N] (ε lam t : ℝ) (x y : TorusSite N) : ℝ := delay (-lam) (torusMatrix N ε lam 0) 0 t x y

theorem torusDelay_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite N) : 0 ≤ torusDelay N ε lam t x y := by
  have h := (isingHeatBathKernel (TorusSite N) (-lam) _ 0 (neg_pos.2 hlam) (Correlation.isFerromagnetic_torusMatrix hε lam) t x y ht).1
  simp only [HeatBath.law_real_singleton _ _ (neg_pos.2 hlam)] at h
  exact h

theorem torusDelay_translate (t : ℝ) (x y a : TorusSite N) : torusDelay N ε lam t (x + a) (y + a) = torusDelay N ε lam t x y := by
  have h := delay_relabel (Equiv.addRight a) (-lam) (torusMatrix N ε lam 0) 0 t x y
  have hJ : (torusMatrix N ε lam 0).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam 0 := by
    ext x y
    simp [torusMatrix]
  rw [hJ] at h
  exact h.symm

/-- `⟨v, I_t v⟩` on the torus. -/
@[expose] noncomputable def torusDelayForm (N : ℕ) [NeZero N] (ε lam : ℝ) (v : TorusField N) (t : ℝ) : ℝ := ∑ x, ∑ y, v x * v y * torusDelay N ε lam t x y

theorem torusDelayForm_mem (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (v : TorusField N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ torusDelayForm N ε lam v t ∧ torusDelayForm N ε lam v t ≤ t * (-lam * sqNorm v) :=
  delayForm_mem (neg_pos.2 hlam) (Correlation.isFerromagnetic_torusMatrix hε lam).1 0 v ht

/-- The response on the torus. -/
theorem torusResponse_eq (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (v : TorusField N) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun t => κ * Real.exp (-κ * t) * torusDelayForm N ε lam v t) (Ioi 0) ∧
      torusHeatBathResponse ε lam N κ v = ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * torusDelayForm N ε lam v t := by
  have h := response_eq (neg_pos.2 hlam) (Correlation.isFerromagnetic_torusMatrix (n := N) hε lam).1 0 v hκ
  have hv : fieldPairing v = fun φ => v ⬝ᵥ φ := funext fun φ => tsum_fintype _
  rw [torusHeatBathResponse, hv]
  exact h

private theorem zeroWave_sq (x : TorusSite N) : zeroWave N x * zeroWave N x = (Fintype.card (TorusSite N) : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  rw [zeroWave, ← Real.rpow_add hN, hc]
  norm_num [Real.rpow_neg_one]

theorem sqNorm_zeroWave : sqNorm (zeroWave N) = 1 := by
  simp only [sqNorm, sq, zeroWave_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- For the zero wave the form is the sum of a row. -/
theorem torusDelayForm_zeroWave (t : ℝ) : torusDelayForm N ε lam (zeroWave N) t = ∑ y, torusDelay N ε lam t 0 y := by
  have h1 (x y : TorusSite N) : zeroWave N x * zeroWave N y = (Fintype.card (TorusSite N) : ℝ)⁻¹ := zeroWave_sq x
  simp only [torusDelayForm, h1, ← Finset.mul_sum, row_sum (torusDelay_translate t)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (TorusSite N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact inv_mul_cancel_left₀ hc _

end IsingResponse

open IsingResponse

/-- **Lemma A.2(ii)** (`l.heatbath.facts`, line 9367). -/
theorem heatBathResponseSchur : Phi44Eps.HeatBathResponse.partSchur.Stmt := by
  intro ε hε lam N _ hlam κ v hκ
  have hε' : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  obtain ⟨hi, he⟩ := torusResponse_eq hε' hlam v hκ
  obtain ⟨hi0, he0⟩ := torusResponse_eq hε' hlam (zeroWave N) hκ
  have hw (t : ℝ) : 0 ≤ κ * Real.exp (-κ * t) := mul_nonneg hκ.le (Real.exp_pos _).le
  rw [he, he0, ← integral_mul_const]
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (hw t) (torusDelayForm_mem hε' hlam v (le_of_lt ht)).1,
    setIntegral_mono_on hi (hi0.mul_const _) measurableSet_Ioi fun t ht => ?_⟩
  rw [mul_assoc (κ * _), torusDelayForm_zeroWave]
  exact mul_le_mul_of_nonneg_left (schur (torusDelay_nonneg hε' hlam (le_of_lt ht)) (torusDelay_translate t) v) (hw t)

end Phi44Eps.Proofs
