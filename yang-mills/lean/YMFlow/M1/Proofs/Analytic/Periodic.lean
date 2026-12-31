module

public import YMFlow.M1.Proofs.Analytic.Sigma
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus11

/-!
# Periodicity of `t_{j,z}`, `D_z`, `Ĝ_m` and `𝒟_m` in complex `k` (helper of Analytic)

note:852-858: `t_{j,z}(k+2πn) = t_{j,z+n}(k)`, `t_{j,z+ℓ_jq} = t_{j,z}`, the same for `D_z` with `ℓ_m`;
the reindexing `z ↦ cr(z+n)` of the centred cube gives `Ĝ_m(k+2πn) = Ĝ_m(k)` and the invariance of
`𝒟_m`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- The complex shift `2πn`. -/
def shc (n : Pt ℤ) : Dir → ℂ := fun α => 2 * Real.pi * (n α : ℂ)

theorem shift2pi_eq (α : Dir) (k : Dir → ℂ) :
    _root_.YMFlow.Analytic.shift2pi α k = k + shc (Pi.single α 1) := by
  unfold _root_.YMFlow.Analytic.shift2pi shc
  funext β
  by_cases h : β = α
  · subst h; simp
  · simp [h]

theorem shc_add (n n' : Pt ℤ) : shc (n + n') = shc n + shc n' := by
  funext α; simp only [shc, Pi.add_apply]; push_cast; ring

theorem sigma_sq_shift (ℓ : ℕ) (z n : ℤ) (w : ℂ) :
    sigmaA ℓ z (w + 2 * Real.pi * n) ^ 2 = sigmaA ℓ (z + n) w ^ 2 := by
  rw [Lib.Torus.sigmaA_sq, Lib.Torus.sigmaA_sq]
  congr 2
  push_cast
  ring

theorem sigma_sq_period (ℓ : ℕ) (hℓ : ℓ ≠ 0) (z q : ℤ) (w : ℂ) :
    sigmaA ℓ (z + ℓ * q) w ^ 2 = sigmaA ℓ z w ^ 2 := by
  rw [Lib.Torus.sigmaA_sq, Lib.Torus.sigmaA_sq]
  have hL : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  have : (w + 2 * Real.pi * ((z + ℓ * q : ℤ) : ℂ)) / ℓ = (w + 2 * Real.pi * z) / ℓ + 2 * Real.pi * q := by
    push_cast; field_simp; ring
  rw [this, Lib.Torus.dirichletAvg_period]

theorem tjz_eq_sq (b r j : ℕ) (z : Pt ℤ) (k : Dir → ℂ) :
    tjz b r j z k = diagonal fun i => (ellC b j)⁻¹ ^ 2 * sigmaA (b ^ j) (z i) (k i) ^ 2 *
      ∏ α, (sigmaA (b ^ j) (z α) (k α) ^ 2) ^ r := by
  unfold tjz
  simp only [pow_mul]

theorem tjz_shiftC (b r j : ℕ) (z n : Pt ℤ) (k : Dir → ℂ) :
    tjz b r j z (k + shc n) = tjz b r j (z + n) k := by
  rw [tjz_eq_sq, tjz_eq_sq]
  simp only [Pi.add_apply, shc, sigma_sq_shift]

theorem tjz_periodC {b : ℕ} (hb : b ≠ 0) (r j : ℕ) (z q : Pt ℤ) (k : Dir → ℂ) :
    tjz b r j (z + ((b ^ j : ℕ) : ℤ) • q) k = tjz b r j z k := by
  rw [tjz_eq_sq, tjz_eq_sq]
  have h0 : b ^ j ≠ 0 := pow_ne_zero _ hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sigma_sq_period _ h0]

theorem Dz_shiftC (b m : ℕ) (z n : Pt ℤ) (k : Dir → ℂ) :
    Dz b m z (k + shc n) = Dz b m (z + n) k := by
  unfold Dz
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, shc]
  push_cast
  ring_nf

theorem Dz_periodC {b : ℕ} (hb : b ≠ 0) (m : ℕ) (z q : Pt ℤ) (k : Dir → ℂ) :
    Dz b m (z + ((b ^ m : ℕ) : ℤ) • q) k = Dz b m z k := by
  unfold Dz
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL : ellC b m ≠ 0 := by unfold ellC; exact Nat.cast_ne_zero.2 (pow_ne_zero _ hb)
  have e : (k i + 2 * Real.pi * (((z + ((b ^ m : ℕ) : ℤ) • q) i : ℤ) : ℂ)) / (2 * ellC b m) =
      (k i + 2 * Real.pi * (z i : ℂ)) / (2 * ellC b m) + (q i : ℂ) * Real.pi := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold ellC at hL ⊢
    push_cast
    field_simp
    ring
  rw [e, sin_add_int_mul_pi_c, mul_pow,
    show ((-1 : ℂ) ^ (q i)) ^ 2 = 1 by rw [sq, neg_one_zpow_mul_self], one_mul]

/-- `∀` over the centred cube is invariant under translation, for an `a`-periodic predicate. -/
theorem forall_cc_shift {a : ℕ} (ha : Odd a) (F : Pt ℤ → Prop)
    (hF : ∀ z q : Pt ℤ, F (z + (a : ℤ) • q) ↔ F z) (n : Pt ℤ) :
    (∀ z ∈ centredCube a, F (z + n)) ↔ ∀ z ∈ centredCube a, F z := by
  obtain ⟨h, rfl⟩ := Lib.Torus.odd_half ha
  have hcr : ∀ w : Pt ℤ, F (fun α => Lib.Misc.cenInt h (w α)) ↔ F w := fun w => by
    have := hF w (fun α => -((w α + h) / (2 * h + 1)))
    rw [← this]
    have e : (fun α => Lib.Misc.cenInt h (w α)) = w + (((2 * h + 1 : ℕ) : ℤ)) • fun α => -((w α + h) / (2 * h + 1)) := by
      funext α
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Lib.Torus.cr_eq]; push_cast; ring
    rw [e]
  constructor
  · intro H z' hz'
    have hmem : (fun α => Lib.Misc.cenInt h (z' α - n α)) ∈ centredCube (2 * h + 1) := by
      simp only [Lib.Torus.centredCube_eq, Fintype.mem_piFinset]; exact fun α => Lib.Torus.cr_mem _
    have := H _ hmem
    have e : (fun α => Lib.Misc.cenInt h (z' α - n α)) + n =
        z' + (((2 * h + 1 : ℕ) : ℤ)) • fun α => -((z' α - n α + h) / (2 * h + 1)) := by
      funext α
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Lib.Torus.cr_eq]; push_cast; ring
    rw [e, hF] at this
    exact this
  · intro H z _
    have hmem : (fun α => Lib.Misc.cenInt h ((z + n) α)) ∈ centredCube (2 * h + 1) := by
      simp only [Lib.Torus.centredCube_eq, Fintype.mem_piFinset]; exact fun α => Lib.Torus.cr_mem _
    exact (hcr (z + n)).1 (H _ hmem)

theorem Ghat_shiftC {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ) (n : Pt ℤ) :
    Ghat b r m (k + shc n) = Ghat b r m k := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  unfold Ghat
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tjz_shiftC]
    exact Lib.Torus.sum_cc_shift (hb.pow (n := j)) (fun z => tjz b r j z k)
      (fun z q => tjz_periodC hb0 r j z q k) n
  · simp only [tjz_shiftC, Dz_shiftC]
    exact Lib.Torus.sum_cc_shift (hb.pow (n := m)) (fun z => (Dz b m z k)⁻¹ • tjz b r m z k)
      (fun z q => by simp only [tjz_periodC hb0, Dz_periodC hb0]) n

theorem InDm_shiftC {b : ℕ} (hb : Odd b) (m : ℕ) (k : Dir → ℂ) (n : Pt ℤ) :
    InDm b m (k + shc n) ↔ InDm b m k := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  unfold InDm
  simp only [Dz_shiftC]
  exact forall_cc_shift (hb.pow (n := m)) (fun z => Dz b m z k ≠ 0)
    (fun z q => by simp only [Dz_periodC hb0]) n

end YMFlow.M1.Analytic
