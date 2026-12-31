module

public import Phi44.Proofs.S7.Capacity.ExtensionKernel
public import Phi44.Proofs.S7.Capacity.ExtensionOscillation
public import Phi44.Proofs.S7.Capacity.BlockGeometry
import Phi44.Proofs.S7.Capacity.ZeroMode
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.S7.RefAlias
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extension estimates at uniform thresholds

Paper lines 1058–1076. The mass and the entrywise perturbation are
bounded independently. The fine extension estimates hold with
absolute constants and the coarse oscillation at the observation block.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Uniform version of the extension estimates in integer offset
coordinates, including the separate bound on the constant-mode error. -/
public theorem capacity_extension_estimates_of (hR : GaussianReference.Stmt)
    (hT : GaussianReference.planeWave.Stmt) (hTT : BlockAverage.adjointPlaneWave.Stmt) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ η ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ σ > (0 : ℝ),
      ∀ r > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N → 8 * (1 / 256 : ℝ) ≤ r * b →
      ∀ (m : ℕ), ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t > (0 : ℝ), (b : ℝ) ^ 2 * t ≤ θ →
      ∀ (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ), IsConvolution S →
      IsUnit (S + (blockAvg b N)ᵀ * blockAvg b N).det →
      ∀ ε ≥ (0 : ℝ), (b : ℝ) ^ 2 * (K * ε) ≤ σ →
      (∀ z, |S 0 z - (refCov b m (b * N) ν t)⁻¹ 0 z| ≤ ε * env r 1 ![(0 : TorusSite (b * N)), z]) →
      ∀ (x : TorusSite N) (u : Site), capacityOffsetSize u ≤ 8 * b →
      ∀ h : TorusField N,
      let F (v : Site) := (b : ℝ) * (capacityExtensionMatrix S *ᵥ h) (capacityOffsetSite b x v)
      |F u - h x| ≤ B * (capacityOscillation a h x + η * |h x|) ∧
      ∀ v, capacityOffsetSize v ≤ b →
        |F (u + v) - F u| ≤ B * (capacityOffsetSize v / b) * capacityOscillation a h x ∧
        ∀ w, capacityOffsetSize w ≤ b →
          |F (u + w + v) - F (u + w) - (F (u + v) - F u)| ≤
            B * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b) *
              capacityOscillation a h x := by
  obtain ⟨a, σ₀, B, ha, hσ₀, hB, hker⟩ := capacity_extension_matrix_decay_of hR hT hTT
  obtain ⟨C, hC, hos⟩ := capacity_extension_oscillation_of hT ha
  obtain ⟨_, _, _, _, hRg⟩ := hR
  have hAlias := gaussianReferenceAlias_of torusFourier torusPoissonSummation contourShiftPeriodic hT
  let L := C * B + 2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨a, L, ha, hL, ?_⟩
  intro η hη
  let θ := η / 6144
  let σ := min σ₀ (η / 2)
  have hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨div_pos hη.1 (by norm_num), by dsimp [θ]; linarith only [hη.2]⟩
  refine ⟨θ, hθ, σ, lt_min hσ₀ (half_pos hη.1), ?_⟩
  intro r hr
  obtain ⟨K₁, hK₁, h₁⟩ := hker r hr
  obtain ⟨K₂, _, h₂⟩ := capacity_zero_mode_bound_of hAlias hT r hr
  let K := max K₁ K₂
  refine ⟨K, hK₁.trans_le (le_max_left _ _), ?_⟩
  intro b N _ _ hb₃ hb hN hbr m ν hν t ht hm S hS hInv ε hε hsmall hF x u hu h F
  have hsmall' {K' : ℝ} (hK' : K' ≤ K) : (b : ℝ) ^ 2 * (K' * ε) ≤ σ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK' hε) (sq_nonneg _)).trans hsmall
  have hm' : (b : ℝ) ^ 2 * t ≤ 1 := hm.trans (hθ.2.trans (by norm_num))
  have ht' : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht, (le_mul_of_one_le_left ht.le (one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)))).trans hm'⟩
  have hRef := ((hRg b hb₃ hb).1 (b * N) (hN.mul_left _) m ν hν t ht').1
  let mass := (b : ℝ) ^ 2 * ∑ z, S 0 z
  have hmass : |mass| ≤ η := by
    have hh := h₂ b (b * N) hb₃ hb (hN.mul_left _) m ν hν t ht' hRef S ε hε hF
    change |(b : ℝ) ^ 2 * ∑ z, S 0 z| ≤ η
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    have hσ' := (hsmall' (le_max_right _ _)).trans (min_le_right _ _)
    change (b : ℝ) ^ 2 * t ≤ η / 6144 at hm
    linarith only [hm, hσ']
  have hkernel (y : TorusSite N) :=
    h₁ b N hb₃ hb hN hbr m ν hν t ht hm' S hS hInv ε hε
      ((hsmall' (le_max_left _ _)).trans (min_le_left _ _)) hF x y u hu
  have he := hos b N hb S hS hInv (hmass.trans hη.2) x u B hB.le
    (fun y => (hkernel y).1)
    (fun v hv => ⟨fun y => ((hkernel y).2 v hv).1, fun w hw y => ((hkernel y).2 v hv).2 w hw⟩) h
  have hO : 0 ≤ capacityOscillation a h x := Real.sqrt_nonneg _
  have hL₁ : C * B ≤ L := by dsimp [L]; linarith
  have hL₂ : 2 ≤ L := by dsimp [L]; linarith only [mul_nonneg hC.le hB.le]
  refine ⟨he.1.trans ?_, fun v hv => ⟨((he.2 v hv).1).trans ?_, fun w hw => ((he.2 v hv).2 w hw).trans ?_⟩⟩
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 2))
      (abs_nonneg (h x))
    nlinarith only [hh, mul_le_mul_of_nonneg_right hL₁ hO,
      mul_le_mul_of_nonneg_right hL₂ (mul_nonneg hη.1.le (abs_nonneg (h x)))]
  · have hv' : 0 ≤ capacityOffsetSize v / b :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₁ hv') hO
  · have hv' : 0 ≤ capacityOffsetSize v / b :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL₁ hv') (Real.sqrt_nonneg _)) hO

/-- A unit step in a block is among the first differences controlled by
the offset estimate. -/
public theorem capacity_gradient_of_offset {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b)
    (hT : GaussianReference.planeWave.Stmt) (f : TorusField (b * N)) (g : TorusField N) (A : ℝ)
    (h : ∀ (x : TorusSite N) (u : Site), capacityOffsetSize u ≤ 8 * b →
      ∀ v, capacityOffsetSize v ≤ b →
        |(b : ℝ) * f (capacityOffsetSite b x (u + v)) - (b : ℝ) * f (capacityOffsetSite b x u)| ≤
          A * (capacityOffsetSize v / b) * g x) :
    ∀ x k, |f (x + unitSite k) - f x| ≤ (A / (b : ℝ) ^ 2) * g (capacityBlockIndex hT hb x) := by
  intro x k
  let y := capacityBlockIndex hT hb x
  let u := capacityDisplacement (scaleSite b y) x
  let v : Site := Pi.single k 1
  have hu : capacityOffsetSize u ≤ 8 * b := by
    rw [capacity_displacement_size]
    exact (inBlock_dist1_lt y x (capacityBlockIndex_mem hT hb x)).le.trans (by linarith only [show (0 : ℝ) ≤ b from Nat.cast_nonneg b])
  have hvs : capacityOffsetSize v = 1 := by
    simp only [capacityOffsetSize, v]
    rw [sum_eq_single k]
    · simp
    · intro i _ hi
      simp only [Pi.single_eq_of_ne hi, Int.cast_zero, abs_zero]
    · simp only [mem_univ, not_true_eq_false, false_implies]
  have hv : capacityOffsetSize v ≤ b := hvs.trans_le (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b))
  have hve : (fun i => (v i : ZMod (b * N))) = unitSite k := by
    funext j
    by_cases hj : j = k
    · subst j; simp [v, unitSite]
    · simp [v, unitSite, Pi.single_eq_of_ne hj]
  have hh := h y u hu v hv
  rw [hvs, capacity_offset_add, hve, capacity_offset_displacement y x, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at hh
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  exact ((le_div_iff₀' hb₀).mpr hh).trans_eq (by ring)

end Phi44.Proofs
