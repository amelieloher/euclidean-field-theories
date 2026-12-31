module

public import Phi44.Proofs.S7.Capacity.DenseParameters
public import Phi44.Proofs.S7.Capacity.ExtensionEstimates
import Phi44.Proofs.S7.Capacity.BlockGradient
import Phi44.Proofs.S7.Capacity.Sobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the weighted oscillation of the extension

Paper lines 1128–1153. The path estimate gives the sparse cost.
The dense cost uses the second-difference bound. The Sobolev capacity
estimate controls the smaller of the two oscillation errors.
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem capacity_unit_offset_size (k : Fin 4) :
    capacityOffsetSize (Pi.single k 1) = 1 := by
  unfold capacityOffsetSize
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem capacity_unscale_difference {b : ℕ} [NeZero b] (p q s t A v : ℝ)
    (h : |(b : ℝ) * p - (b : ℝ) * q - ((b : ℝ) * s - (b : ℝ) * t)| ≤
      A * (1 / (b : ℝ)) * Real.sqrt (v / b)) :
    |p - q - (s - t)| ≤ (A / ((b : ℝ) ^ 2 * Real.sqrt b)) * Real.sqrt v := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  rw [show (b : ℝ) * p - (b : ℝ) * q - ((b : ℝ) * s - (b : ℝ) * t) =
    (b : ℝ) * (p - q - (s - t)) by ring, abs_mul, abs_of_nonneg hb.le, Real.sqrt_div' _ hb.le] at h
  refine ((le_div_iff₀' hb).mpr h).trans_eq ?_
  ring

/-- The extension oscillation is absorbed by the weighted mass, the
screened energy of the correction, and one eighth of the coarse
capacity-weighted oscillation. The correction coefficient precedes
the curvature scale `δ` and is independent of the envelope size. -/
public theorem capacity_slab_oscillation_of (hT : GaussianReference.planeWave.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) (hP : NeumannPoincare.box.Stmt)
    {r a B c κ : ℝ} (hr : 0 < r) (ha : 0 < a) (hB : 0 < B) (hc : 0 < c) (hκ : 0 < κ) :
    ∃ (L C : ℝ) (bmin : ℕ), 0 < L ∧ 0 < C ∧
    ∀ {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b), bmin ≤ b →
      2 * a / (b : ℝ) ≤ r / 8 →
      ∀ γ > (0 : ℝ), 2 * C ≤ c * (1 / 8) * γ * (b : ℝ) ^ 2 →
      ∀ (w u f : TorusField (b * N)) (W h : TorusField N), IsWeight w →
      let O := capacityOscillation a h
      let z := u - f
      let p (y : TorusSite N) := ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x
      (∀ y, c * min (γ * (b : ℝ) ^ 2 * p y) (Real.sqrt (p y)) ≤ W y) →
      (∀ x k, |f (x + unitSite k) - f x| ≤ B / (b : ℝ) ^ 2 * O (capacityBlockIndex hT hb x)) →
      (∀ (y : TorusSite N) (s : Site), capacityOffsetSize s ≤ 8 * b →
        ∀ v, capacityOffsetSize v ≤ b → ∀ v', capacityOffsetSize v' ≤ b →
          let H (q : Site) := (b : ℝ) * f (capacityOffsetSite b y q)
          |H (s + v' + v) - H (s + v') - (H (s + v) - H s)| ≤
            B * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize v' / b) * O y) →
      capacityP r w u ≤ κ / 2 * (∑ x, w x * u x ^ 2) +
        L * coerciveEnergy b z + (1 / 8) * ∑ y, W y * O y ^ 2 := by
  obtain ⟨K, hK, hshift⟩ := capacity_oscillation_shift ha
  obtain ⟨D, hD, hdens⟩ := capacity_density_of_pair hr
  let G := 2 * K * Real.exp (4 * a) * B
  have hG : 0 < G := by dsimp only [G]; positivity
  let C := D * G ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε := c ^ 2 * (1 / 8) ^ 2 / (4 * C)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεC : ε * C ≤ c ^ 2 * (1 / 8) ^ 2 / 4 := by
    dsimp only [ε]
    field_simp [hC.ne']
    norm_num
  obtain ⟨L, R, bmin, hL, _, hRbig, hdense⟩ := capacity_dense_parameters_of hP hr hB hG hκ hε
  obtain ⟨M, hM, habs⟩ := capacity_absosc_sum_of hT hΔ hr
  refine ⟨2 * L + M, C, bmin, by positivity, hC, ?_⟩
  intro b N _ _ hb hbig hbr γ hγ hbγ w u f W h hw O z p hW hgrad hsecond
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hO (y : TorusSite N) : 0 ≤ O y := Real.sqrt_nonneg _
  have hpair := capacity_pair_from_block_gradient hT hb ha.le hbr f O hO hK.le
    (show 0 ≤ B / (b : ℝ) ^ 2 by positivity)
    (fun x x' => (hshift N h x x').trans (by
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (show a / 2 ≤ a by linarith only [ha]) (Real.sqrt_nonneg _ : 0 ≤ torusDist x x'))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hK.le) (hO x))) hgrad
  have hpair' (y : TorusSite N) (x : TorusSite (b * N)) (hx : inBlock b y x) (x' : TorusSite (b * N)) :
      |f x' - f x| ≤ torusDist x x' * Real.exp ((r / 8) * torusDist x x') * (G / (b : ℝ) ^ 2 * O y) := by
    refine (hpair x x').trans_eq ?_
    rw [capacityBlockIndex_eq hT hb hx]
    dsimp only [G]
    ring
  have haff (y : TorusSite N) (q : Fin 4 → ℕ) (hq : ∀ i, q i < b)
      (v : Site) (hv : capacityOffsetSize v ≤ 10 * (R : ℝ)) (k : Fin 4) :
      let H (s : Site) := f (capacityOffsetSite b y (capacityChartOffset b q + s))
      |H (v + Pi.single k 1) - H v - (H (Pi.single k 1) - H 0)| ≤
        (B * O y / ((b : ℝ) ^ 2 * Real.sqrt b)) * Real.sqrt (capacityOffsetSize v) := by
    let s := capacityChartOffset b q
    have hs : capacityOffsetSize s ≤ 8 * b := (capacity_chart_offset_size q hq).trans (by linarith only [hb₀])
    have hRv : capacityOffsetSize v ≤ b := hv.trans (by
      exact_mod_cast hRbig.trans hbig)
    have hk : capacityOffsetSize (Pi.single k 1) ≤ b := by
      rw [capacity_unit_offset_size]
      exact Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
    have hh := hsecond y s hs (Pi.single k 1) hk v hRv
    dsimp only at hh ⊢
    rw [capacity_unit_offset_size, add_assoc] at hh
    apply capacity_unscale_difference
    simpa only [s, add_zero, show ∀ a₁ a₂ a₃ a₄ : ℝ, a₁ * a₂ * a₃ * a₄ = a₁ * a₄ * a₂ * a₃ by intros; ring]
      using hh
  refine habs b N hb w u f W O hw κ L C ε c γ hκ.le hL.le hC hε hc hγ hεC hbγ hW ?_ ?_
  · intro y
    have hcost (x : TorusSite (b * N)) (hx : x ∈ univ.filter (inBlock b y)) :
        capacityOscillationDensity r f x ≤ D * (G / (b : ℝ) ^ 2 * O y) ^ 2 :=
      hdens (b * N) f x _ (hpair' y x (mem_filter.mp hx).2)
    have he : capacityBlockP r w f y =
        ∑ x ∈ univ.filter (inBlock b y), w x * capacityOscillationDensity r f x := by
      simp only [capacityBlockP, capacityOscillationDensity, mul_sum, mul_assoc]
      exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by rw [← neg_sub (f x) (f x'), neg_sq]
    rw [he]
    calc
      _ ≤ ∑ x ∈ univ.filter (inBlock b y), w x * (D * (G / (b : ℝ) ^ 2 * O y) ^ 2) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hcost x hx) (hw x).1
      _ = _ := by
        rw [← sum_mul]
        dsimp only [C, p]
        ring
  · intro y
    exact hdense hb hbig y w u f hw (O y) (hO y) (hpair' y) (haff y)

end Phi44.Proofs
