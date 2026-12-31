module

public import KPZ.Proofs.Sec11.Derivative.RateControl
public import KPZ.Proofs.Sec11.Derivative.DiskSandwich
import KPZ.Proofs.Sec11.Derivative.CostComparison
import KPZ.Proofs.Sec11.Derivative.DiskCover
import KPZ.Proofs.Sec11.Derivative.Readout
import KPZ.Proofs.Sec11.Derivative.Mass
import KPZ.Proofs.Sec11.Derivative.HeightReadout
import KPZ.Proofs.Sanity

/-! # The quenched implication from the rate and path-mass bounds -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- On the event where the envelope, compact moduli and noise-removal comparisons
all hold, the log cost is close to the unshifted compact minimum. -/
public theorem ae_cost_error_of_good_bounds {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw)
    (d : DerivativeDisk) {ρ κ Q V L e : ℝ} (hT : 0 < S.T)
    (hguard : 2 ≤ S.T * (d.times.1.2 - d.times.1.1))
    (he : 0 < e) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρκ : 4 * κ ≤ ρ)
    (hL : 0 ≤ L) (F : Finset Plane)
    (hF : ∀ q ∈ F, dist q d.center < d.radius - 2 * κ)
    (hcover : ∀ x ∈ Metric.closedBall d.center d.radius, ∃ q ∈ F, dist q x ≤ 4 * κ)
    (hinv : (S.radius η)⁻¹ ≤ min ρ 1)
    (hside : S.radius η * (L + ‖d.center‖ + (d.radius + κ)) ≤ S.side.toReal)
    (hcut : V - (1 / (8 * (d.times.1.2 - d.times.1.1))) * L ^ 2 / 2 ≤ -Q)
    (harea : ENNReal.ofReal (S.radius η ^ 2) * volume (Metric.ball d.center (d.radius + κ)) ≤
      ENNReal.ofReal (Real.exp (S.size η S.T * e)))
    (hgauss : ENNReal.ofReal (S.radius η ^ 2) *
      ENNReal.ofReal (∫ x : Plane, Real.exp (-(1 / (8 * (d.times.1.2 - d.times.1.1)) / 2) * ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (S.size η S.T * e)))
    (hlarge : Real.log 3 ≤ S.size η S.T * e)
    (hconst : Real.exp (-(S.size η S.T * e)) ≤ Real.pi * Real.exp (-1 / 2))
    (hjump : 2 * Real.exp (-((S.radius η * κ) ^ 2) / 16) ≤
      Real.exp (-(S.size η S.T * (Q + 5 * e))) / 2) :
    let a := S.T * d.times.1.1
    let b := S.T * d.times.1.2
    let R := S.radius η
    let A := S.size η S.T
    let K := Metric.closedBall d.center (d.radius + 1)
    let H (ω : S.Ω) := center S.side (S.H a ω)
    let B (ω : S.Ω) := smoothedHeight 1 (S.H b ω) (R • d.endpoint) - cellMean S.side (S.H a ω)
    let M := diskInitialMass S d (Icc a b)
    let N := diskInitialMass S d (Icc a b \ Icc a (a + 2))
    let g := (periodicDisk S.side R d.center (d.radius + κ)).indicator (1 : Plane → ℝ≥0∞)
    let k := ENNReal.ofReal (Real.exp (e * A))
    ∀ᵐ ω ∂S.P, diskMinimum S d ω ≤ Q →
      (∀ j : ℝ, (j = 1 ∨ j = 2) → ∀ x : Plane,
        smoothedHeight j (H ω) (R • x) +
          freeHeight η S.d S.v S.ξ (a + 1) (b + 1) (R • x) (R • d.endpoint) ω -
            B ω ≤ A * (V - ‖x‖ ^ 2 / (8 * (d.times.1.2 - d.times.1.1)))) →
      (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ ρ → |diskRate S d ω x - diskRate S d ω y| ≤ e / 2) →
      (∀ x ∈ K, |shiftedDiskRate S d ω x - diskRate S d ω x| ≤ e / 2) →
      (M (jumpFactor a (R * κ)) ω / M 1 ω ≤ ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 16))) →
      (M (fun X => g (X (a + 1))) ω ≤ k * N (fun X => g (X (a + 1))) ω) →
      (∀ q ∈ F, N (fun X => gaussian (R • q) (X (a + 1))) ω ≤
        k * M (fun X => gaussian (R • q) (X (a + 1))) ω) →
      |derivativeDiskCost S d ω - diskMinimum S d ω| ≤ 5 * e := by
  let a := S.T * d.times.1.1
  let b := S.T * d.times.1.2
  let R := S.radius η
  let A := S.size η S.T
  let y := R • d.endpoint
  let K := Metric.closedBall d.center (d.radius + 1)
  let M := diskInitialMass S d (Icc a b)
  let N := diskInitialMass S d (Icc a b \ Icc a (a + 2))
  let g := (periodicDisk S.side R d.center (d.radius + κ)).indicator (1 : Plane → ℝ≥0∞)
  let k := ENNReal.ofReal (Real.exp (e * A))
  have hA₁ : 1 ≤ A := one_le_twoEndedGrowthSize η S.v S.Pp S.d S.ξp S.T
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hT hA)
  have hab : a < b := by rw [mul_sub] at hguard; dsimp [a, b]; linarith
  have hg : Measurable g := measurable_one.indicator (periodicDisk_open _ _ _ _).measurableSet
  have hL₁ := ae_removed_laplace S d hT hguard g hg
  have hL₂ := ae_all_iff.2 (fun q : F => ae_removed_laplace S d hT hguard
    (gaussian (R • (q : Plane))) (measurable_gaussian _))
  have hne := ae_centered_initialMass_one S hab y
  filter_upwards [hL₁, hL₂, hne, ae_diskMass S d hT, ae_normalized_exponent S d hguard]
    with ω hL₁ hL₂ hne hm heq hmin henv hosc hshift hj hu hl
  let m := diskMinimum S d ω
  let f (x : Plane) := -shiftedDiskRate S d ω x
  let U := periodicDisk S.side R d.center d.radius
  let D := derivativeStartLaw S d ω U
  have hpos : 0 < D := by simpa only [D, U, periodicDisk_eq _ hR] using hm.2.1
  have hDt : D ≠ ⊤ := ((show D ≤ 1 by simpa only [D, U, periodicDisk_eq _ hR] using hm.2.2).trans_lt
    ENNReal.one_lt_top).ne
  have hM₀ : M 1 ω ≠ 0 := by
    change M 1 ω = _ at hne
    rw [hne]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hMt : M 1 ω ≠ ⊤ := by
    change M 1 ω = _ at hne
    rw [hne]
    exact ENNReal.ofReal_ne_top
  have hd : D = M (diskFactor S.side R d.center d.radius a) ω / M 1 ω := by
    rw [show D = derivativeStartLaw S d ω U from rfl, derivativeStartLaw_mass_eq]
    congr 2
  have hcost : derivativeDiskCost S d ω = (-Real.log D.toReal) / A := by
    unfold derivativeDiskCost
    rw [← periodicDisk_eq _ hR]
  have hm' := diskMinimum_isLeast S d ω
  obtain ⟨x₀, hx₀, hxval⟩ := hm'.1
  obtain ⟨q, hqF, hq₀⟩ := hcover x₀ hx₀
  have hq := hF q hqF
  have hqK : q ∈ K := Metric.mem_closedBall.mpr (by linarith)
  have hxK : x₀ ∈ K := Metric.mem_closedBall.mpr (by
    have := Metric.mem_closedBall.mp hx₀
    linarith)
  have hcentral (x : Plane) (hx : x ∈ Metric.ball d.center (d.radius + κ)) : f x ≤ -m + e := by
    obtain ⟨z, hz, hzx⟩ := enlarged_disk_near_closed d.radius_pos hκ.le hx
    have hxK' : x ∈ K := Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hx
      linarith)
    have hzK : z ∈ K := Metric.mem_closedBall.mpr (by
      have := Metric.mem_closedBall.mp hz
      linarith)
    have hos := hosc z hzK x hxK' (by linarith)
    have hsh := hshift x hxK'
    have hz' : m ≤ diskRate S d ω z := hm'.2 ⟨z, hz, rfl⟩
    rw [abs_le] at hos hsh
    change -shiftedDiskRate S d ω x ≤ _
    linarith only [hos.2, hsh.1, hz']
  have hprobe (x : Plane) (hx : x ∈ Metric.ball q R⁻¹) : -(m + 2 * e) ≤ f x := by
    have hdx := Metric.mem_ball.mp hx
    have hxq : dist x q ≤ ρ := hdx.le.trans (hinv.trans (min_le_left _ _))
    have hxK' : x ∈ K := Metric.mem_closedBall.mpr
      ((dist_triangle x q d.center).trans (by linarith [hinv.trans (min_le_right ρ 1)]))
    have hos := hosc x hxK' q hqK hxq
    have hoq := hosc q hqK x₀ hxK (hq₀.trans hρκ)
    have hsh := hshift x hxK'
    rw [abs_le] at hos hoq hsh
    change diskRate S d ω x₀ = m at hxval
    change _ ≤ -shiftedDiskRate S d ω x
    linarith only [hos.2, hoq.2, hsh.2, hxval, he]
  let c := 1 / (8 * (d.times.1.2 - d.times.1.1))
  have hcoll (x : Plane) : f x ≤ V - c * ‖x‖ ^ 2 := by
    have hh := henv 1 (.inl rfl) x
    change _ + _ - _ ≤ A * (V - ‖x‖ ^ 2 / _) at hh
    rw [add_comm, heq x] at hh
    change _ ≤ A * (V - ‖x‖ ^ 2 / _) at hh
    rw [sub_sub_cancel_left, ← mul_neg] at hh
    change A * f x ≤ A * (V - ‖x‖ ^ 2 / _) at hh
    have ht := (mul_le_mul_iff_right₀ hA).1 (by simpa only [mul_comm A] using hh)
    simpa only [c, one_div, div_eq_mul_inv, one_mul, mul_comm] using ht
  have hJ' : 2 * Real.exp (-((R * κ) ^ 2) / 16) ≤ Real.exp (-(A * (m + 5 * e))) / 2 :=
    hjump.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add_left hmin _) hA.le))) (by norm_num))
  have hAeq : A * e = e * A := mul_comm _ _
  rw [hcost]
  refine cost_error_of_test_bounds hA₁ hR he (by dsimp [c]; positivity [sub_pos.mpr d.times.2])
    hL hside hcentral hcoll hprobe harea hgauss hcut hmin hlarge hconst hJ' hpos hDt ?_ ?_
  · have hs := (initialMass_disk_sandwich S (s := a) (t := b) (y := y) ω hR hκ.le hq hM₀ hMt).1
    change M (diskFactor S.side R d.center d.radius a) ω / M 1 ω ≤
      M (fun X => g (X (a + 1))) ω / M 1 ω + M (jumpFactor a (R * κ)) ω / M 1 ω at hs
    rw [← hd] at hs
    refine hs.trans (add_le_add ?_ hj)
    change N (fun X => g (X (a + 1))) ω / M 1 ω =
      ENNReal.ofReal (R ^ 2) * ∫⁻ x, g (R • x) * ENNReal.ofReal (Real.exp (-(A * shiftedDiskRate S d ω x))) at hL₁
    simp_rw [show ∀ x, A * f x = -(A * shiftedDiskRate S d ω x) from fun x => mul_neg _ _]
    rw [← hL₁, hAeq]
    simpa only [div_eq_mul_inv, mul_assoc] using ENNReal.div_le_div_right hu (M 1 ω)
  · have hs := (initialMass_disk_sandwich S (s := a) (t := b) (y := y) ω hR hκ.le hq hM₀ hMt).2
    let X (p : Path) := gaussian (R • q) (p (a + 1))
    change M X ω / M 1 ω ≤ M (diskFactor S.side R d.center d.radius a) ω / M 1 ω +
      M (jumpFactor a (R * κ)) ω / M 1 ω + _ at hs
    rw [← hd] at hs
    have hN := hL₂ ⟨q, hqF⟩
    change N X ω / M 1 ω = ENNReal.ofReal (R ^ 2) *
      ∫⁻ x, gaussian (R • q) (R • x) * ENNReal.ofReal (Real.exp (-(A * shiftedDiskRate S d ω x))) at hN
    simp_rw [show ∀ x, A * f x = -(A * shiftedDiskRate S d ω x) from fun x => mul_neg _ _]
    rw [← hN, hAeq]
    calc
      _ ≤ (k * M X ω) / M 1 ω := ENNReal.div_le_div_right (hl q hqF) _
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul' le_rfl (hs.trans (add_le_add (add_le_add le_rfl hj) le_rfl))

end KPZ.DerivativeProof
