module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Common.TransferDensity

/-!
# Disintegrating the free bridge over endpoint lifts

This is the completed square at Section 5.1 and Step 3 of the proof of Proposition 5.10.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Designated

/-- Weight of one lift of the incoming position. -/
@[expose] public noncomputable def liftWeight (l : ℝ≥0∞) (s : ℝ) (z : Plane)
    (β : lattice l) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel s (z + β) / periodize l (heatKernel s) z)

public theorem measurable_liftWeight (l : ℝ≥0∞) (s : ℝ) (β : lattice l) :
    Measurable (fun z => liftWeight l s z β) := by
  let : Countable (lattice l) := (Set.countable_range _).to_subtype
  have hc : Continuous (heatKernel s) := by unfold heatKernel; fun_prop
  have hp : Measurable (periodize l (heatKernel s)) :=
    Measurable.tsum fun b => hc.measurable.comp (measurable_id.sub_const (b : Plane))
  exact ((hc.measurable.comp (measurable_id.add_const (β : Plane))).div hp).ennreal_ofReal

/-- The probability weights sum to one for every incoming position. -/
public theorem tsum_liftWeight {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {s : ℝ} (hs : 0 < s) (z : Plane) :
    (∑' β, liftWeight l s z β) = 1 := by
  have hp := freeHeat_periodized_pos hl hs z
  simp only [liftWeight, div_eq_mul_inv, ENNReal.ofReal_mul
    (resolvent_heatKernel_nonneg hs.le _)]
  rw [ENNReal.tsum_mul_right]
  change moments_periodizeENN l (fun y => ENNReal.ofReal (heatKernel s y)) z *
    ENNReal.ofReal (periodize l (heatKernel s) z)⁻¹ = 1
  rw [← moments_periodizeENN_ofReal l (resolvent_heatKernel_nonneg hs.le)
    (freeHeat_summable hl hs z), ← ENNReal.ofReal_mul hp.le]
  simp [hp.ne']

/-- Torus density as a mixture of projected Gaussian densities with
covariance `T/(1+T)` and the means used in `liftedMeans`. -/
public theorem transfer_density_lifts {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {T : ℝ}
    (hT : 0 < T) (z y : Plane) :
    ENNReal.ofReal (transferDensity l 1 (1 + T) z y) =
      ∑' β : lattice l, liftWeight l (1 + T) z β *
        ENNReal.ofReal (periodize l (heatKernel (T / (1 + T))) (y - (1 + T)⁻¹ • (z + β))) := by
  let S := 1 + T
  let a := T / S
  let p (u : ℝ) (x : Plane) := ENNReal.ofReal (heatKernel u x)
  let P (u : ℝ) (x : Plane) := ENNReal.ofReal (periodize l (heatKernel u) x)
  have hS : 0 < S := by dsimp [S]; positivity
  have ha : 0 < a := div_pos hT hS
  have hP (u : ℝ) (hu : 0 < u) (x : Plane) : P u x = ∑' β : lattice l, p u (x + β) :=
    moments_periodizeENN_ofReal l (resolvent_heatKernel_nonneg hu.le) (freeHeat_summable hl hu x)
  have hmix : P 1 y * P T (y - z) =
      ∑' β : lattice l, p S (z + β) * P a (y - S⁻¹ • (z + β)) := by
    rw [hP 1 one_pos y, hP T hT (y - z), ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    have hreindex (γ : lattice l) :
        (∑' β : lattice l, p 1 (y + γ) * p T (y - z + β)) =
          ∑' β : lattice l, p 1 (y + γ) * p T (y + γ - (z + β)) := by
      let e : lattice l ≃ lattice l :=
        { toFun := fun β => ⟨γ.1 - β.1, KPZ.sub_mem_lattice γ.2 β.2⟩
          invFun := fun β => ⟨γ.1 - β.1, KPZ.sub_mem_lattice γ.2 β.2⟩
          left_inv := fun β => Subtype.ext (by dsimp; abel)
          right_inv := fun β => Subtype.ext (by dsimp; abel) }
      rw [← e.tsum_eq]
      apply tsum_congr
      intro β
      congr 2
      change y - z + (γ.1 - β.1) = _
      abel
    simp_rw [hreindex]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro β
    have hterm (γ : lattice l) :
        p 1 (y + γ) * p T (y + γ - (z + β)) =
          p S (z + β) * p a (y - S⁻¹ • (z + β) + γ) := by
      have h := Foundations.split_heat_ratio 1 T one_pos hT 0 (z + β) (y + γ)
      have hd : 0 < heatKernel S (z + β) := by unfold heatKernel; positivity
      have HeatEq : heatKernel T (z + β - (y + γ)) = heatKernel T (y + γ - (z + β)) := by
        unfold heatKernel
        rw [show z + β - (y + γ) = -(y + γ - (z + β)) by abel, norm_neg]
      have he := (div_eq_iff hd.ne').mp (by
        simpa only [sub_zero, zero_add, one_mul, one_div, S, a, HeatEq,
          show y + γ - (1 + T)⁻¹ • (z + β) = y - (1 + T)⁻¹ • (z + β) + γ by abel] using h)
      unfold p
      rw [← ENNReal.ofReal_mul (resolvent_heatKernel_nonneg one_pos.le _),
        ← ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hS.le _), he, mul_comm (heatKernel a _)]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, hP a ha]
  have hT' : (1 + T) - 1 = T := by ring
  unfold transferDensity
  rw [hT', div_eq_mul_inv, ENNReal.ofReal_mul
    (mul_nonneg (freeHeat_periodized_pos hl hT _).le (freeHeat_periodized_pos hl one_pos _).le),
    ENNReal.ofReal_mul (freeHeat_periodized_pos hl hT _).le]
  change P T (y - z) * P 1 y * ENNReal.ofReal ((periodize l (heatKernel S) z)⁻¹) = _
  rw [mul_comm (P T (y - z)), hmix, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro β
  change p S (z + β) * P a (y - S⁻¹ • (z + β)) *
      ENNReal.ofReal ((periodize l (heatKernel S) z)⁻¹) =
    liftWeight l S z β * P a (y - S⁻¹ • (z + β))
  rw [liftWeight, div_eq_mul_inv, ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hS.le _)]
  unfold p
  ac_rfl

end KPZ.Designated
