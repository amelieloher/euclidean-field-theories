module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Kinetic
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Scales
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Form
public import SigmaModel.Proofs.FieldLimit.ObservedSymmetry.Symmetry

/-! Combining the two drift comparisons on a stopped history, L8077–L8081. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

theorem comparison_budget {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {p m b L J Cs Co D W A P : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hb : 1 ≤ b) (hL : 1 ≤ L)
    (hscale : m ≤ L * b^(1/6 : ℝ))
    (hJ : 0 ≤ J) (hCs : 0 ≤ Cs) (hCo : 0 ≤ Co) (hD : 0 ≤ D)
    (hW : 0 ≤ W) (hA : 0 ≤ A)
    (K Kp : Lattice → ℝ) (w v : Lattice →₀ ℝ) (V Sc : Ω → Lattice → Amb n)
    (Y : Ω → Amb n)
    (hK : Summable (fun z => |K z|)) (hKe : Function.Even K)
    (hKp : Summable (fun z => |Kp z| * (1 + Bg.latticeRadius z)^2))
    (hKpm : ∑' z, Kp z = 1) (hKpe : Function.Even Kp)
    (hKpb : ∑' z, |Kp z| * (1 + Bg.latticeRadius z)^2 ≤ P)
    (hV : ∀ z, Measurable (fun q => V q z)) (hu : ∀ q z, ‖V q z‖ ≤ 1)
    (hch : ∀ z a, eLpNorm (fun q => V q (z+a) - V q z) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (D * Bg.latticeRadius a / Real.sqrt b))
    (hw : ∑ z ∈ w.support, |w z| ≤ W * J)
    (hv : ∑ z ∈ v.support, |v z| ≤ W * J)
    (hv₂ : Real.sqrt (∑ z ∈ v.support, v z^2) ≤ W * J / m)
    (hvd : ∀ a, (∑' z, |v z - v (z+a)|) ≤ (W * J / m) * Bg.latticeRadius a)
    (hSc : ∀ z, eLpNorm (fun q => Sc q z - b • ∑' a, K a • V q (z+a))
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal Cs)
    (hY : eLpNorm (fun q => Y q - Real.sqrt b • ∑ z ∈ v.support,
      v z • ∑' a, Kp a • V q (z+a)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Co * (Real.sqrt (∑ z ∈ v.support, v z^2) +
          (Real.sqrt b)⁻¹ * ∑ z ∈ v.support, |v z|)))
    (hd : let d := fun z => m^2 * (∑' a, K a * w (z+a)) - v z
      Summable (fun z => (1 + Bg.latticeRadius z / m) * |d z|) ∧
      (∑' z, d z) = 0 ∧ (∑' z, (1 + Bg.latticeRadius z / m) * |d z|) ≤ A * J / m^2) :
    eLpNorm (fun q => (m^2 / Real.sqrt b) • ∑ z ∈ w.support, w z • Sc q z - Y q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
      ((L^3 * Cs * W + D*A + Co * W * (1+L) + W*D/2*P) * J/m) := by
  have hm' : 0 < m := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨hs₁,hs₂,_⟩ := discrete_scale hm hb hL hscale
  have hk := kinetic_compare (ENNReal.one_le_ofReal.mpr hp) hb' hm' hD hCs K w v V Sc
    hK hKe hV hu (fun z => by simpa only [zero_add] using hch 0 z)
    (fun z _ => hSc z) hd
  let U := fun q => Real.sqrt b • ∑ z ∈ v.support, v z • V q z
  let C := Co * (Real.sqrt (∑ z ∈ v.support, v z^2) +
    (Real.sqrt b)⁻¹ * ∑ z ∈ v.support, |v z|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ho := observed_combine hp hb' (div_nonneg (mul_nonneg hW hJ) hm'.le) hD Kp v V Y
    hKp hKpm hKpe hV hu hvd hch C hC hY
  have hP' : (∑' z, |Kp z| * Bg.latticeRadius z^2) ≤ P := by
    apply LE.le.trans _ hKpb
    have hn (z : Lattice) : 0 ≤ |Kp z| * Bg.latticeRadius z ^ 2 := by positivity
    have hle (z : Lattice) : |Kp z| * Bg.latticeRadius z ^ 2 ≤
        |Kp z| * (1 + Bg.latticeRadius z)^2 := by
      have hr : 0 ≤ Bg.latticeRadius z := norm_nonneg _
      gcongr
      linarith
    exact (hKp.of_nonneg_of_le hn hle).tsum_le_tsum hle hKp
  have hC' : C ≤ Co * W * (1+L) * J / m := by
    calc
      _ ≤ Co * (W*J/m + (L/m) * (W*J)) := by
        dsimp [C]
        gcongr
      _ = _ := by ring
  let Z := fun q => (m^2 / Real.sqrt b) • ∑ z ∈ w.support, w z • Sc q z
  have he : (fun q => Z q - Y q) = (Z-U) + -(Y-U) := by
    funext q
    change Z q - Y q = Z q - U q + -(Y q - U q)
    abel
  change eLpNorm (fun q => Z q - Y q) _ μ ≤ _
  rw [he]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [eLpNorm_neg]
  refine (add_le_add hk ho).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (L^3/m) * (Cs * (W*J)) + D*m*(A*J/m^2) +
        (Co*W*(1+L)*J/m + (W*J/m)*D/2*P) := by
      gcongr
    _ = _ := by field_simp; ring

end SigmaModel.FieldDyadicDrift
