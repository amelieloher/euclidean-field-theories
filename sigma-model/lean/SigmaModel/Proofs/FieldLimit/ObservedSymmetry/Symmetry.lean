module

public import SigmaModel.Statements.FieldLimit.Observed
public import SigmaModel.Proofs.FieldLimit.ObservedSymmetry.SeriesNorm

/-! FieldObservedSymmetry, e.field.observed (L7986–L7991). -/

public section

open MeasureTheory ENNReal
open scoped ENNReal

namespace SigmaModel
namespace FieldObserved

private theorem weightDiff_support (w : Lattice →₀ ℝ) (v z : Lattice)
    (hz : z ∉ w.support ∪ w.support.map (Equiv.subRight v).toEmbedding) :
    w z = 0 ∧ w (z + v) = 0 := by
  classical
  have h := Finset.notMem_union.mp hz
  refine ⟨Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp ?_⟩
  intro hm
  apply h.2
  exact Finset.mem_map.mpr ⟨z + v, hm, by simp⟩

private theorem paired_row {n : ℕ} (w : Lattice →₀ ℝ) (U : Lattice → Amb n)
    (K : Lattice → ℝ) (he : Function.Even K) (v : Lattice) :
    (∑' z, (K v * (w z - w (z + v))) • (U (z + v) - U z)) =
      (∑ z ∈ w.support, (K v * w z) • (U (z + v) - U z)) +
      (∑ z ∈ w.support, (K (-v) * w z) • (U (z + -v) - U z)) := by
  classical
  let f (z : Lattice) := (K v * w z) • (U (z + v) - U z)
  let g (z : Lattice) := (K (-v) * w z) • (U (z + -v) - U z)
  have hf : ∀ z ∉ w.support, f z = 0 := by
    intro z hz
    simp [f, Finsupp.notMem_support_iff.mp hz]
  have hg : ∀ z ∉ w.support, g z = 0 := by
    intro z hz
    simp [g, Finsupp.notMem_support_iff.mp hz]
  let e := Equiv.addRight v
  have hfs : Summable f := summable_of_ne_finset_zero hf
  have hgs : Summable (fun z => g (e z)) :=
    e.summable_iff.mpr (summable_of_ne_finset_zero hg)
  calc
    _ = ∑' z, (f z + g (e z)) := by
      apply tsum_congr
      intro z
      simp only [f, g, show e z = z + v from rfl, he v, add_assoc, add_neg_cancel,
        add_zero, mul_sub, sub_smul, smul_sub]
      abel
    _ = (∑' z, f z) + ∑' z, g (e z) := hfs.tsum_add hgs
    _ = _ := by rw [e.tsum_eq, tsum_eq_sum hf, tsum_eq_sum hg]

private theorem paired_sum {n : ℕ} (w : Lattice →₀ ℝ) (U : Lattice → Amb n)
    (K : Lattice → ℝ) (hK : Summable (fun v => |K v|))
    (hm : (∑' v, K v) = 1) (he : Function.Even K) (hU : ∀ z, ‖U z‖ ≤ 1) :
    let S := ∑ z ∈ w.support, w z • ((∑' v, K v • U (z + v)) - U z)
    (∑' v, ∑' z, (K v * (w z - w (z + v))) • (U (z + v) - U z)) = S + S := by
  classical
  dsimp only
  let H (v : Lattice) := ∑ z ∈ w.support, (K v * w z) • (U (z + v) - U z)
  have h₁ (z : Lattice) : Summable (fun v => K v • U (z + v)) :=
    hK.of_norm_bounded fun v => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hU _)
  have h₂ (z : Lattice) : HasSum (fun v => K v • U z) (U z) := by
    have hKr : Summable K := (by
      simpa only [Real.norm_eq_abs] using hK : Summable fun v => ‖K v‖).of_norm
    have h := hKr.hasSum.smul_const (U z)
    rw [hm, one_smul] at h
    exact h
  have h₃ (z : Lattice) :
      HasSum (fun v => (K v * w z) • (U (z + v) - U z))
        (w z • ((∑' v, K v • U (z + v)) - U z)) := by
    convert ((h₁ z).hasSum.sub (h₂ z)).const_smul (w z) using 1
    funext v
    rw [← smul_sub, smul_smul, mul_comm]
  have hh : HasSum H (∑ z ∈ w.support, w z • ((∑' v, K v • U (z + v)) - U z)) :=
    hasSum_sum fun z _ => h₃ z
  have hn : Summable (fun v => H (-v)) := (Equiv.neg Lattice).summable_iff.mpr hh.summable
  simp_rw [paired_row w U K he]
  change (∑' v, (H v + H (-v))) = _
  rw [hh.summable.tsum_add hn, show (∑' v, H (-v)) = ∑' v, H v from
    (Equiv.neg Lattice).tsum_eq H, hh.tsum_eq]

private theorem row_eq_sum {n : ℕ} (w : Lattice →₀ ℝ) (U : Lattice → Amb n)
    (K : Lattice → ℝ) (v : Lattice) :
    (∑' z, (K v * (w z - w (z + v))) • (U (z + v) - U z)) =
      ∑ z ∈ w.support ∪ w.support.map (Equiv.subRight v).toEmbedding,
        (K v * (w z - w (z + v))) • (U (z + v) - U z) := by
  classical
  apply tsum_eq_sum
  intro z hz
  obtain ⟨h₁, h₂⟩ := weightDiff_support w v z hz
  simp [h₁, h₂]

private theorem row_abs_sum (w : Lattice →₀ ℝ) (v : Lattice) :
    (∑' z, |w z - w (z + v)|) =
      ∑ z ∈ w.support ∪ w.support.map (Equiv.subRight v).toEmbedding,
        |w z - w (z + v)| := by
  classical
  apply tsum_eq_sum
  intro z hz
  obtain ⟨h₁, h₂⟩ := weightDiff_support w v z hz
  simp [h₁, h₂]

private theorem row_pointwise_bound {n : ℕ} (w : Lattice →₀ ℝ) (U : Lattice → Amb n)
    (K : Lattice → ℝ) (v : Lattice) (hU : ∀ z, ‖U z‖ ≤ 1) :
    ‖∑' z, (K v * (w z - w (z + v))) • (U (z + v) - U z)‖ ≤
      2 * |K v| * (∑' z, |w z - w (z + v)|) := by
  classical
  rw [row_eq_sum, row_abs_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have h := (norm_sub_le (U (z + v)) (U z)).trans (add_le_add (hU _) (hU _))
  calc
    _ ≤ (|K v| * |w z - w (z + v)|) * 2 := by
      gcongr
      norm_num at h ⊢
      exact h
    _ = _ := by ring

private theorem row_lp_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (w : Lattice →₀ ℝ)
    (V : Ω → Lattice → Amb n) (K : Lattice → ℝ) (v : Lattice) {a : ℝ}
    (ha : 0 ≤ a) (hV : ∀ z, eLpNorm (fun q => V q (z + v) - V q z) p μ ≤
      ENNReal.ofReal a) :
    eLpNorm (fun q => ∑' z, (K v * (w z - w (z + v))) • (V q (z + v) - V q z))
      p μ ≤ ENNReal.ofReal (|K v| * a * (∑' z, |w z - w (z + v)|)) := by
  classical
  let s := w.support ∪ w.support.map (Equiv.subRight v).toEmbedding
  let f (z : Lattice) (q : Ω) := (K v * (w z - w (z + v))) • (V q (z + v) - V q z)
  have he : (fun q => ∑' z, f z q) = ∑ z ∈ s, f z := by
    funext q
    rw [Finset.sum_apply]
    exact row_eq_sum w (V q) K v
  change eLpNorm (fun q => ∑' z, f z q) p μ ≤ _
  rw [he, row_abs_sum, Finset.mul_sum]
  refine (eLpNorm_sum_le hp).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => by positivity)]
  apply Finset.sum_le_sum
  intro z _
  change eLpNorm ((K v * (w z - w (z + v))) •
    (fun q => V q (z + v) - V q z)) p μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_mul]
  have hle : ENNReal.ofReal (|K v| * |w z - w (z + v)|) *
      eLpNorm (fun q => V q (z + v) - V q z) p μ ≤
      ENNReal.ofReal (|K v| * |w z - w (z + v)|) * ENNReal.ofReal a := by
    gcongr
    exact hV z
  refine hle.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), show |K v| * |w z - w (z + v)| * a =
    |K v| * a * |w z - w (z + v)| by ring]

end FieldObserved

open FieldObserved in
theorem FieldObservedSymmetry.proof : FieldObservedSymmetry.Stmt := by
  classical
  intro Ω _ μ _ n p b A D hp hb hA hD K w V hK hm he hV hU hw hc
  dsimp only
  let r := Bg.latticeRadius
  have hr (v : Lattice) : 0 ≤ r v := norm_nonneg _
  have hroot := Real.sqrt_pos.2 hb
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hK₀ : Summable (fun v => |K v|) :=
    hK.of_nonneg_of_le (fun _ => abs_nonneg _) fun v =>
      le_mul_of_one_le_right (abs_nonneg _) (by have := hr v; nlinarith)
  have hK₂ : Summable (fun v => |K v| * r v ^ 2) :=
    hK.of_nonneg_of_le (fun v => mul_nonneg (abs_nonneg _) (sq_nonneg (r v)))
      fun v => by have := hr v; gcongr; linarith
  let f (v : Lattice) (q : Ω) :=
    ∑' z, (K v * (w z - w (z + v))) • (V q (z + v) - V q z)
  have hf (v : Lattice) : Measurable (f v) := by
    simp only [f, row_eq_sum]
    refine Finset.measurable_sum _ fun z _ => ?_
    exact (measurable_const (a := K v * (w z - w (z + v)))).smul
      ((hV (z + v)).sub (hV z))
  have hs (q : Ω) : Summable (fun v => f v q) := by
    apply (hK.mul_left (2 * A)).of_norm_bounded
    intro v
    calc
      ‖f v q‖ ≤ 2 * |K v| * (∑' z, |w z - w (z + v)|) :=
        row_pointwise_bound w (V q) K v (hU q)
      _ ≤ 2 * |K v| * (A * r v) := by gcongr; exact hw v
      _ = (2 * A) * (|K v| * r v) := by ring
      _ ≤ (2 * A) * (|K v| * (1 + r v) ^ 2) := by
        gcongr
        have := hr v
        nlinarith
  have hidentity (q : Ω) :
      Real.sqrt b • ∑ z ∈ w.support, w z • ((∑' v, K v • V q (z + v)) - V q z) =
        (Real.sqrt b / 2) • ∑' v, f v q := by
    rw [show (∑' v, f v q) = _ from paired_sum w (V q) K hK₀ hm he (hU q)]
    rw [smul_add, ← add_smul]
    congr 1
    ring
  refine ⟨hidentity, ?_⟩
  rw [funext hidentity]
  change eLpNorm ((Real.sqrt b / 2) • (fun q => ∑' v, f v q))
    (ENNReal.ofReal p) μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have hbound (v : Lattice) :
      eLpNorm (f v) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (A * D / Real.sqrt b * (|K v| * r v ^ 2)) := by
    refine (row_lp_bound hp' w V K v (div_nonneg (mul_nonneg hD (hr v)) hroot.le)
      (fun z => hc z v)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ |K v| * (D * r v / Real.sqrt b) * (A * r v) :=
        mul_le_mul_of_nonneg_left (hw v)
          (mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg hD (hr v)) hroot.le))
      _ = _ := by ring
  have hsum := (eLpNorm_tsum_le hp' f hf hs).trans (ENNReal.tsum_le_tsum hbound)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => by positivity)
    (hK₂.mul_left (A * D / Real.sqrt b)), tsum_mul_left] at hsum
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt b / 2) *
        ENNReal.ofReal (A * D / Real.sqrt b * ∑' v, |K v| * r v ^ 2) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

end SigmaModel
