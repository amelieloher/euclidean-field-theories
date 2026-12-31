module

public import SigmaModel.Proofs.FieldLimit.ObservedSymmetry.SeriesNorm
public import SigmaModel.Proofs.FieldLimit.ObservedSymmetry.Symmetry

/-! Weighted score and convolution comparison in L8077–L8081. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

theorem weighted_sum_bound {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (s : Finset ι) (w : ι → ℝ) (V : Ω → ι → E) {D : ℝ} (hD : 0 ≤ D)
    (hV : ∀ z ∈ s, eLpNorm (fun q => V q z) p μ ≤ ENNReal.ofReal D) :
    eLpNorm (fun q => ∑ z ∈ s, w z • V q z) p μ ≤
      ENNReal.ofReal (D * ∑ z ∈ s, |w z|) := by
  rw [show (fun q => ∑ z ∈ s, w z • V q z) =
    ∑ z ∈ s, (w z • fun q => V q z) by funext q; simp]
  refine (eLpNorm_sum_le hp).trans ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_le_sum
  intro z hz
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, mul_comm D, ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  exact hV z hz

private theorem convolution_summable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (w : Lattice →₀ ℝ) (K : Lattice → ℝ)
    (V : Lattice → E) (hK : Summable (fun v => |K v|)) (hV : ∀ z, ‖V z‖ ≤ 1) :
    Summable (fun x : Lattice × Lattice => (w x.1 * K x.2) • V (x.1 + x.2)) := by
  have hw : Summable (fun z : Lattice => |w z|) :=
    summable_of_ne_finset_zero (s := w.support) (fun z hz => by
      simp [Finsupp.notMem_support_iff.mp hz])
  apply (hw.mul_of_nonneg hK (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded
  intro x
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (by positivity) (hV _)

theorem convolution_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : Lattice →₀ ℝ) (K : Lattice → ℝ) (V : Lattice → E)
    (hK : Summable (fun v => |K v|)) (he : Function.Even K)
    (hV : ∀ z, ‖V z‖ ≤ 1) :
    (∑ z ∈ w.support, w z • ∑' v, K v • V (z + v)) =
      ∑' z, (∑' v, K v * w (z + v)) • V z := by
  classical
  let G (x : Lattice × Lattice) := (w x.1 * K x.2) • V (x.1 + x.2)
  let e : Lattice × Lattice ≃ Lattice × Lattice :=
    { toFun := fun x => (x.1 + x.2, -x.2)
      invFun := fun x => (x.1 + x.2, -x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  let F (x : Lattice × Lattice) := (K x.2 * w (x.1 + x.2)) • V x.1
  have hG : Summable G := convolution_summable w K V hK hV
  have hFG (x : Lattice × Lattice) : F (e x) = G x := by
    simp [F, G, e, he x.2, mul_comm, add_assoc]
  have hF : Summable F := e.summable_iff.mp (hG.congr fun x => (hFG x).symm)
  calc
    _ = ∑' z, ∑' v, G (z,v) := by
      rw [tsum_eq_sum (s := w.support)]
      · apply Finset.sum_congr rfl
        intro z _
        have hs : Summable (fun v => K v • V (z + v)) :=
          hK.of_norm_bounded fun v => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (hV _)
        simpa only [G, mul_smul] using (hs.hasSum.const_smul (w z)).tsum_eq.symm
      · intro z hz
        simp [G, Finsupp.notMem_support_iff.mp hz]
    _ = ∑' x, G x := hG.tsum_prod.symm
    _ = ∑' x, F x := by rw [← e.tsum_eq F]; exact tsum_congr fun x => (hFG x).symm
    _ = _ := by
      rw [hF.tsum_prod]
      apply tsum_congr
      intro z
      have hs : Summable (fun v => K v * w (z + v)) :=
        summable_of_ne_finset_zero (s := w.support.map (Equiv.addLeft z).symm.toEmbedding)
          (fun v hv => by
            have h : z + v ∉ w.support := fun h => hv (Finset.mem_map.mpr
              ⟨z + v, h, by simp⟩)
            simp [Finsupp.notMem_support_iff.mp h])
      exact (hs.hasSum.smul_const (V z)).tsum_eq

/-- A zero-mass summable row can be tested against chords to a fixed reference spin. -/
theorem zero_mass_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ}
    (d : Lattice → ℝ) (V : Ω → Lattice → Amb n)
    {b m D A : ℝ} (hb : 0 < b) (hm : 0 < m) (hD : 0 ≤ D)
    (hd : Summable (fun z => (1 + Bg.latticeRadius z / m) * |d z|))
    (hzero : ∑' z, d z = 0)
    (hbound : ∑' z, (1 + Bg.latticeRadius z / m) * |d z| ≤ A)
    (hV : ∀ z, Measurable (fun q => V q z)) (hunit : ∀ q z, ‖V q z‖ ≤ 1)
    (hc : ∀ z, eLpNorm (fun q => V q z - V q 0) p μ ≤
      ENNReal.ofReal (D * Bg.latticeRadius z / Real.sqrt b)) :
    eLpNorm (fun q => Real.sqrt b • ∑' z, d z • V q z) p μ ≤ ENNReal.ofReal (D * m * A) := by
  have hr (z : Lattice) : 0 ≤ Bg.latticeRadius z := norm_nonneg _
  have hd₀ : Summable (fun z => |d z|) :=
    hd.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z =>
      le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (div_nonneg (hr z) hm.le)))
  have hseries (q : Ω) : Summable (fun z => d z • (V q z - V q 0)) :=
    (hd₀.mul_left 2).of_norm_bounded fun z => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm 2]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le ..).trans (by linarith [hunit q z, hunit q 0])) (abs_nonneg _)
  have heq (q : Ω) : (∑' z, d z • (V q z - V q 0)) = ∑' z, d z • V q z := by
    have hs : Summable (fun z => d z • V q z) := hd₀.of_norm_bounded fun z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hunit q z)
    have hs' : HasSum (fun z => d z • V q 0) 0 := by
      have hds : Summable d := (show Summable (fun z => ‖d z‖) from hd₀).of_norm
      have h := hds.hasSum.smul_const (V q 0)
      rw [hzero, zero_smul] at h
      exact h
    simpa only [smul_sub, sub_zero] using (hs.hasSum.sub hs').tsum_eq
  simp_rw [← heq]
  change eLpNorm (Real.sqrt b • fun q => ∑' z, d z • (V q z - V q 0)) p μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have he (z : Lattice) : eLpNorm (fun q => d z • (V q z - V q 0)) p μ ≤
      ENNReal.ofReal (D * m / Real.sqrt b * ((1 + Bg.latticeRadius z / m) * |d z|)) := by
    change eLpNorm (d z • fun q => V q z - V q 0) p μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    refine (mul_le_mul_right (hc z) (ENNReal.ofReal |d z|)).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [show D * m / Real.sqrt b * ((1 + Bg.latticeRadius z / m) * |d z|) =
      |d z| * (D * (m + Bg.latticeRadius z) / Real.sqrt b) by field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm.le) hD) (Real.sqrt_nonneg _))
      (abs_nonneg _)
  have h := (FieldObserved.eLpNorm_tsum_le hp
    (fun z q => d z • (V q z - V q 0))
    (fun z => (measurable_const (a := d z)).smul ((hV z).sub (hV 0))) hseries).trans
      (ENNReal.tsum_le_tsum he)
  have hnonneg (z : Lattice) : 0 ≤ D * m / Real.sqrt b *
      ((1 + Bg.latticeRadius z / m) * |d z|) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith [div_nonneg (hr z) hm.le]) (abs_nonneg _))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg
    (hd.mul_left (D * m / Real.sqrt b)), tsum_mul_left] at h
  refine (mul_le_mul_right h (ENNReal.ofReal (Real.sqrt b))).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show Real.sqrt b * (D * m / Real.sqrt b *
    ∑' z, (1 + Bg.latticeRadius z / m) * |d z|) =
      D * m * ∑' z, (1 + Bg.latticeRadius z / m) * |d z| by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hb)]]
  exact mul_le_mul_of_nonneg_left hbound (mul_nonneg hD hm.le)

theorem observed_combine {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {p b A D : ℝ} (hp : 1 ≤ p) (hb : 0 < b)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (K : Lattice → ℝ) (w : Lattice →₀ ℝ)
    (V : Ω → Lattice → Amb n) (Y : Ω → Amb n)
    (hK : Summable (fun v => |K v| * (1 + Bg.latticeRadius v)^2))
    (hKmass : ∑' v, K v = 1) (hKe : Function.Even K)
    (hV : ∀ z, Measurable (fun q => V q z)) (hunit : ∀ q z, ‖V q z‖ ≤ 1)
    (hw : ∀ v, (∑' z, |w z - w (z + v)|) ≤ A * Bg.latticeRadius v)
    (hc : ∀ z v, eLpNorm (fun q => V q (z+v) - V q z) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (D * Bg.latticeRadius v / Real.sqrt b))
    (C : ℝ) (hC : 0 ≤ C)
    (hY : eLpNorm (fun q => Y q - Real.sqrt b • ∑ z ∈ w.support,
      w z • ∑' v, K v • V q (z+v)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun q => Y q - Real.sqrt b • ∑ z ∈ w.support, w z • V q z)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
        (C + A * D / 2 * ∑' v, |K v| * Bg.latticeRadius v ^ 2) := by
  have h := (FieldObservedSymmetry.proof Ω μ n p b A D hp hb hA hD K w V
    hK hKmass hKe hV hunit hw hc).2
  let X := fun q => Real.sqrt b • ∑ z ∈ w.support, w z • ∑' v, K v • V q (z+v)
  let Z := fun q => Real.sqrt b • ∑ z ∈ w.support, w z • V q z
  have he : (fun q => Y q - Z q) = (Y-X)+(X-Z) := by
    funext q
    change Y q - Z q = Y q - X q + (X q - Z q)
    abel
  have hh : X-Z = fun q => Real.sqrt b • ∑ z ∈ w.support,
      w z • ((∑' v, K v • V q (z+v)) - V q z) := by
    funext q
    dsimp [X,Z]
    simp only [smul_sub, Finset.sum_sub_distrib]
  change eLpNorm (fun q => Y q - Z q) (ENNReal.ofReal p) μ ≤ _
  rw [he]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [hh]
  exact (add_le_add hY h).trans_eq (by
    rw [← ENNReal.ofReal_add hC (mul_nonneg (by positivity)
      (tsum_nonneg fun v => mul_nonneg (abs_nonneg _) (sq_nonneg _)))])

/-- The last convolution error in L8077–L8081, prior to forwarding. -/
theorem kinetic_compare {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {m b D C A : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (K : Lattice → ℝ) (w v : Lattice →₀ ℝ)
    (V Sc : Ω → Lattice → Amb n)
    (hK : Summable (fun z => |K z|)) (hKe : Function.Even K)
    (hV : ∀ z, Measurable (fun q => V q z)) (hunit : ∀ q z, ‖V q z‖ ≤ 1)
    (hc : ∀ z, eLpNorm (fun q => V q z - V q 0) p μ ≤
      ENNReal.ofReal (D * Bg.latticeRadius z / Real.sqrt b))
    (hSc : ∀ z ∈ w.support, eLpNorm (fun q => Sc q z -
      b • ∑' a, K a • V q (z+a)) p μ ≤ ENNReal.ofReal C)
    (hd : let d := fun z => m^2 * (∑' a, K a * w (z+a)) - v z
      Summable (fun z => (1 + Bg.latticeRadius z / m) * |d z|) ∧
      (∑' z, d z) = 0 ∧ (∑' z, (1 + Bg.latticeRadius z / m) * |d z|) ≤ A) :
    eLpNorm (fun q => (m^2 / Real.sqrt b) • ∑ z ∈ w.support, w z • Sc q z -
      Real.sqrt b • ∑ z ∈ v.support, v z • V q z) p μ ≤ ENNReal.ofReal
      (m^2 / Real.sqrt b * (C * ∑ z ∈ w.support, |w z|) + D * m * A) := by
  classical
  let d := fun z => m^2 * (∑' a, K a * w (z+a)) - v z
  let F := fun q => (m^2 / Real.sqrt b) • ∑ z ∈ w.support,
    w z • (Sc q z - b • ∑' a, K a • V q (z+a))
  let G := fun q => Real.sqrt b • ∑' z, d z • V q z
  have hf : eLpNorm F p μ ≤ ENNReal.ofReal (m^2 / Real.sqrt b *
      (C * ∑ z ∈ w.support, |w z|)) := by
    change eLpNorm ((m^2 / Real.sqrt b) • _) p μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (weighted_sum_bound hp w.support w
      (fun q z => Sc q z - b • ∑' a, K a • V q (z+a)) hC hSc) _
  have hg : eLpNorm G p μ ≤ ENNReal.ofReal (D*m*A) :=
    zero_mass_bound hp d V hb hm hD hd.1 hd.2.1 hd.2.2 hV hunit hc
  have he (q : Ω) : (m^2 / Real.sqrt b) • ∑ z ∈ w.support, w z • Sc q z -
      Real.sqrt b • ∑ z ∈ v.support, v z • V q z = F q + G q := by
    let c := fun z => ∑' a, K a * w (z+a)
    have hc' : Summable (fun z => c z • V q z) := by
      -- Absolute convergence follows from the product of the two absolute sums.
      have hs : Summable (fun z : Lattice => (m^2 * c z) • V q z) := by
        have hvs : Summable (fun z => v z • V q z) :=
          summable_of_ne_finset_zero (s := v.support) fun z hz => by
            simp [Finsupp.notMem_support_iff.mp hz]
        have hd' : Summable (fun z => d z • V q z) :=
          hd.1.of_norm_bounded fun z => by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hunit q z)).trans
              (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right
                (div_nonneg (show 0 ≤ Bg.latticeRadius z from norm_nonneg _) hm.le)))
        exact (hd'.add hvs).congr fun z => by simp [d,c,sub_smul]
      have h := hs.const_smul (m^2)⁻¹
      exact h.congr fun z => by rw [mul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hvs : Summable (fun z => v z • V q z) :=
      summable_of_ne_finset_zero (s := v.support) fun z hz => by
        simp [Finsupp.notMem_support_iff.mp hz]
    have hg' : (∑' z, d z • V q z) =
        m^2 • (∑' z, c z • V q z) - ∑ z ∈ v.support, v z • V q z := by
      have h := ((hc'.hasSum.const_smul (m^2)).sub hvs.hasSum).tsum_eq
      have hv : (∑' z, v z • V q z) = ∑ z ∈ v.support, v z • V q z :=
        tsum_eq_sum (fun z hz => by simp [Finsupp.notMem_support_iff.mp hz])
      rw [hv] at h
      simpa only [d,c,sub_smul,mul_smul] using h
    have hscale : (m^2 / Real.sqrt b) * b = Real.sqrt b * m^2 := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hb)]
      rw [Real.sq_sqrt hb.le]
    have hF : F q = (m^2 / Real.sqrt b) • ∑ z ∈ w.support, w z • Sc q z -
        (Real.sqrt b * m^2) • ∑' z, c z • V q z := by
      unfold F
      simp only [smul_sub, Finset.sum_sub_distrib]
      congr 1
      simp_rw [smul_comm (w _) b]
      rw [← Finset.smul_sum, smul_smul, hscale, convolution_swap w K (V q) hK hKe (hunit q)]
    have hG : G q = (Real.sqrt b * m^2) • (∑' z, c z • V q z) -
        Real.sqrt b • ∑ z ∈ v.support, v z • V q z := by
      unfold G
      rw [hg', smul_sub, smul_smul]
    rw [hF,hG]
    abel
  have hfun : (fun q => (m^2 / Real.sqrt b) • ∑ z ∈ w.support, w z • Sc q z -
      Real.sqrt b • ∑ z ∈ v.support, v z • V q z) = F + G := funext he
  rw [hfun]
  refine (eLpNorm_add_le hp).trans ((add_le_add hf hg).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by
    have hA := (tsum_nonneg fun z => mul_nonneg
      (add_nonneg zero_le_one (div_nonneg (show 0 ≤ Bg.latticeRadius z from norm_nonneg _) hm.le))
      (abs_nonneg (d z))).trans hd.2.2
    positivity)]

end SigmaModel.FieldDyadicDrift
