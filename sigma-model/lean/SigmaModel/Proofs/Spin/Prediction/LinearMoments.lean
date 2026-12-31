module

public import SigmaModel.Proofs.Spin.Prediction.MomentBounds
public import SigmaModel.Proofs.Spin.Linear.Selected
public import SigmaModel.Proofs.Spin.Linear.Row
public import SigmaModel.Proofs.Model.Norm.HarmonicNorm
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import SigmaModel.Proofs.Spin.Contraction.Scales
public import SigmaModel.Proofs.Spin.Linear.Linear

/-!
# Moments of the linear companion
L3389–L3393 and L3535. The row has restored mass one and a uniform first
absolute moment, so the normalized selected harmonic has an O(g) chord.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory Bg SpinLinearBounds SpinContraction
open scoped ENNReal NNReal

private theorem row_chord_moment {n : ℕ} {S : Finset Lattice} (o : S)
    (r a B : ℝ) (ha : 0 < a) (p : Lattice → ℝ)
    (hp : StarLe a o.1 p B) (μ : Measure (Config S n)) (q : ℝ≥0) (hq : 1 ≤ q)
    (g W : ℝ) (hg : 0 ≤ g) (hW : 0 ≤ W)
    (hch : ∀ y : S, SpinLpLe μ q (fun v => (v y : Amb n) - v o)
      (W*g*euclNorm (y.1-o.1))) :
    SpinLpLe μ q (fun v => ∑ y, spinSharp o r p y • ((v y : Amb n)-v o)) (B*W*g) := by
  let row := spinSharp o r p
  let M := fun v : Config S n => ∑ y, row y • ((v y : Amb n) - v o)
  have he : M = ∑ y : S, row y • (fun v : Config S n => (v y : Amb n) - v o) := by
    funext v
    simp only [M, Finset.sum_apply, Pi.smul_apply]
  have hMeas : StronglyMeasurable M := by
    rw [he]
    exact Finset.stronglyMeasurable_sum _ fun y _ => (hch y).1.const_smul _
  refine ⟨hMeas,?_⟩
  change eLpNorm M (q : ℝ≥0∞) μ ≤ ENNReal.ofReal (B*W*g)
  rw [he]
  refine (eLpNorm_sum_le (by exact_mod_cast hq)).trans ?_
  calc
    _ ≤ ∑ y : S, ENNReal.ofReal (|row y| * (W*g*euclNorm (y.1-o.1))) := by
      apply Finset.sum_le_sum
      intro y _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul_right (hch y).2 _
    _ = ENNReal.ofReal (∑ y : S, |row y| * (W*g*euclNorm (y.1-o.1))) := by
      exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (f := fun y : S => |row y| * (W*g*euclNorm (y.1-o.1)))
        (fun y _ => mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hW hg)
          (Real.sqrt_nonneg _)))).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = W*g * ∑ y : S, |row y| * euclNorm (y.1-o.1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (sharp_moment (r := r) o ha hp)
          (mul_nonneg hW hg)).trans_eq (by ring)

private theorem selected_row_chord {n l : ℕ} {S : Finset Lattice}
    (o : S) (r a B K : ℝ) (ha : 0 < a) (hB : 0 < B)
    (hn : 2 ≤ n) (p : Lattice → ℝ) (hp : StarLe a o.1 p B) (hm : HasSum p 1)
    (hd : ∀ z : Amb n, ‖z‖ ≤ 1+2*B → ‖fderiv ℝ (selectedHarmonic l) z‖ ≤ K)
    (v : Config S n) :
    ‖spinLinear l (spinSharp o r p) (ambientConfig v) - harmonic l (v o)‖ ≤
      K * ‖∑ y : S, spinSharp o r p y • ((v y : Amb n)-v o)‖ := by
  let row := spinSharp o r p
  let M := fun v : Config S n => ∑ y, row y • ((v y : Amb n) - v o)
  have hmass : ∑ y, row y = 1 := sharp_mass o r hm
  have hM : ∀ v, M v = (∑ y, row y • (v y : Amb n)) - v o := by
    intro v
    simp only [M, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hmass, one_smul]
  have hsel := selected_smooth (n := n) l hn
  let u := ∑ y, row y • (v y : Amb n)
  have hu : u ∈ Metric.closedBall (0 : Amb n) (1+2*B) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_sum_le _ _).trans ?_
    simpa [norm_smul, Real.norm_eq_abs] using sharp_abs (r := r) o ha hp hm
  have hv : (v o : Amb n) ∈ Metric.closedBall (0 : Amb n) (1+2*B) := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_eq_of_mem_sphere]
    linarith
  have h := (convex_closedBall (0 : Amb n) (1+2*B)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hsel.differentiable (by norm_num) z)
    (fun z hz => hd z (by simpa [Metric.mem_closedBall] using hz)) hv hu
  have hH : selectedHarmonic l (v o : Amb n) = harmonic l (v o) := by
    norm_num [selectedHarmonic, selector]
  rw [hH] at h
  have hM' : M v = u - v o := hM v
  rw [← hM'] at h
  simpa only [spinLinear, selectedHarmonic, u, row, ambientConfig] using h

private theorem norm_bound_lp {Ω E E' : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup E'] (μ : Measure Ω) (q : ℝ≥0)
    (f : Ω → E) (v : Ω → E') (C A : ℝ) (hC : 0 ≤ C)
    (hf : StronglyMeasurable f) (hv : SpinLpLe μ q v A)
    (hbound : ∀ x, ‖f x‖ ≤ C*‖v x‖) : SpinLpLe μ q f (C*A) := by
  refine ⟨hf,?_⟩
  have hmono : eLpNorm f (q:ℝ≥0∞) μ ≤
      eLpNorm (C • fun x => ‖v x‖) (q:ℝ≥0∞) μ :=
    eLpNorm_mono_real hf.aestronglyMeasurable hbound
  refine hmono.trans ?_
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hC,
    eLpNorm_norm _ hv.1.aestronglyMeasurable, ENNReal.ofReal_mul hC]
  exact mul_le_mul_right hv.2 _

private theorem companion_measurable {n l : ℕ} {S : Finset Lattice}
    (hn : 2 ≤ n) (row : S → ℝ) :
    StronglyMeasurable (fun v : Config S n => spinLinear l row (ambientConfig v)) := by
  have hc : Continuous (ambientConfig (ι := S) (n := n)) :=
    continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y)
  exact ((spinLinear_smooth (n := n) (l := l) hn row).continuous.comp hc).stronglyMeasurable

private theorem measured_harmonic {n l : ℕ} {S : Finset Lattice} (o : S) :
    StronglyMeasurable (fun v : Config S n => harmonic l (v o : Amb n)) := by
  have he : Measurable (fun v : Config S n => (v o : Amb n)) :=
    measurable_subtype_coe.comp (measurable_pi_apply o)
  exact ((measurable_harmonic (n := n) l).comp he).stronglyMeasurable

private theorem companion_moment_fixed {n l : ℕ} {S : Finset Lattice}
    (hn : 2 ≤ n) (a B K : ℝ) (ha : 0 < a) (hB : 0 < B) (hK : 0 < K)
    (hd : ∀ v : Amb n, ‖v‖ ≤ 1+2*B → ‖fderiv ℝ (selectedHarmonic l) v‖ ≤ K)
    (o : S) (r : ℝ) (p : Lattice → ℝ) (hp : StarLe a o.1 p B) (hm : HasSum p 1)
    (μ : Measure (Config S n)) (q : ℝ≥0) (hq : 1 ≤ q) (g W : ℝ)
    (hg : 0 ≤ g) (hW : 0 ≤ W)
    (hch : ∀ y : S, SpinLpLe μ q (fun v => (v y : Amb n) - v o)
      (W*g*euclNorm (y.1-o.1))) :
    SpinLpLe μ q (fun v => spinLinear l (spinSharp o r p) (ambientConfig v) -
      harmonic l (v o)) (K*B*W*g) := by
  let G := fun v : Config S n => spinLinear l (spinSharp o r p) (ambientConfig v)
  let M := fun v : Config S n => ∑ y, spinSharp o r p y • ((v y : Amb n) - v o)
  have hM : SpinLpLe μ q M (B*W*g) :=
    row_chord_moment o r a B ha p hp μ q hq g W hg hW hch
  have hGnorm (v : Config S n) : ‖G v - harmonic l (v o)‖ ≤ K * ‖M v‖ :=
    selected_row_chord (n := n) (l := l) o r a B K ha hB hn p hp hm hd v
  let E := fun v : Config S n => harmonic l (v o : Amb n)
  have hGMeas : StronglyMeasurable G :=
    companion_measurable (n := n) (l := l) hn (spinSharp o r p)
  have hEmeas : StronglyMeasurable E := measured_harmonic (n := n) (l := l) o
  have hsub : StronglyMeasurable (G-E) := hGMeas.sub hEmeas
  have h : SpinLpLe μ q (G-E) (K*(B*W*g)) :=
    norm_bound_lp (E := Tensor n l) (E' := Amb n) μ q (G-E) M K (B*W*g)
      hK.le hsub hM hGnorm
  have he : K*(B*W*g) = K*B*W*g := by ring
  rw [he] at h
  exact h

theorem companion_moment (n l : ℕ) (hn : 3 ≤ n) (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {S : Finset Lattice} (o : S) (r : ℝ) (p : Lattice → ℝ),
    StarLe a o.1 p B → HasSum p 1 →
    ∀ (μ : Measure (Config S n)) (q : ℝ≥0), 1 ≤ q → ∀ (g W : ℝ),
      0 ≤ g → 0 ≤ W →
      (∀ y : S, SpinLpLe μ q (fun v => (v y : Amb n) - v o)
        (W * g * euclNorm (y.1-o.1))) →
      let G := fun v : Config S n => spinLinear l (spinSharp o r p) (ambientConfig v)
      SpinLpLe μ q (fun v => G v - harmonic l (v o)) (D*W*g) := by
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨K,hK,hd⟩ := selected_deriv_bound (n := n) l hn₂ (1+2*B)
  exact ⟨K*B,mul_pos hK hB,fun {S} o r p hp hm μ q hq g W hg hW hch =>
    companion_moment_fixed hn₂ a B K ha hB hK hd o r p hp hm μ q hq g W hg hW hch⟩

theorem harmonic_unit_nonzero {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l) (v : Amb n)
    (hv : v ≠ 0) : ‖harmonic l v‖ = 1 := by
  let e : Sph n := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have he : harmonic l (e : Amb n) = harmonic l v :=
    harmonic_pos_smul l (inv_pos.mpr (norm_pos_iff.mpr hv)) v
  rw [← he]
  exact (HarmonicNorm.proof n l (by omega) hl e).2

theorem linear_good_unit (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (a B : ℝ)
    (ha : 0 < a) (hB : 0 < B) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ o : Lattice, ∀ p : Lattice → ℝ,
      StarLe a o p B → HasSum p 1 →
      let S := spinWindow o (spinRadius 1 b)
      ∀ Y : S, Y.1 = o → ∀ q : Config S n, spinGood b 3 q →
        ‖spinLinear l (spinSharp Y (spinRadius 1 b) p) (ambientConfig q)‖ = 1 := by
  obtain ⟨_,D,b₁,_,hD,hb₁,H⟩ := SpinLinear.proof n l hn hl a B ha hB
  obtain ⟨b₂,hb₂,hsmall⟩ := SpinContraction.noise_mul_log_pow_small 2
    (ε := (4*D)⁻¹) (by positivity)
  refine ⟨max b₁ b₂,hb₁.trans_le (le_max_left _ _),?_⟩
  intro b hb o p hp hm S Y hY q hq
  let v := ∑ y : S, spinSharp Y (spinRadius 1 b) p y • (q y : Amb n)
  have hh := (H b ((le_max_left _ _).trans hb) o p hp hm Y hY q).2 hq
  have hb' : 1 < b := hb₁.trans_le ((le_max_left _ _).trans hb)
  have hlog := Real.log_nonneg hb'.le
  have hsmall' := hsmall b (Real.log b) ((le_max_right _ _).trans hb) hlog (by linarith)
  have hdist : ‖v - (q Y : Amb n)‖ ≤ 1/4 := by
    refine hh.trans ?_
    have h := mul_le_mul_of_nonneg_left hsmall' hD.le
    refine (by simpa [mul_assoc] using h : D * spinNoise b * Real.log b^2 ≤ D*(4*D)⁻¹).trans_eq ?_
    field_simp
  have hnorm : 3/4 ≤ ‖v‖ := by
    have h := norm_sub_rev v (q Y : Amb n)
    have h' := norm_sub_le_norm_sub_add_norm_sub (q Y : Amb n) v (0 : Amb n)
    rw [sub_zero,sub_zero, norm_eq_of_mem_sphere, ← norm_sub_rev v (q Y : Amb n)] at h'
    linarith
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  change ‖selector ‖v‖ • harmonic l v‖ = 1
  rw [SelectorFlatDeriv.proof.2.2.2.1 _ hnorm, one_smul, harmonic_unit_nonzero hn hl v hv]

end SigmaModel.SpinPredictionBounds
