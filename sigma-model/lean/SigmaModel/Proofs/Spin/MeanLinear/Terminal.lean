module

public import SigmaModel.Proofs.Spin.MeanLinear.Normalization
public import SigmaModel.Proofs.Spin.MeanLinear.Row
public import SigmaModel.Proofs.Spin.Means.AxisEstimates

/-!
# Terminal linear comparison on a fixed history
L3633–L3642, for SpinMeanLinearComparison.
-/

public section

namespace SigmaModel.SpinMeanLinear

open MeasureTheory SpinMeanProof SpinPredictionBounds CostAngleChord
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- Isometric reindexing preserves a moment budget. -/
theorem moment_isometry {Ω E F : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {μ : Measure Ω} {p : ℝ≥0} {v : Ω → E} {A : ℝ} (J : E ≃ₗᵢ[ℝ] F)
    (h : SpinLpLe μ p v A) : SpinLpLe μ p (fun q => J (v q)) A :=
  h.of_pointwise (J.continuous.comp_stronglyMeasurable h.1) (fun q => by rw [J.norm_map])

/-- Average pointwise moment estimates with a deterministic nonempty cell. -/
theorem moment_average {Ω E I : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (S : Finset I) (hS : S.Nonempty) (f : I → Ω → E) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ x ∈ S, SpinLpLe μ p (f x) A) :
    SpinLpLe μ p ((S.card : ℝ)⁻¹ • ∑ x ∈ S, f x) A := by
  have h := (SpinLpLe.sum hp S f (fun _ => A) hf (fun _ _ => hA)).smul (S.card : ℝ)⁻¹
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  apply h.mono
  rw [abs_of_nonneg (by positivity), Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- At the terminal level one has a radial correction of order g², and the
transverse error after normalization and restoring the row is of order g³. -/
theorem terminal_site {Ω G : Type} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    (T : Periods G) (q : Ω → Config G n) (hq : Measurable q)
    (o : Lattice) (r : ℕ) (a B : ℝ) (ha : 0 < a) (hB : 0 < B)
    (row : Lattice → ℝ) (hrow : StarLe a o row B) (hmass : HasSum row 1)
    (g A W : ℝ) (hg : 0 ≤ g) (hA : 0 ≤ A) (hW : 0 ≤ W) (w : ℝ)
    (hw : |w-1| ≤ 2*A*g^2) (hw₀ : |w| ≤ 3)
    (F : Ω → Tensor n 1)
    (hF : SpinLpLe μ p (fun z => F z -
      spinLinear 1 (spinSharp ⟨o,spinWindow_centre o r⟩ r row)
        (Bg.ambientConfig (spinRestrict T (spinWindow o r) (q z)))) (A*g^3))
    (hch : ∀ y : Lattice, SpinLpLe μ (2*(2*p))
      (fun z => (q z (T.proj y) : Amb n)-q z (T.proj o))
      (W*g*euclNorm (y-o)))
    (htail : Real.exp (-a*((r : ℝ)/10)) ≤ g^3) :
    let e := fun z => (q z (T.proj o) : Amb n)
    let v := fun z => ∑ y : spinWindow o r,
      spinSharp ⟨o,spinWindow_centre o r⟩ r row y • (q z (T.proj y.1) : Amb n)
    let R := fun z => inner ℝ ((w*normalization ‖v z‖-1) • v z) (e z)
    let U := fun z => ∑ y, (∑' x : {x : Lattice // T.proj x = y}, row x.1) •
      (q z y : Amb n)
    let D := B*W + (B*W^2+(B*W)^2)
    SpinLpLe μ p R ((4*A+4*D)*(1+2*B)*g^2) ∧
      SpinLpLe μ p (fun z => w • (degreeOneIso n).symm (F z)-U z-R z • e z)
        ((3*A+(4*A+4*D)*D+2*B)*g^3) := by
  intro e v R U D
  let o' : spinWindow o r := ⟨o,spinWindow_centre o r⟩
  let s := spinSharp o' r row
  let f := fun (y : spinWindow o r) z => (q z (T.proj y.1) : Amb n)
  have hf (y : spinWindow o r) : StronglyMeasurable (f y) := by
    exact (measurable_subtype_coe.comp ((measurable_pi_apply _).comp hq)).stronglyMeasurable
  have he : StronglyMeasurable e :=
    (measurable_subtype_coe.comp ((measurable_pi_apply _).comp hq)).stronglyMeasurable
  have hv : StronglyMeasurable v := by
    have h := Finset.stronglyMeasurable_sum Finset.univ fun y _ => (hf y).const_smul (s y)
    convert h using 1
    funext z
    simp [v,f,s,o',Finset.sum_apply,Pi.smul_apply]
  have hnorm (z : Ω) : ‖v z‖ ≤ 1+2*B := by
    refine (norm_sum_le _ _).trans ?_
    simpa [s,v,o',norm_smul,Real.norm_eq_abs] using
      SpinLinearBounds.sharp_abs (r := (r : ℝ)) o' ha hrow hmass
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmoment := row_moments hp s (fun y => euclNorm (y.1-o)) (fun _ => Real.sqrt_nonneg _)
    B W g hB.le hW hg
    (SpinLinearBounds.sharp_mass o' r hmass)
    (SpinLinearBounds.sharp_moment o' ha hrow)
    (sharp_second_moment o' ha hrow) f e hf (fun _ _ => by simp [f]) (fun _ => by simp [e])
    (fun y => hch y.1)
  have hc : SpinLpLe μ (2*p) (v-e) (D*g) := hmoment.1.mono (by
    dsimp [D]; nlinarith [mul_nonneg hg (show 0 ≤ B*W^2+(B*W)^2 by positivity)])
  have hl : SpinLpLe μ (2*p) (fun z => ‖v z‖-1) (D*g^2) := hmoment.2.mono (by
    dsimp [D]; nlinarith [mul_nonneg (mul_nonneg hB.le hW) (sq_nonneg g)])
  have hN := normalized_comparison hp v e hv he (fun _ => by simp [e])
    (1+2*B) (by positivity) hnorm g (2*A) D hg (by positivity) hD w hw hc hl
  have hN₁ : SpinLpLe μ p R ((4*A+4*D)*(1+2*B)*g^2) :=
    hN.1.mono (by ring_nf; exact le_rfl)
  have hN₂ : SpinLpLe μ p
      (fun z => (w*normalization ‖v z‖-1) • v z-R z • e z) ((4*A+4*D)*D*g^3) :=
    hN.2.mono (by ring_nf; exact le_rfl)
  refine ⟨hN₁, ?_⟩
  have hF' : SpinLpLe μ p
      (fun z => (degreeOneIso n).symm (F z)-normalization ‖v z‖ • v z) (A*g^3) := by
    have h := moment_isometry (degreeOneIso n).symm hF
    convert h using 1
    funext z
    rw [map_sub]
    congr 1
    apply (degreeOneIso n).injective
    rw [LinearIsometryEquiv.apply_symm_apply,selected_one_eq]
    rfl
  have hW' := (hF'.smul w).mono (mul_le_mul_of_nonneg_right hw₀
    (show 0 ≤ A*g^3 by positivity))
  have hU : StronglyMeasurable U := by
    have h := Finset.stronglyMeasurable_sum Finset.univ (fun y _ =>
      ((measurable_subtype_coe.comp ((measurable_pi_apply y).comp hq)).stronglyMeasurable
        (β := Amb n)).const_smul (∑' x : {x : Lattice // T.proj x = y}, row x.1))
    convert h using 1
    funext z
    simp [U,Finset.sum_apply,Pi.smul_apply]
  have htail' : SpinLpLe μ p (v-U) (2*B*g^3) := SpinLpLe.uniform (hv.sub hU) (fun z => by
    rw [Pi.sub_apply,norm_sub_rev]
    exact (folded_row_tail T o' rfl row ha hrow (fun y => (q z y : Amb n))
      (fun _ => by simp)).trans (by nlinarith))
  have hs := (hW'.add hp hN₂ (by positivity) (by positivity)).add hp htail'
    (by positivity) (by positivity)
  have heq : (fun z => w • (degreeOneIso n).symm (F z)-U z-R z • e z) =
      w • (fun z => (degreeOneIso n).symm (F z)-normalization ‖v z‖ • v z) +
      (fun z => (w*normalization ‖v z‖-1) • v z-R z • e z) + (v-U) := by
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_sub,smul_smul,sub_smul,one_smul]
    abel
  rw [heq]
  exact hs.mono (by ring_nf; exact le_rfl)

end

end SigmaModel.SpinMeanLinear
