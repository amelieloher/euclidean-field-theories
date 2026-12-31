module

public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Spin.Inverse.Measurable
public import SigmaModel.Proofs.Spin.Output.Readout
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Spin.Contraction.Density
import SigmaModel.Proofs.Spin.Prediction.Tail
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Joint measurability of the transferred inverse

SpinDivergenceTransfer, L3358–L3364 and L3317. The parameter of the Gaussian
is the output configuration, and the input differentiation keeps it fixed.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.SpinDivergence

theorem chart_readout_joint_continuous {X : Type} [Fintype X] {n : ℕ}
    {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1) :
    Continuous (fun p : Sph n × (X × Fin n → ℝ) => spinChartReadAmbient p.1 g σ p.2) := by
  apply continuous_pi
  intro x
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  let v := fun p : Sph n × (X × Fin n → ℝ) =>
    Bg.spinProj p.1 (WithLp.toLp 2 fun j => p.2 (x,j))
  have hv : Continuous v := by
    unfold v Bg.spinProj
    fun_prop
  let c := fun p => Bg.descendingCutoff 1 2 (‖v p‖ / σ ^ 20) • v p
  have hc : Continuous c := by
    obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 0
    exact (((h 1 2 (by norm_num)).1.continuous.comp
      (hv.norm.div_const _)).smul hv)
  have he (p : Sph n × (X × Fin n → ℝ)) :
      (spinChartReadAmbient p.1 g σ p.2 x : Amb n) =
        Real.sqrt (1 - ‖g • c p‖ ^ 2) • (p.1 : Amb n) + g • c p := by
    rw [spinChartReadAmbient, (SpinOutput.chart_point_graph p.1 hg hσ hsmall).1]
    rfl
  change Continuous (fun p : Sph n × (X × Fin n → ℝ) =>
    (spinChartReadAmbient p.1 g σ p.2 x : Amb n))
  simp_rw [he]
  exact ((continuous_const.sub ((hc.const_smul g).norm.pow 2)).sqrt.smul
    (continuous_subtype_val.comp continuous_fst)).add (hc.const_smul g)

/-- The clipped projection is continuous jointly in its pole and argument. -/
theorem chart_clip_joint_continuous {X : Type} [Fintype X] {n : ℕ} (σ : ℝ) (x : X) :
    Continuous (fun p : Sph n × (X × Fin n → ℝ) =>
      (spinChartClip σ (spinChartProject p.1 p.2 x) : Amb n)) := by
  let v := fun p : Sph n × (X × Fin n → ℝ) =>
    Bg.spinProj p.1 (WithLp.toLp 2 fun j => p.2 (x,j))
  have hv : Continuous v := by unfold v Bg.spinProj; fun_prop
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 0
  exact ((h 1 2 (by norm_num)).1.continuous.comp (hv.norm.div_const _)).smul hv

private theorem chart_area_joint_continuous {X : Type} [Fintype X] {n : ℕ}
    {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1) :
    Continuous (fun p : Sph n × (X × Fin n → ℝ) =>
      (∑ x, Real.log (1 - g ^ 2 * ‖spinChartClip σ (spinChartProject p.1 p.2 x)‖ ^ 2)) / 2) := by
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  have hc := chart_clip_joint_continuous (n := n) σ x
  apply Continuous.log (continuous_const.sub (continuous_const.mul (hc.norm.pow 2)))
  intro p
  have hs := (SpinOutput.clip_properties p.1 hσ).2.1 (spinChartProject p.1 p.2 x)
  have h := (mul_le_mul_of_nonneg_left hs hg).trans_lt hsmall
  change 1 - g ^ 2 * ‖spinChartClip σ (spinChartProject p.1 p.2 x)‖ ^ 2 ≠ 0
  rw [← mul_pow]
  nlinarith [mul_nonneg hg (norm_nonneg (spinChartClip σ (spinChartProject p.1 p.2 x)))]

private theorem chart_quadratic_continuous {I : Type} {P : Type*} [Fintype I] [TopologicalSpace P]
    (H : Matrix I I ℝ) (m z : P → I → ℝ) (hm : Continuous m) (hz : Continuous z) :
    Continuous (fun p => spinChartQuadratic H (m p) (z p)) := by
  have hm' (i : I) := (continuous_apply i).comp hm
  have hz' (i : I) := (continuous_apply i).comp hz
  unfold spinChartQuadratic
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hz' i).mul continuous_const).mul (hz' j)).div_const _ |>.sub
      (continuous_finsetSum _ fun i _ => (hz' i).mul (hm' i))

/-- The clipped potential is continuous in the pole and all coordinates,
provided the underlying spin action and observation cost are continuous. -/
theorem chart_potential_continuous {X P : Type} [Fintype X] [TopologicalSpace P] {n : ℕ}
    {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1)
    (e : P → Sph n) (he : Continuous e)
    (W : P → Config X n → ℝ) (hW : Continuous (Function.uncurry W))
    (H : Matrix (X × Fin n) (X × Fin n) ℝ) (m : P → X × Fin n → ℝ)
    (hm : Continuous m) :
    Continuous (fun p : P × (X × Fin n → ℝ) =>
      spinChartPotentialAmbient (e p.1) g σ (W p.1) (fun _ => 0) H (m p.1) p.2) := by
  let read := fun p : P × (X × Fin n → ℝ) => spinChartReadAmbient (e p.1) g σ p.2
  have hpair : Continuous (fun p : P × (X × Fin n → ℝ) => (e p.1, p.2)) :=
    (he.comp continuous_fst).prodMk continuous_snd
  have hread₀ := chart_readout_joint_continuous (X := X) (n := n) hg hσ hsmall
  have hread : Continuous read := by
    simpa only [read, Function.comp_def] using hread₀.comp hpair
  have harea : Continuous (fun p : P × (X × Fin n → ℝ) =>
      (∑ x : X, Real.log (1 - g ^ 2 *
        ‖spinChartClip σ (spinChartProject (e p.1) p.2 x)‖ ^ 2)) / 2) := by
    simpa only [Function.comp_def] using
      (chart_area_joint_continuous (X := X) (n := n) hg hσ hsmall).comp hpair
  let clip := fun p : P × (X × Fin n → ℝ) => fun i : X × Fin n =>
    (spinChartClip σ (spinChartProject (e p.1) p.2 i.1) : Amb n) i.2
  have hclip : Continuous clip := by
    apply continuous_pi
    intro i
    change Continuous (fun p : P × (X × Fin n → ℝ) =>
      EuclideanSpace.proj i.2 (spinChartClip σ (spinChartProject (e p.1) p.2 i.1) : Amb n))
    simpa only [Function.comp_def] using
      (EuclideanSpace.proj i.2).continuous.comp
        ((chart_clip_joint_continuous (n := n) σ i.1).comp hpair)
  have hcost : Continuous (fun p : P × (X × Fin n → ℝ) => W p.1 (read p)) :=
    hW.comp (continuous_fst.prodMk hread)
  have hquad : Continuous (fun p : P × (X × Fin n → ℝ) =>
      spinChartQuadratic H (m p.1) (clip p)) :=
    chart_quadratic_continuous H _ _ (hm.comp continuous_fst) hclip
  change Continuous (fun p : P × (X × Fin n → ℝ) =>
    W p.1 (read p) + 0 +
      (∑ x : X, Real.log (1 - g ^ 2 *
        ‖spinChartClip σ (spinChartProject (e p.1) p.2 x)‖ ^ 2)) / 2 -
      spinChartQuadratic H (m p.1) (clip p))
  exact ((hcost.add continuous_const).add harea).sub hquad

theorem auxiliary_coords_continuous {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (y : (spinAux L r).Grp 1) :
    Continuous (fun V => D.coords V y) := by
  unfold SpinAuxiliary.coords SpinAuxiliary.pole Bg.spinProj
  fun_prop

theorem auxiliary_mean_continuous {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n) :
    Continuous D.mean := by
  apply continuous_pi
  intro i
  unfold SpinAuxiliary.mean
  apply continuous_finsetSum
  intro y _
  exact continuous_const.mul ((EuclideanSpace.proj i.2).continuous.comp
    (auxiliary_coords_continuous D y))

theorem auxiliary_potential_continuous {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (g : StepGrid)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (hact : Continuous D.action)
    (hcost : Continuous (fun p : Config ((spinAux L r).Grp 1) n ×
      Config ((spinAux L r).Grp 0) n =>
      -Real.log ((spinAux L r).locTransition (fun _ => g) (fun _ => D.b) 0 p.2 p.1))) :
    Continuous (Function.uncurry (D.potential g)) := by
  let X := spinAux L r
  let W := fun (V : Config (X.Grp 1) n) (q : Config (X.Grp 0) n) =>
    D.action q - Real.log (X.locTransition (fun _ => g) (fun _ => D.b) 0 q V)
  have hW : Continuous (Function.uncurry W) := (hact.comp continuous_snd).add hcost
  let m := fun (V : Config (X.Grp 1) n) (i : X.Grp 0 × Fin n) =>
    ∑ y, D.ops.avg y i.1 * D.coords V y i.2
  have hm : Continuous m := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro y _
    exact continuous_const.mul ((EuclideanSpace.proj i.2).continuous.comp
      (auxiliary_coords_continuous D y))
  have hp := chart_potential_continuous (X := X.Grp 0) hg hσ hsmall
    (SpinAuxiliary.pole (L := L) (r := r)) (continuous_apply 0) W hW
    (spinCovCoords n (D.ops.gram (X.per 0).step D.c₀)) m hm
  change Continuous (fun p : Config (X.Grp 1) n × (X.Grp 0 × Fin n → ℝ) =>
    D.potential g p.1 p.2)
  simpa only [SpinAuxiliary.potential, spinChartPotentialAmbient,
    W, m, add_zero, sub_eq_add_neg] using hp

/-- The tilted integral is jointly measurable even when its mean varies
measurably with the parameter. -/
theorem chart_predict_measurable {I Ω : Type} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] (P : Matrix I I ℝ) (m : Ω → I → ℝ)
    (W f : Ω → (I → ℝ) → ℝ) (hm : Measurable m)
    (hW : Measurable (Function.uncurry W)) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun v => spinChartPredict P (m v) (W v) (f v)) := by
  let μ := Bg.gaussianCoords (0 : I → ℝ) P
  let t : Ω × (I → ℝ) → Ω × (I → ℝ) := fun p => (p.1, m p.1 + p.2)
  have ht : Measurable t := measurable_fst.prodMk ((hm.comp measurable_fst).add measurable_snd)
  have hρ := (hW.comp ht).neg.exp
  have hnum := (hρ.mul (hf.comp ht)).stronglyMeasurable.integral_prod_right' (ν := μ)
  have hden := hρ.stronglyMeasurable.integral_prod_right' (ν := μ)
  have he (v : Ω) := SpinContraction.translated_chart_predict P (m v) (W v) (f v)
    (hW.comp (measurable_const.prodMk measurable_id))
    ((hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable)
  simp_rw [he]
  exact hden.measurable.inv.mul hnum.measurable

theorem auxiliary_predict_measurable {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (g : StepGrid)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (hW : Continuous (Function.uncurry (D.potential g)))
    (F : Config ((spinAux L r).Grp 0) n → ℝ) (hF : Measurable F) :
    Measurable (D.predict g F) := by
  let X := spinAux L r
  have hpair : Continuous (fun p : Config (X.Grp 1) n × (X.Grp 0 × Fin n → ℝ) =>
      (SpinAuxiliary.pole p.1, p.2)) :=
    ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
  have hr : Continuous (fun p : Config (X.Grp 1) n × (X.Grp 0 × Fin n → ℝ) =>
      spinChartReadAmbient (SpinAuxiliary.pole p.1) (spinNoise D.b) D.σ p.2) := by
    simpa only [Function.comp_def] using
      (chart_readout_joint_continuous (X := X.Grp 0) hg hσ hsmall).comp hpair
  exact chart_predict_measurable (spinCovCoords n D.ops.cov) D.mean (D.potential g)
    (fun V z => F (spinChartReadAmbient (SpinAuxiliary.pole V) (spinNoise D.b) D.σ z))
    (auxiliary_mean_continuous D).measurable hW.measurable (hF.comp hr.measurable)

theorem auxiliary_inverse_measurable {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (g : StepGrid) (J : ℕ)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (hW : Continuous (Function.uncurry (D.potential g)))
    (F : Config ((spinAux L r).Grp 0) n → ℝ) (hF : Measurable F) :
    Measurable (fun p : Config ((spinAux L r).Grp 1) n ×
      (((spinAux L r).Grp 0 × Fin n) → ℝ) =>
      fun j => spinInverse (spinCovCoords n D.ops.cov) (D.mean p.1) (D.potential g p.1)
        (fun z => F (spinChartReadAmbient (SpinAuxiliary.pole p.1) (spinNoise D.b) D.σ z))
        J p.2 j) := by
  let X := spinAux L r
  have hpair : Continuous (fun p : Config (X.Grp 1) n × (X.Grp 0 × Fin n → ℝ) =>
      (SpinAuxiliary.pole p.1, p.2)) :=
    ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
  have hr : Continuous (fun p : Config (X.Grp 1) n × (X.Grp 0 × Fin n → ℝ) =>
      spinChartReadAmbient (SpinAuxiliary.pole p.1) (spinNoise D.b) D.σ p.2) := by
    simpa only [Function.comp_def] using
      (chart_readout_joint_continuous (X := X.Grp 0) hg hσ hsmall).comp hpair
  apply SpinInverseMeasurable.proof (spinCovCoords n D.ops.cov) D.mean (D.potential g)
    (fun V z => F (spinChartReadAmbient (SpinAuxiliary.pole V) (spinNoise D.b) D.σ z)) J
    (auxiliary_mean_continuous D).measurable (hF.comp hr.measurable)
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_fderiv_apply_const_with_param ℝ hW (Pi.single j 1)

/-- The joint derivative of the readout acts on a measurable chart velocity. -/
theorem chart_velocity_measurable {X Ω : Type} [Fintype X] [MeasurableSpace Ω] {n : ℕ}
    {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1)
    (e : Ω → Sph n) (z v : Ω → X × Fin n → ℝ)
    (he : Measurable e) (hz : Measurable z) (hv : Measurable v) (x : X) :
    Measurable (fun p => fderiv ℝ (fun w => (spinChartReadAmbient (e p) g σ w x : Amb n))
      (z p) (v p)) := by
  let R := fun (e : Sph n) (z : X × Fin n → ℝ) => (spinChartReadAmbient e g σ z x : Amb n)
  have hr : Continuous (Function.uncurry R) :=
    continuous_subtype_val.comp ((continuous_apply x).comp
      (chart_readout_joint_continuous hg hσ hsmall))
  have hD := (measurable_fderiv_with_param ℝ hr).comp (he.prodMk hz)
  have hEval : Continuous (fun p : ((X × Fin n → ℝ) →L[ℝ] Amb n) ×
      (X × Fin n → ℝ) => p.1 p.2) := by fun_prop
  exact hEval.measurable.comp (hD.prodMk hv)

theorem transferred_field_measurable {L r n : ℕ} [NeZero L]
    {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (D : SpinAuxiliary L r n) (g : StepGrid) (T : Periods G) (T' : Periods G')
    (o : Lattice) (S' : Finset Lattice) (b' : ℝ) (J : ℕ)
    (F : Config ((spinAux L r).Grp 0) n → ℝ) (hF : Measurable F)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (hW : Continuous (Function.uncurry (D.potential g))) :
    StronglyMeasurable (fun p : Config G n × Config G' n =>
      spinTransferredField D g T T' o S' b' F J p.1 p.2) := by
  classical
  let X := spinAux L r
  let Ω := Config G n × Config G' n
  let V : Ω → Config (X.Grp 1) n := fun p => SpinAuxiliary.pullOutput T' (g.index o) p.2
  let e : Ω → Sph n := fun p => SpinAuxiliary.pole (V p)
  let label := fun y : X.Grp 0 => T.proj (SpinAuxiliary.inputLift g (g.index o) y)
  let q₀ : Ω → Config (X.Grp 0) n := fun p y => p.1 (label y)
  let z : Ω → X.Grp 0 × Fin n → ℝ :=
    fun p i => ((spinNoise D.b)⁻¹ • Bg.spinProj (e p) (q₀ p i.1) : Amb n) i.2
  have hV : Measurable V := measurable_pi_iff.mpr fun y =>
    (measurable_pi_apply _).comp measurable_snd
  have he : Measurable e := (measurable_pi_apply _).comp hV
  have hq₀ (y : X.Grp 0) : Measurable (fun p => q₀ p y) :=
    (measurable_pi_apply _).comp measurable_fst
  have hz : Measurable z := by
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun p => EuclideanSpace.proj j.2
      ((spinNoise D.b)⁻¹ • Bg.spinProj (e p) (q₀ p j.1)))
    unfold Bg.spinProj
    fun_prop
  let u : Ω → X.Grp 0 × Fin n → ℝ := fun p j =>
    spinInverse (spinCovCoords n D.ops.cov) (D.mean (V p)) (D.potential g (V p))
      (fun w => F (spinChartReadAmbient (e p) (spinNoise D.b) D.σ w)) J (z p) j
  have hu : Measurable u := by
    simpa only [u, e, Function.comp_def] using
      (auxiliary_inverse_measurable D g J hg hσ hsmall hW F hF).comp (hV.prodMk hz)
  let χ := fun p : Ω => ∏ y : X.Grp 0, Bg.descendingCutoff 1 2
    (‖(WithLp.toLp 2 fun j : Fin n => z p (y,j) : Amb n)‖ / D.σ ^ 16)
  have hχ : Measurable χ := by
    obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 0
    apply Finset.measurable_prod
    intro y _
    refine (h 1 2 (by norm_num)).1.continuous.measurable.comp ?_
    have hzy : Measurable (fun p => (WithLp.toLp 2 fun j : Fin n => z p (y,j) : Amb n)) :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun j => (measurable_pi_apply (y,j)).comp hz)
    exact hzy.norm.div_const _
  let good : Set Ω := {p | spinGood b' 3 (spinRestrict T' S' p.2) ∧
    ∀ y, 0 < inner ℝ (e p : Amb n) (q₀ p y : Amb n)}
  have hgood : MeasurableSet good := by
    have heq : good = {p : Ω | spinGood b' 3 (spinRestrict T' S' p.2)} ∩
        ⋂ y : X.Grp 0, {p : Ω | 0 < inner ℝ (e p : Amb n) (q₀ p y : Amb n)} := by
      ext p
      simp [good]
    rw [heq]
    have hrestrict : Measurable (fun p : Ω => spinRestrict T' S' p.2) :=
      measurable_pi_iff.mpr fun y => (measurable_pi_apply (T'.proj y.1)).comp measurable_snd
    have hi (y : X.Grp 0) : Measurable (fun p : Ω =>
        inner ℝ (e p : Amb n) (q₀ p y : Amb n)) := by fun_prop
    exact (SpinPredictionBounds.spinGood_measurable b' 3 |>.preimage hrestrict).inter
      (MeasurableSet.iInter fun y => measurableSet_lt measurable_const (hi y))
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro x
  change Measurable (fun p : Ω => if p ∈ good then χ p •
    ∑ y ∈ Finset.univ.filter (fun y => label y = x),
      fderiv ℝ (fun w => (spinChartReadAmbient (e p) (spinNoise D.b) D.σ w y : Amb n))
        (z p) (u p) else 0)
  exact Measurable.ite hgood (hχ.smul (Finset.measurable_sum _ fun y _ =>
    chart_velocity_measurable hg hσ hsmall e z u he hz hu y)) measurable_const

end SigmaModel.SpinDivergence
