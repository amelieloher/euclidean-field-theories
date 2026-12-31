module

public import SigmaModel.Proofs.Grad.CompactLift.Unique

/-!
Uniqueness of the first Witten equation in the form `EuclidSolves`, for a smooth potential
with an integrable weight: two solutions with opposite sources are opposite almost everywhere.

The target of this part is `GradCompactLift.Stmt` (Paper 2). Its response `u` solves the
equation with the source `-∇(∂W)`, the conditional coupling with `+∇(∂W)`.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {b : ℝ} {W : EuclidCoords ι d → ℝ}

omit [DecidableEq ι] in
theorem euclidLaw_integral (hρ : Integrable (weight b W)) (hW : Continuous W)
    (g : EuclidCoords ι d → ℝ) :
    ∫ z, g z ∂(euclidLaw b W) =
      (euclidPartition b W)⁻¹ * ∫ z, weight b W z * g z := by
  have hw : Continuous (weight b W) := Real.continuous_exp.comp (continuous_const.mul hW)
  have hZ : 0 < euclidPartition b W := integral_exp_pos hρ
  have hd : (fun z => ENNReal.ofReal (Real.exp (-b * W z))) =
      fun z => ENNReal.ofReal (weight b W z) := rfl
  unfold euclidLaw
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), smul_eq_mul, hd,
    integral_withDensity_eq_integral_toReal_smul₀
      (f := fun z => ENNReal.ofReal (weight b W z))
      (ENNReal.measurable_ofReal.comp hw.measurable).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ weight b W z from (Real.exp_pos _).le), smul_eq_mul]

omit [DecidableEq ι] in
/-- A square integrable function of the Gibbs law: the weighted square is integrable and the
function is locally square integrable. -/
theorem memLp_euclidLaw_local (hρ : Integrable (weight b W)) (hW : Continuous W)
    {g : EuclidCoords ι d → ℝ} (hg : MemLp g 2 (euclidLaw b W)) :
    Integrable (fun z => weight b W z * g z ^ 2) ∧
      ∀ χ : EuclidCoords ι d → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun z => χ z * g z) 2 volume := by
  have hw : Continuous (weight b W) := Real.continuous_exp.comp (continuous_const.mul hW)
  have hw0 (z : EuclidCoords ι d) : 0 < weight b W z := Real.exp_pos _
  have hZ : 0 < euclidPartition b W := integral_exp_pos hρ
  set c : ℝ≥0∞ := ENNReal.ofReal (euclidPartition b W)⁻¹ with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ)).ne'
  have hct : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  set ν : Measure (EuclidCoords ι d) :=
    volume.withDensity fun z => ENNReal.ofReal (weight b W z) with hν
  have hμ : euclidLaw b W = c • ν := rfl
  have hgν : MemLp g 2 ν := by
    rw [hμ] at hg
    have h1 := hg.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.mpr hc0)
    rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul] at h1
  have hm : Measurable fun z => ENNReal.ofReal (weight b W z) :=
    ENNReal.measurable_ofReal.comp hw.measurable
  have hac : (volume : Measure (EuclidCoords ι d)) ≪ ν :=
    withDensity_absolutelyContinuous' hm.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hgm : AEStronglyMeasurable g volume := hgν.aestronglyMeasurable.mono_ac hac
  have hi : Integrable (fun z => weight b W z * g z ^ 2) := by
    have h1 := hgν.integrable_sq
    rw [hν, integrable_withDensity_iff hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw0 z).le, mul_comm]
  refine ⟨hi, fun χ hχ hχc => ?_⟩
  rw [memLp_two_iff_integrable_sq (hχ.aestronglyMeasurable.fun_mul hgm)]
  have hq : Continuous fun z => χ z ^ 2 / weight b W z :=
    (hχ.pow 2).div hw fun z => (hw0 z).ne'
  have hqc : HasCompactSupport fun z => χ z ^ 2 / weight b W z :=
    hχc.mono fun z hz h => hz (by simp [h])
  obtain ⟨M, hM⟩ := hq.bounded_above_of_compact_support hqc
  refine (hi.bdd_mul hq.aestronglyMeasurable (Eventually.of_forall hM)).congr
    (Eventually.of_forall fun z => ?_)
  dsimp only
  have := (hw0 z).ne'
  field_simp

omit [DecidableEq ι] in
private theorem polynomialJets_of_compact {f : EuclidCoords ι d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Bg.HasPolynomialJets f := by
  refine ⟨hf, fun r => ?_⟩
  obtain ⟨M, hM⟩ := (hf.continuous_iteratedFDeriv (m := r)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv r)
  refine ⟨|M|, 0, abs_nonneg _, fun z => ?_⟩
  rw [pow_zero, mul_one]
  exact (hM z).trans (le_abs_self _)

private theorem sum_index {κ : Type*} [Fintype κ] [DecidableEq κ] (F : (Fin 1 → κ) → ℝ) :
    ∑ A, F A = ∑ c, F (fun _ => c) :=
  ((Equiv.funUnique (Fin 1) κ).symm.sum_comp F).symm

private theorem mass_one (u : EuclidTensor ι d 1) (z : EuclidCoords ι d)
    (c : EuclidCoord ι d) : euclidMass W z u (fun _ => c) =
      ∑ e, Bg.coordDeriv e (Bg.coordDeriv c W) z * u (fun _ => e) := by
  unfold euclidMass
  rw [Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : Function.update (fun _ : Fin 1 => c) 0 e = fun _ => e := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  rw [h]
  rfl

/-- Two solutions of the first Witten equation with opposite sources are opposite. -/
theorem euclidSolves_neg_unique (hb : 0 < b) (hW : ContDiff ℝ ∞ W)
    (hρ : Integrable (weight b W)) {f u u' : EuclidCoords ι d → EuclidTensor ι d 1}
    {du du' : EuclidCoords ι d → EuclidIndex ι d 1 → EuclidCoord ι d → ℝ}
    (h : EuclidSolves (j := 1) b W f u du)
    (h' : EuclidSolves (j := 1) b W (fun z A => -f z A) u' du') :
    ∀ᵐ z, ∀ A, u' z A = -u z A := by
  have hWc := hW.continuous
  have hw : ContDiff ℝ ∞ (weight b W) := (contDiff_const.mul hW).exp
  have hw0 (z : EuclidCoords ι d) : weight b W z ≠ 0 := (Real.exp_pos _).ne'
  have hZ : (euclidPartition b W)⁻¹ ≠ 0 := inv_ne_zero (integral_exp_pos hρ).ne'
  obtain ⟨⟨hu, hdu, hweak⟩, -, heq⟩ := h
  obtain ⟨⟨hu', hdu', hweak'⟩, -, heq'⟩ := h'
  set δ : EuclidCoord ι d → EuclidCoords ι d → ℝ := fun c z =>
    u z (fun _ => c) + u' z (fun _ => c) with hδ
  set D : EuclidCoord ι d → EuclidCoord ι d → EuclidCoords ι d → ℝ := fun c a z =>
    du z (fun _ => c) a + du' z (fun _ => c) a with hD
  have loc {g : EuclidCoords ι d → ℝ} (hg : MemLp g 2 (euclidLaw b W)) :
      ∀ χ : EuclidCoords ι d → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun z => χ z * g z) 2 volume :=
    (memLp_euclidLaw_local hρ hWc hg).2
  have int {g χ : EuclidCoords ι d → ℝ} (hg : MemLp g 2 (euclidLaw b W))
      (hχ : Continuous χ) (hχc : HasCompactSupport χ) : Integrable (fun z => χ z * g z) := by
    obtain ⟨M, -, hcut⟩ := exists_cutoff (ι := ι) (d := d)
    obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : EuclidCoords ι d)
    obtain ⟨θ, hθ, hθc, -, hθ1, -⟩ := hcut (|R| + 1) (by positivity)
    have h1 := (loc hg θ hθ.continuous hθc).integrable_mul
      (hχ.memLp_of_hasCompactSupport hχc (p := 2))
    refine h1.congr (Eventually.of_forall fun z => ?_)
    rw [Pi.mul_apply]
    by_cases hz : z ∈ tsupport χ
    · have h2 : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
      have h3 : θ z = 1 :=
        (hθ1 z (lt_of_le_of_lt (h2.trans (le_abs_self R)) (by linarith))).self_of_nhds
      rw [h3, one_mul, mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hdW (a : EuclidCoord ι d) : ContDiff ℝ ∞ (Bg.coordDeriv a W) :=
    contDiff_coordDeriv hW a
  have hsol : HomSol b W δ D := by
    refine ⟨hb, hW, fun c χ hχ hχc => ?_, fun c a χ hχ hχc => ?_, fun c a ψ hψ hψc => ?_,
      fun v hv hvc => ?_⟩
    · exact ((loc (hu fun _ => c) χ hχ hχc).add (loc (hu' fun _ => c) χ hχ hχc)).ae_eq
        (Eventually.of_forall fun z => by simp only [hδ, Pi.add_apply, mul_add])
    · exact ((loc (hdu (fun _ => c) a) χ hχ hχc).add (loc (hdu' (fun _ => c) a) χ hχ hχc)).ae_eq
        (Eventually.of_forall fun z => by simp only [hD, Pi.add_apply, mul_add])
    · set φ : EuclidCoords ι d → ℝ := fun z => ψ z * Real.exp (b * W z) with hφ
      have hφs : ContDiff ℝ ∞ φ := hψ.mul (contDiff_const.mul hW).exp
      have htest : EuclidCoreTest φ := ⟨hφs, hψc.mul_right⟩
      have hwφ (z : EuclidCoords ι d) : weight b W z * φ z = ψ z := by
        have h1 : Real.exp (-b * W z) * Real.exp (b * W z) = 1 := by
          rw [← Real.exp_add]
          simp
        unfold weight
        rw [hφ]
        linear_combination ψ z * h1
      have hder (z : EuclidCoords ι d) :
          weight b W z * (b * euclidGrad W z a * φ z - Bg.coordDeriv a φ z) =
            -Bg.coordDeriv a ψ z := by
        have h1 : DifferentiableAt ℝ (fun z => Real.exp (b * W z)) z :=
          (((hW.differentiable (by simp) z).const_mul b)).exp
        have h2 : Bg.coordDeriv a (fun z => Real.exp (b * W z)) z =
            Real.exp (b * W z) * (b * Bg.coordDeriv a W z) := by
          unfold Bg.coordDeriv
          rw [(((hW.differentiable (by simp) z).hasFDerivAt.const_mul b).exp).fderiv]
          simp only [smul_apply, smul_eq_mul]
        have h3 : Real.exp (-b * W z) * Real.exp (b * W z) = 1 := by
          rw [← Real.exp_add]
          simp
        rw [hφ, coordDeriv_mul (hψ.differentiable (by simp) z) h1, h2]
        unfold weight euclidGrad
        linear_combination -(Bg.coordDeriv a ψ z) * h3
      have one {w : EuclidCoords ι d → ℝ} {dw : EuclidCoords ι d → ℝ}
          (e : ∫ z, dw z * φ z ∂(euclidLaw b W) =
            ∫ z, w z * (b * euclidGrad W z a * φ z - Bg.coordDeriv a φ z) ∂(euclidLaw b W)) :
          ∫ z, dw z * ψ z = -∫ z, w z * Bg.coordDeriv a ψ z := by
        rw [euclidLaw_integral hρ hWc, euclidLaw_integral hρ hWc] at e
        have e' := mul_left_cancel₀ hZ e
        rw [← integral_neg]
        refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
          (e'.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)))
        · rw [← hwφ z]
          ring
        · dsimp only
          rw [← mul_neg, ← hder z]
          ring
      have e1 := one (hweak (fun _ => c) a φ htest)
      have e2 := one (hweak' (fun _ => c) a φ htest)
      have i1 {g : EuclidCoords ι d → ℝ} (hg : MemLp g 2 (euclidLaw b W))
          {χ : EuclidCoords ι d → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
          Integrable (fun z => g z * χ z) :=
        (int hg hχ hχc).congr (Eventually.of_forall fun z => mul_comm _ _)
      have hdψ := (contDiff_coordDeriv hψ a).continuous
      have hdψc := hasCompactSupport_coordDeriv hψc a
      simp only [hD, hδ, add_mul]
      rw [integral_add (i1 (hdu (fun _ => c) a) hψ.continuous hψc)
          (i1 (hdu' (fun _ => c) a) hψ.continuous hψc),
        integral_add (i1 (hu fun _ => c) hdψ hdψc) (i1 (hu' fun _ => c) hdψ hdψc), e1, e2,
        neg_add]
    · set V : EuclidCoords ι d → EuclidTensor ι d 1 := fun z A => v (A 0) z with hV
      have hVj (A : EuclidIndex ι d 1) : Bg.HasPolynomialJets (fun z => V z A) :=
        polynomialJets_of_compact (hv (A 0)) (hvc (A 0))
      set L : (EuclidCoords ι d → EuclidTensor ι d 1) →
          (EuclidCoords ι d → EuclidIndex ι d 1 → EuclidCoord ι d → ℝ) →
          EuclidCoords ι d → ℝ := fun u du z =>
        b⁻¹ * (∑ c, ∑ a, du z (fun _ => c) a * Bg.coordDeriv a (v c) z) +
          ∑ c, ∑ a, Bg.coordDeriv a (Bg.coordDeriv c W) z * u z (fun _ => a) * v c z with hL
      have hLe (u : EuclidCoords ι d → EuclidTensor ι d 1)
          (du : EuclidCoords ι d → EuclidIndex ι d 1 → EuclidCoord ι d → ℝ)
          (z : EuclidCoords ι d) :
          b⁻¹ * (∑ A, ∑ c, du z A c * Bg.coordDeriv c (fun t => V t A) z) +
            ∑ A, euclidMass W z (u z) A * V z A = L u du z := by
        simp only [hL]
        rw [sum_index, sum_index]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mass_one, Finset.sum_mul]
      have hLi (u : EuclidCoords ι d → EuclidTensor ι d 1)
          (du : EuclidCoords ι d → EuclidIndex ι d 1 → EuclidCoord ι d → ℝ)
          (hu : ∀ A, MemLp (fun z => u z A) 2 (euclidLaw b W))
          (hdu : ∀ A c, MemLp (fun z => du z A c) 2 (euclidLaw b W)) :
          Integrable (fun z => weight b W z * L u du z) := by
        have i1 (c a : EuclidCoord ι d) : Integrable (fun z =>
            (weight b W z * Bg.coordDeriv a (v c) z) * du z (fun _ => c) a) :=
          int (hdu _ a) (hw.continuous.mul (contDiff_coordDeriv (hv c) a).continuous)
            (hasCompactSupport_coordDeriv (hvc c) a).mul_left
        have i2 (c a : EuclidCoord ι d) : Integrable (fun z =>
            (weight b W z * Bg.coordDeriv a (Bg.coordDeriv c W) z * v c z) *
              u z (fun _ => a)) :=
          int (hu _) ((hw.continuous.mul (contDiff_coordDeriv (hdW c) a).continuous).mul
            (hv c).continuous) (hvc c).mul_left
        have s1 : Integrable (fun z => ∑ c, ∑ a,
            (weight b W z * Bg.coordDeriv a (v c) z) * du z (fun _ => c) a) :=
          integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => i1 c a
        have s2 : Integrable (fun z => ∑ c, ∑ a,
            (weight b W z * Bg.coordDeriv a (Bg.coordDeriv c W) z * v c z) *
              u z (fun _ => a)) :=
          integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => i2 c a
        refine ((s1.const_mul b⁻¹).add s2).congr (Eventually.of_forall fun z => ?_)
        simp only [hL, Pi.add_apply, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
        · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      have e1 := heq V hVj
      have e2 := heq' V hVj
      simp only [hLe] at e1 e2
      simp only [neg_mul, Finset.sum_neg_distrib, integral_neg] at e2
      rw [euclidLaw_integral hρ hWc] at e1 e2
      have e3 : (euclidPartition b W)⁻¹ * (∫ z, weight b W z * L u du z) +
          (euclidPartition b W)⁻¹ * (∫ z, weight b W z * L u' du' z) = 0 := by
        rw [e1, e2, add_neg_cancel]
      rw [← mul_add, mul_eq_zero, or_iff_right hZ,
        ← integral_add (hLi u du hu hdu) (hLi u' du' hu' hdu')] at e3
      rw [← e3]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hL, hD, hδ, add_mul, mul_add, Finset.sum_add_distrib]
      ring
  have hint (c : EuclidCoord ι d) : Integrable (fun z => weight b W z * δ c z ^ 2) :=
    (memLp_euclidLaw_local hρ hWc ((hu (fun _ => c)).add (hu' (fun _ => c)))).1
  filter_upwards [hsol.ae_zero hρ hint] with z hz A
  have hA : A = fun _ => A 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hA]
  have := hz (A 0)
  simp only [hδ] at this
  linarith

end SigmaModel.GradCompactLift
