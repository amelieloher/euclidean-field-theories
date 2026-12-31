module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.S1314.UniformField.Law
import Phi44Eps.Proofs.S5.CumulantSigns.Isolated
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.ThirdCumulant.GHS
import Mathlib.Analysis.Convex.Deriv

/-!
# The magnetisation as a function of the field and of the mass

Paper `paper/phi44eps.tex`, lines 4644, 4739 and 4813. In a finite ferromagnet let `m(h) = E_h[φ(x)]` in the uniform field `h`. It is zero at `h = 0`, and its derivative is
`∑_y G(h)(x,y)`, which does not increase in `h ≥ 0` by the inequality of Griffiths, Hurst and Sherman. So `m` is concave on `[0,∞)`, and `m(h)/h` does not increase. (The
paper reads this off from the formula of Lee and Yang for the mean over the volume.) The other claims are the monotonicity of the moments in `b`, `J` and `h`.

* `finiteMean_div_le`: `m(h')/h' ≤ m(h)/h` for `0 < h ≤ h'`;
* `finiteMean_unit_pos`: one spin has a positive mean in a field `h > 0`;
* `uniformFieldMonotone`: the target. The magnetisation is at least the mean of the isolated spin.
-/

public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace UniformField

section Finite

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

private theorem spinMoment_one {Y : Type*} (μ : Measure (Y → ℝ)) (x : Y) : spinMoment μ univ (fun _ : Fin 1 => x) = fieldMean μ x := by
  simp [spinMoment, fieldMean]

private theorem finiteMean_zero (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (x : X) : fieldMean (ferroLaw g b J fun _ => 0) x = 0 := by
  have h := Sources.ferroLaw_map_neg hg b J fun _ => 0
  rw [show (-fun _ : X => (0 : ℝ)) = fun _ => 0 from neg_zero] at h
  have h1 : fieldMean (ferroLaw g b J fun _ => 0) x = ∫ φ, (-φ) x ∂ferroLaw g b J fun _ => 0 := by
    conv_lhs => rw [← h]
    exact integral_map measurable_neg.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
  have h2 : ∫ φ, (-φ) x ∂(ferroLaw g b J fun _ => 0) = -fieldMean (ferroLaw g b J fun _ => 0) x := by simp only [Pi.neg_apply, integral_neg, fieldMean]
  linarith

/-- The derivative of the mean in the uniform field is the row sum of the covariance matrix. -/
theorem hasDerivAt_finiteMean (hgb : IsFerroParam g b) (hJ : J.IsSymm) (x : X) (h : ℝ) :
    HasDerivAt (fun h : ℝ => fieldMean (ferroLaw g b J fun _ => h) x) (∑ y, fieldCov (ferroLaw g b J fun _ => h) x y) h := by
  have h1 := (fieldDerivatives X g b J (fun _ => h) (fun _ => 1) hgb hJ).2.1 x
  simp only [mul_one] at h1
  have h2 : HasDerivAt (fun s : ℝ => s - h) 1 h := (hasDerivAt_id h).sub_const h
  have h3 := h1.scomp_of_eq h h2 (sub_self h).symm
  rw [one_smul] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  congr 2
  funext y
  simp

private theorem finiteMean_mono (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (x : X) {h h' : ℝ} (hh : 0 ≤ h) (hhh : h ≤ h') :
    fieldMean (ferroLaw g b J fun _ => h) x ≤ fieldMean (ferroLaw g b J fun _ => h') x := by
  rw [← spinMoment_one, ← spinMoment_one]
  exact spinMoment_mono hgb hJ hJ (fun _ => hh) le_rfl (fun _ _ => le_rfl) (fun _ => hhh) _

private theorem finiteMean_concave (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (x : X) :
    ConcaveOn ℝ (Set.Ici 0) fun h : ℝ => fieldMean (ferroLaw g b J fun _ => h) x := by
  have hd := hasDerivAt_finiteMean hgb hJ.1 x
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (fun h _ => (hd h).continuousAt.continuousWithinAt)
    (fun h _ => (hd h).differentiableAt.differentiableWithinAt) fun h hh h' _ hle => ?_
  rw [interior_Ici] at hh
  rw [(hd h).deriv, (hd h').deriv]
  exact sum_le_sum fun y _ => (griffithsHurstSherman X g b J _ _ hgb hJ (fun _ => (Set.mem_Ioi.1 hh).le) fun _ => hle).2.2 x y

/-- The quotient of the mean by the field does not increase. -/
theorem finiteMean_div_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (x : X) {h h' : ℝ} (hh : 0 < h) (hhh : h ≤ h') :
    fieldMean (ferroLaw g b J fun _ => h') x / h' ≤ fieldMean (ferroLaw g b J fun _ => h) x / h := by
  have hh' := hh.trans_le hhh
  have h1 : 0 ≤ 1 - h / h' := sub_nonneg.2 ((div_le_one hh').2 hhh)
  have h2 : 0 ≤ h / h' := by positivity
  have hc := (finiteMean_concave hgb hJ x).2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hh'.le) h1 h2 (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hh'.ne', finiteMean_zero hgb.1] at hc
  rw [le_div_iff₀ hh]
  calc _ = h / h' * fieldMean (ferroLaw g b J fun _ => h') x := by ring
    _ ≤ _ := hc

/-- The second moment of an isolated spin is positive. -/
private theorem secondMoment_unit_pos (hgb : IsFerroParam g b) (a : ℝ) : 0 < ∫ φ : Unit → ℝ, φ () ^ 2 ∂ferroLaw g b (fun _ _ => a) 0 := by
  obtain ⟨hexp, htop, hfin, hpos⟩ := isolatedSpinFourthCumulant g b a hgb
  refine (integral_nonneg fun φ => sq_nonneg _).lt_of_ne fun h0 => ?_
  have hi : Integrable (fun φ : Unit → ℝ => φ () ^ 2) (ferroLaw g b (fun _ _ => a) 0) := by
    simpa using FreeInequalities.integrable_prod hexp (univ : Finset (Fin 2)) fun _ => ()
  have h1 : (fun φ : Unit → ℝ => φ () ^ 2) =ᵐ[ferroLaw g b (fun _ _ => a) 0] 0 := (integral_eq_zero_iff_of_nonneg (fun φ => sq_nonneg _) hi).1 h0.symm
  have h2 (Q : Finset (Fin 4)) (hQ : Q.Nonempty) : ∫ φ : Unit → ℝ, ∏ _i ∈ Q, φ () ∂ferroLaw g b (fun _ _ => a) 0 = 0 := by
    refine integral_eq_zero_of_ae (h1.mono fun φ hφ => ?_)
    have : φ () = 0 := pow_eq_zero_iff two_ne_zero |>.1 hφ
    obtain ⟨i, hi⟩ := hQ
    exact prod_eq_zero hi this
  refine hpos.ne' ?_
  unfold signedCumulant jointCumulant
  refine mul_eq_zero_of_right _ (sum_eq_zero fun π _ => mul_eq_zero_of_right _ ?_)
  obtain ⟨Q, hQ, -⟩ := π.exists_mem (mem_univ (0 : Fin 4))
  exact prod_eq_zero hQ (h2 Q (π.nonempty_of_mem_parts hQ))

/-- An isolated spin has a positive mean in a field `h > 0`. -/
theorem finiteMean_unit_pos (hgb : IsFerroParam g b) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < fieldMean (ferroLaw g b (fun _ _ : Unit => a) fun _ => h) () := by
  have hF : IsFerromagnetic (fun _ _ : Unit => a) := ⟨Matrix.IsSymm.ext fun _ _ => rfl, fun x y h => absurd (Subsingleton.elim x y) h⟩
  have hd := hasDerivAt_finiteMean hgb hF.1 () 0
  have hc : fieldCov (ferroLaw g b (fun _ _ : Unit => a) fun _ => 0) () () = ∫ φ : Unit → ℝ, φ () ^ 2 ∂ferroLaw g b (fun _ _ => a) 0 := by
    have hP := isProbabilityMeasure_ferroLaw hgb.1 b (fun _ _ : Unit => a) fun _ => 0
    have h2 := FieldCovariance.memLp_apply hgb.1 b (fun _ _ : Unit => a) (fun _ => 0) ()
    have h0 := finiteMean_zero hgb.1 b (fun _ _ : Unit => a) ()
    rw [fieldMean] at h0
    rw [fieldCov, covariance_eq_sub h2 h2, h0, zero_mul, sub_zero]
    exact integral_congr_ae (ae_of_all _ fun φ => (sq (φ ())).symm)
  simp only [univ_unique, sum_singleton, PUnit.default_eq_unit, hc] at hd
  -- the quotient is at least the mean at small fields
  have hslope := hd.tendsto_slope_zero_right
  simp only [zero_add, smul_eq_mul] at hslope
  obtain ⟨t, ht, ht0, hth⟩ := ((hslope.eventually (lt_mem_nhds (secondMoment_unit_pos hgb a))).and (Ioo_mem_nhdsGT hh)).exists
  have h3 := (pos_of_mul_pos_right ht (inv_pos.2 ht0).le).trans_eq (sub_eq_self.2 (finiteMean_zero hgb.1 b _ ()))
  exact h3.trans_le (finiteMean_mono hgb hF () ht0.le hth.le)

end Finite

/-! ### Finite sets of sites and the limit -/

section Lattice

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem fieldMean_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : ℝ) {Λ : Finset Site} (h0 : (0 : Site) ∈ Λ) :
    fieldMean (boxLaw g b J Λ fun _ => h) 0 = fieldMean (ferroLaw g b (kernelMatrix J Λ) fun _ => h) ⟨0, h0⟩ := by
  rw [fieldMean, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  simp only [extendZero, h0, dite_true, fieldMean, finiteLaw]

private theorem tendsto_fieldMean (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun Λ : Finset Site => fieldMean (boxLaw g b J Λ fun _ => h) 0) atTop (𝓝 (fieldMean (freeState g b J fun _ => h) 0)) := by
  simp only [← spinMoment_one]
  exact tendsto_spinMoment_field hgb hJ hh _ _

/-- The isolated spin at the origin has a positive mean. -/
private theorem fieldMean_single_pos (hgb : IsFerroParam g b) (J : Site → ℝ) {h : ℝ} (hh : 0 < h) :
    0 < fieldMean (boxLaw g b J {0} fun _ => h) 0 := by
  let e : Unit ≃ ({0} : Finset Site) := ⟨fun _ => ⟨0, mem_singleton_self 0⟩, fun _ => (), fun _ => rfl, fun y => Subtype.ext (mem_singleton.1 y.2).symm⟩
  have h1 := FreeInequalities.ferroLaw_map_equiv e g b (kernelMatrix J {0}) fun _ => h
  have h2 : (kernelMatrix J {0}).submatrix e e = fun _ _ : Unit => J 0 := by
    ext x y
    simp [kernelMatrix, e]
  have h3 := finiteMean_unit_pos hgb (J 0) hh
  have hm : Measurable fun (φ : ({0} : Finset Site) → ℝ) (y : Unit) => φ (e y) := Measurable.of_eval fun y => measurable_pi_apply (e y)
  have hm' : Measurable fun φ : Unit → ℝ => φ () := measurable_pi_apply ()
  rw [← h2, ← h1, fieldMean, integral_map hm.aemeasurable hm'.aestronglyMeasurable] at h3
  rw [fieldMean_boxLaw g b J h (mem_singleton_self 0)]
  exact h3

end Lattice

end UniformField

open UniformField

/-- **The magnetisation as a function of the field and of the mass** (lines 4644, 4739 and 4813). -/
theorem uniformFieldMonotone : Phi44Eps.UniformFieldMonotone.Stmt := by
  intro ε hε0 hε1 g lam hgb D hD h hh
  have hJ := Pressure.isInteractionKernel_of_isCutoff ⟨hε0, hε1⟩ lam hD
  have hlim {k : ℝ} (hk : 0 < k) := tendsto_fieldMean hgb hJ hk.le
  have h0 : ∀ᶠ Λ : Finset Site in atTop, (0 : Site) ∈ Λ := (eventually_ge_atTop {(0 : Site)}).mono fun _ h => h (mem_singleton_self _)
  refine ⟨(fieldMean_single_pos hgb (interactionKernel ε lam D) hh).trans_le (ge_of_tendsto (hlim hh) ?_), fun h' hle => ⟨?_, ?_⟩, fun lam' hle hgb' => ?_⟩
  · filter_upwards [eventually_ge_atTop {(0 : Site)}] with Λ hΛ
    have := FreeState.monotone_spinMoment_boxLaw hgb hJ (h := fun _ => h) (fun _ => hh.le) (fun _ : Fin 1 => (0 : Site)) hΛ
    simpa only [spinMoment_one] using this
  · refine le_of_tendsto_of_tendsto (hlim hh) (hlim (hh.trans_le hle)) (h0.mono fun Λ hΛ => ?_)
    simp only [fieldMean_boxLaw g _ _ _ hΛ]
    exact finiteMean_mono hgb (isFerromagnetic_kernelMatrix hJ Λ) _ hh.le hle
  · refine le_of_tendsto_of_tendsto ((hlim (hh.trans_le hle)).div_const _) ((hlim hh).div_const _) (h0.mono fun Λ hΛ => ?_)
    simp only [fieldMean_boxLaw g _ _ _ hΛ]
    exact finiteMean_div_le hgb (isFerromagnetic_kernelMatrix hJ Λ) _ hh hle
  · have hJ' := Pressure.isInteractionKernel_of_isCutoff ⟨hε0, hε1⟩ lam' hD
    refine le_of_tendsto_of_tendsto (tendsto_fieldMean hgb' hJ' hh.le) (hlim hh) (h0.mono fun Λ hΛ => ?_)
    simp only [fieldMean_boxLaw g _ _ _ hΛ, ← spinMoment_one]
    refine spinMoment_mono hgb' (isFerromagnetic_kernelMatrix hJ' Λ) (isFerromagnetic_kernelMatrix hJ Λ) (fun _ => hh.le) (neg_le_neg hle) (fun x y => ?_)
      (fun _ => le_rfl) _
    simp only [kernelMatrix, interactionKernel]
    split_ifs <;> linarith

end Phi44Eps.Proofs
