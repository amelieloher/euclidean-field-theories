module

public import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Analytic.LatticePermutation

/-!
# Signed permutation invariance of the finite-volume symbol

The constrained variational principle from (e.varA) is invariant under
relabelling the field. Reversing a lattice edge conjugates its phase and
preserves the link norm by translation.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem sqNorm_phase_link_neg (mass g p : ℝ) (y : TorusSite L)
    (F : TorusField L → ℂ) :
    sqNorm (torusGibbs L mass g) (fun φ => F φ -
      Complex.exp (Complex.I * ((-p : ℝ) : ℂ)) * torusShift L (-y) F φ) =
    sqNorm (torusGibbs L mass g) (fun φ => F φ -
      Complex.exp (Complex.I * (p : ℂ)) * torusShift L y F φ) := by
  let μ := torusGibbs L mass g
  let E := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) (Equiv.addRight y).symm
  have he (φ : TorusField L) : E φ = fun x => φ (x + y) := by
    ext x
    simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      Equiv.symm_symm, cast_eq]
    rfl
  have hμ : MeasurePreserving E μ μ := by
    rw [funext he]
    exact measurePreserving_torusGibbs_shift mass g y
  let a := Complex.exp (Complex.I * (p : ℂ))
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖a⁻¹‖ₑ = 1 := by
    simp only [a, ← Complex.exp_neg, enorm_eq_nnnorm]
    have hn' : ‖Complex.exp (-(Complex.I * (p : ℂ)))‖ = 1 := by
      rw [← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
    have hh : ‖Complex.exp (-(Complex.I * (p : ℂ)))‖₊ = 1 :=
      NNReal.eq hn'
    rw [hh, ENNReal.coe_one]
  have hu (φ : TorusField L) : torusShift L (-y) F (E φ) = F φ := by
    unfold torusShift
    rw [he]
    congr 1
    funext x
    simp [add_assoc]
  unfold sqNorm
  rw [← hμ.lintegral_comp_emb E.measurableEmbedding]
  congr 1
  funext φ
  dsimp only
  rw [hu, he, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
  change ‖torusShift L y F φ - a⁻¹ * F φ‖ₑ ^ 2 = _
  have h : torusShift L y F φ - a⁻¹ * F φ =
      -(a⁻¹ * (F φ - a * torusShift L y F φ)) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, neg_sub]
  rw [h, enorm_neg, enorm_mul, hn, one_mul]

private theorem hpFormDomain_relabel (mass g : ℝ) (e : TorusSite L ≃+ TorusSite L)
    (hμ : MeasurePreserving (fun (φ : TorusField L) x => φ (e.symm x))
      (torusGibbs L mass g) (torusGibbs L mass g))
    {F : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : HpFormDomain L (torusGibbs L mass g) F G) :
    HpFormDomain L (torusGibbs L mass g) (fun φ => F (fun i => φ (e.symm i)))
      (fun φ x => G (fun i => φ (e.symm i)) (e x)) := by
  refine ⟨isWeakGrad_comp_fieldPerm e.toEquiv hμ h.1, ?_⟩
  have hh := h.2.comp_measurePreserving hμ
  simpa only [Function.comp_def, map_zero] using hh

private theorem sqNorm_link_relabel (mass g : ℝ)
    (e : TorusSite L ≃+ TorusSite L) (E : TorusField L ≃ᵐ TorusField L)
    (hE : ∀ φ, E φ = fun x => φ (e.symm x))
    (hμ : MeasurePreserving E (torusGibbs L mass g) (torusGibbs L mass g))
    (F : TorusField L → ℂ) (y v : TorusSite L) (p : ℝ) (b : Bool)
    (hunit : e y = if b then -v else v) :
    sqNorm (torusGibbs L mass g) (fun φ => F (E φ) -
      Complex.exp (Complex.I * (↑(if b then -p else p) : ℂ)) *
        torusShift L y (F ∘ E) φ) =
    sqNorm (torusGibbs L mass g) (fun φ => F φ - Complex.exp (Complex.I * (p : ℂ)) * torusShift L v F φ) := by
  have hshift (φ : TorusField L) :
      E (fun x => φ (x + y)) = fun x => (E φ) (x + e y) := by
    funext x
    simp only [hE, map_add, AddEquiv.symm_apply_apply]
  let a := Complex.exp (Complex.I * (↑(if b then -p else p) : ℂ))
  let H := fun φ => F φ - a * torusShift L (e y) F φ
  have hlink (φ : TorusField L) : F (E φ) - a * torusShift L y (F ∘ E) φ = H (E φ) := by
    simp only [H, torusShift, Function.comp_apply, hshift]
  change sqNorm _ (fun φ => F (E φ) - a * torusShift L y (F ∘ E) φ) = _
  simp only [hlink]
  calc
    _ = sqNorm (torusGibbs L mass g) H :=
      hμ.lintegral_comp_emb E.measurableEmbedding (fun φ => ‖H φ‖ₑ ^ 2)
    _ = _ := by
      dsimp only [H, a]
      rw [hunit]
      cases b
      · rfl
      · exact sqNorm_phase_link_neg mass g p v F

private theorem hpForm_relabel (mass g : ℝ) (p : Fin 4 → ℝ)
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool)
    (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ) :
    let e : TorusSite L ≃+ TorusSite L := analyticSitePerm σ b
    let E := fun (φ : TorusField L) x => φ (e.symm x)
    let μ := torusGibbs L mass g
    hpForm L μ mass g (fun k => if b k then -p (σ k) else p (σ k))
      (F ∘ E) (fun φ x => G (E φ) (e x)) = hpForm L μ mass g p F G := by
  dsimp only
  let e : TorusSite L ≃+ TorusSite L := analyticSitePerm σ b
  let E := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) e.toEquiv
  let μ := torusGibbs L mass g
  have hE (φ : TorusField L) : E φ = fun x => φ (e.symm x) := by
    ext x
    simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    rfl
  have hμ : MeasurePreserving E μ μ := by
    rw [funext hE]
    exact measurePreserving_torusGibbs_sitePerm mass g σ b
  change hpForm L μ mass g _ (F ∘ fun (φ : TorusField L) x => φ (e.symm x))
    (fun φ x => G ((fun (ψ : TorusField L) i => ψ (e.symm i)) φ) (e x)) = _
  rw [← funext hE]
  unfold hpForm
  simp only [Function.comp_apply]
  have hg : sqNormField μ (fun φ x => G (E φ) (e x)) = sqNormField μ G := by
    unfold sqNormField
    have hh := hμ.lintegral_comp_emb E.measurableEmbedding
      (fun φ : TorusField L => ∑ x : TorusSite L, ‖G φ x‖ₑ ^ 2)
    rw [← hh]
    congr 1
    funext φ
    exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
  have hv : (∫ φ, (mass + 3 * g * φ 0 ^ 2) * ‖F (E φ)‖ ^ 2 ∂μ) =
      ∫ φ, (mass + 3 * g * φ 0 ^ 2) * ‖F φ‖ ^ 2 ∂μ := by
    have hh := hμ.integral_comp E.measurableEmbedding
      (fun φ : TorusField L => (mass + 3 * g * φ 0 ^ 2) * ‖F φ‖ ^ 2)
    have hzero (φ : TorusField L) : E φ 0 = φ 0 := by
      rw [hE]
      exact congrArg φ e.symm.map_zero
    simpa only [hzero] using hh
  rw [hg, hv]
  congr 1
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  exact congrArg ENNReal.toReal (sqNorm_link_relabel mass g e E hE hμ F
    (unitSite k) (unitSite (σ k)) (p (σ k)) (b k) (analyticSitePerm_unit σ b k))

private theorem relabel_mean_sqNorm (mass g : ℝ) (e : TorusSite L ≃+ TorusSite L)
    (hμ : MeasurePreserving (fun (φ : TorusField L) x => φ (e.symm x))
      (torusGibbs L mass g) (torusGibbs L mass g))
    (F : TorusField L → ℂ) :
    let μ := torusGibbs L mass g
    let F' := fun φ => F (fun x => φ (e.symm x))
    meanC μ F' = meanC μ F ∧ sqNorm μ F' = sqNorm μ F := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) e.toEquiv
  have hE (φ : TorusField L) : E φ = fun x => φ (e.symm x) := by
    ext x
    simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    rfl
  have h : MeasurePreserving E (torusGibbs L mass g) (torusGibbs L mass g) :=
    (funext hE).symm ▸ hμ
  exact ⟨by simpa only [meanC, hE] using h.integral_comp E.measurableEmbedding F,
    by simpa only [sqNorm, hE] using
      h.lintegral_comp_emb E.measurableEmbedding (fun φ => ‖F φ‖ₑ ^ 2)⟩

private theorem sitePerm_symm_preserving (mass g : ℝ)
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) :
    MeasurePreserving (fun (φ : TorusField L) x => φ (analyticSitePerm σ b x))
      (torusGibbs L mass g) (torusGibbs L mass g) := by
  let e : TorusSite L ≃+ TorusSite L := analyticSitePerm σ b
  let E := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) e.toEquiv
  have hE (φ : TorusField L) : E φ = fun x => φ (e.symm x) := by
    ext x
    simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    rfl
  have hEs (φ : TorusField L) : E.symm φ = fun x => φ (e x) := by
    apply E.injective
    rw [E.apply_symm_apply, hE]
    funext x
    exact (congrArg φ (e.apply_symm_apply x)).symm
  rw [← funext hEs]
  exact MeasurePreserving.symm E ((funext hE).symm ▸
    measurePreserving_torusGibbs_sitePerm mass g σ b)

/-- A signed permutation takes the variational value at `p` to the same
value at the permuted momentum. -/
theorem hpEnergyScalar_signedPerm_of_isLeast (mass g : ℝ)
    [IsProbabilityMeasure (torusGibbs L mass g)] (hg : 0 ≤ g) {R : ℝ} (hR : 0 < R)
    (p : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool)
    (hform : ∀ q F G, HpFormDomain L (torusGibbs L mass g) F G →
      0 ≤ hpForm L (torusGibbs L mass g) mass g q F G)
    {m : ℝ}
    (hm : IsLeast {v : ℝ | ∃ F G, HpFormDomain L (torusGibbs L mass g) F G ∧
        meanC (torusGibbs L mass g) F = 1 ∧
        v = hpForm L (torusGibbs L mass g) mass g p F G +
          (R ^ 2)⁻¹ * (sqNorm (torusGibbs L mass g) F).toReal} m) :
    hpEnergyScalar L mass g R (fun k => (↑(if b k then -p (σ k) else p (σ k)) : ℂ)) =
      hpEnergyScalar L mass g R (fun k => (p k : ℂ)) := by
  let μ := torusGibbs L mass g
  let e : TorusSite L ≃+ TorusSite L := analyticSitePerm σ b
  let q := fun k => if b k then -p (σ k) else p (σ k)
  let E : TorusField L → TorusField L := fun φ x => φ (e.symm x)
  let E' : TorusField L → TorusField L := fun φ x => φ (e x)
  have he (φ : TorusField L) : E' (E φ) = φ := by
    ext x
    simp [E', E]
  have hp : MeasurePreserving E μ μ := measurePreserving_torusGibbs_sitePerm mass g σ b
  have hp' : MeasurePreserving E' μ μ := sitePerm_symm_preserving mass g σ b
  let vals (z : Fin 4 → ℝ) : Set ℝ :=
    {v | ∃ F G, HpFormDomain L μ F G ∧ meanC μ F = 1 ∧
      v = hpForm L μ mass g z F G + (R ^ 2)⁻¹ * (sqNorm μ F).toReal}
  have hvals : vals q = vals p := by
    ext v
    constructor
    · rintro ⟨F, G, hd, hmean, hv⟩
      let F' := F ∘ E'
      let G' := fun φ x => G (E' φ) (e.symm x)
      have hd' : HpFormDomain L μ F' G' := hpFormDomain_relabel mass g e.symm hp' hd
      rcases relabel_mean_sqNorm mass g e.symm hp' F with ⟨hmean', hn'⟩
      have h := hpForm_relabel mass g p σ b F' G'
      change hpForm L μ mass g q (F' ∘ E) (fun φ x => G' (E φ) (e x)) = _ at h
      have hF : F' ∘ E = F := funext fun φ => congrArg F (he φ)
      have hG : (fun φ x => G' (E φ) (e x)) = G := by
        funext φ x
        dsimp only [G']
        rw [he, e.symm_apply_apply]
      rw [hF, hG] at h
      exact ⟨F', G', hd', hmean'.trans hmean, by
        rw [show sqNorm μ F' = sqNorm μ F from hn', ← h]
        exact hv⟩
    · rintro ⟨F, G, hd, hmean, hv⟩
      rcases relabel_mean_sqNorm mass g e hp F with ⟨hmean', hn'⟩
      refine ⟨F ∘ E, fun φ x => G (E φ) (e x), hpFormDomain_relabel mass g e hp hd,
        hmean'.trans hmean, ?_⟩
      change v = hpForm L μ mass g q (F ∘ E) (fun φ x => G (E φ) (e x)) +
        (R ^ 2)⁻¹ * (sqNorm μ (F ∘ E)).toReal
      rw [show sqNorm μ (F ∘ E) = sqNorm μ F from hn', hpForm_relabel mass g p σ b F G]
      exact hv
  have hm' : IsLeast (vals q) m := hvals.symm ▸ hm
  exact (hpEnergyScalar_eq_inv_of_isLeast mass g hg hR q hform hm').trans
    (hpEnergyScalar_eq_inv_of_isLeast mass g hg hR p hform hm).symm

end Phi44.Proofs
