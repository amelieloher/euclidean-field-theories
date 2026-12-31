module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier
import SigmaModel.Proofs.Obs.EdgeLift.Forms
import SigmaModel.Proofs.Obs.Fold.TorusLaplacian

/-! Scalar Fourier comparison for the free precision in `LiftChart` (L3872–L3875). -/

public section

open scoped Matrix

namespace SigmaModel.LiftChartBounds

variable {G : Type} [AddCommGroup G]

theorem fold_conv_displacement (T : Periods G) (κ : Lattice → ℝ) (x y : G) :
    foldKernel T.lift T.proj (convKer κ) x y =
      ∑' z : {z : Lattice // T.proj z = y - x}, κ z := by
  let e : {z : Lattice // T.proj z = y} ≃ {z : Lattice // T.proj z = y - x} :=
    { toFun := fun z => ⟨z.val - T.lift x, by simp [z.property, T.proj_lift]⟩
      invFun := fun z => ⟨z.val + T.lift x, by simp [z.property, T.proj_lift]⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
  exact e.tsum_eq (fun z => κ z)

theorem fold_conv_symmetric (T : Periods G) {κ : Lattice → ℝ}
    (he : ∀ z, κ (-z) = κ z) (x y : G) :
    foldKernel T.lift T.proj (convKer κ) x y =
      foldKernel T.lift T.proj (convKer κ) y x := by
  rw [fold_conv_displacement, fold_conv_displacement]
  let e : {z : Lattice // T.proj z = x - y} ≃ {z : Lattice // T.proj z = y - x} :=
    { toFun := fun z => ⟨-z.val, by simp [z.property]⟩
      invFun := fun z => ⟨-z.val, by simp [z.property]⟩
      left_inv := fun z => Subtype.ext (neg_neg _)
      right_inv := fun z => Subtype.ext (neg_neg _) }
  rw [← e.tsum_eq]
  exact tsum_congr fun z => he z

private theorem fold_conv_eigen [Fintype G] (T : Periods G) (κ : Lattice → ℝ)
    (hs : Summable fun z => |κ z|) (he : ∀ z, κ (-z) = κ z)
    (χ : AddChar G ℂ) (p : Fin 2 → ℝ)
    (hp : ∀ z, χ (T.proj z) = Bg.latticeWave (ObsEdgeLift.realMomentum p) z) :
    (Matrix.of (fun x y => (foldKernel T.lift T.proj (convKer κ) x y : ℂ))) *ᵥ
      (χ : G → ℂ) = (formSymbol κ p : ℂ) • (χ : G → ℂ) := by
  have hn : Summable (fun z => ‖(κ z : ℂ)‖) := by simpa using hs
  have hw := (Bg.QuotientFourierMultiplier.proof Lattice G T.proj
    (fun z => (κ z : ℂ)) χ hn).2.2
  funext x
  simp_rw [hp] at hw
  rw [show (∑' z, (κ z : ℂ) * Bg.latticeWave (ObsEdgeLift.realMomentum p) z) =
    (formSymbol κ p : ℂ) from ObsEdgeLift.waveSymbol_real he hs p] at hw
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hw]
  apply Finset.sum_congr rfl
  intro y _
  rw [fold_conv_displacement, Complex.ofReal_tsum]

private theorem char_dot [Fintype G] (χ ψ : AddChar G ℂ) :
    star (χ : G → ℂ) ⬝ᵥ (ψ : G → ℂ) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  have h := AddChar.wInner_cWeight_eq_boole χ ψ
  have he : RCLike.wInner (𝕜 := ℂ) RCLike.cWeight (χ : G → ℂ) (ψ : G → ℂ) =
      (Fintype.card G : ℂ)⁻¹ * (star (χ : G → ℂ) ⬝ᵥ (ψ : G → ℂ)) := by
    rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
    simp [RCLike.inner_apply, dotProduct, mul_comm]
  rw [he] at h
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_eq_div, div_eq_iff hc] at h
  simpa only [ite_mul, one_mul, zero_mul] using h

private theorem char_quad_nonneg [Fintype G] (M : Matrix G G ℂ) (lam : AddChar G ℂ → ℝ)
    (hm : ∀ χ : AddChar G ℂ, M *ᵥ (χ : G → ℂ) = (lam χ : ℂ) • (χ : G → ℂ))
    (hlam : ∀ χ, 0 ≤ lam χ) (v : G → ℂ) : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  classical
  let B := AddChar.complexBasis G
  let a (χ : AddChar G ℂ) := B.repr v χ
  have hv : (∑ χ : AddChar G ℂ, a χ • (χ : G → ℂ)) = v := by
    simpa only [a, B, AddChar.complexBasis_apply] using B.sum_repr v
  rw [← hv]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hm, smul_smul, star_sum, star_smul,
    sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, char_dot]
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun χ _ => ?_
  rw [show a χ * (lam χ : ℂ) * (star (a χ) * (Fintype.card G : ℂ)) =
      (a χ * star (a χ)) * (lam χ : ℂ) * (Fintype.card G : ℂ) by ring,
    Complex.star_def, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero]
  exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hlam χ)) (Nat.cast_nonneg _)

private theorem fold_conv_compare [Fintype G] (T : Periods G)
    {κ ψ : Lattice → ℝ} (hκ : Summable fun z => |κ z|) (hψ : Summable fun z => |ψ z|)
    (heκ : ∀ z, κ (-z) = κ z) (heψ : ∀ z, ψ (-z) = ψ z) {c : ℝ}
    (hl : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → c * formSymbol ψ p ≤ formSymbol κ p)
    (v : G → ℝ) :
    c * (v ⬝ᵥ (Matrix.of (foldKernel T.lift T.proj (convKer ψ)) *ᵥ v)) ≤
      v ⬝ᵥ (Matrix.of (foldKernel T.lift T.proj (convKer κ)) *ᵥ v) := by
  classical
  have hex (χ : AddChar G ℂ) := Bg.QuotientMomentum.proof G T.proj χ
  let p (χ : AddChar G ℂ) := (hex χ).choose
  let K : Matrix G G ℂ := Matrix.of fun x y => (foldKernel T.lift T.proj (convKer κ) x y : ℂ)
  let J : Matrix G G ℂ := Matrix.of fun x y => (foldKernel T.lift T.proj (convKer ψ) x y : ℂ)
  let lam (χ : AddChar G ℂ) := formSymbol κ (p χ) - c * formSymbol ψ (p χ)
  have hm (χ : AddChar G ℂ) : (K - (c : ℂ) • J) *ᵥ (χ : G → ℂ) =
      (lam χ : ℂ) • (χ : G → ℂ) := by
    have hp := (hex χ).choose_spec.2
    have h1 := fold_conv_eigen T κ hκ heκ χ (p χ) hp
    have h2 := fold_conv_eigen T ψ hψ heψ χ (p χ) hp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, h1, h2, smul_smul, ← sub_smul]
    simp only [lam, Complex.ofReal_sub, Complex.ofReal_mul]
  have hlam (χ : AddChar G ℂ) : 0 ≤ lam χ := by
    apply sub_nonneg.mpr (hl (p χ) fun i => abs_le.mpr ?_)
    exact ⟨((hex χ).choose_spec.1 i).1.le, ((hex χ).choose_spec.1 i).2⟩
  let vC (x : G) := (v x : ℂ)
  have hquad (a : Lattice → ℝ) :
      (star vC ⬝ᵥ (Matrix.of (fun x y => (foldKernel T.lift T.proj (convKer a) x y : ℂ)) *ᵥ
        vC)) = (↑(v ⬝ᵥ (Matrix.of (foldKernel T.lift T.proj (convKer a)) *ᵥ v)) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, vC,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  have hh := char_quad_nonneg (K - (c : ℂ) • J) lam hm hlam vC
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul] at hh
  change 0 ≤ (star vC ⬝ᵥ (K *ᵥ vC) - (c : ℂ) * (star vC ⬝ᵥ (J *ᵥ vC))).re at hh
  dsimp only [K, J] at hh
  rw [hquad, hquad, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hh
  exact sub_nonneg.mp hh

theorem fold_conv_ge_laplace [Fintype G] (T : Periods G) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (v : G → ℝ) :
    F.lower * (v ⬝ᵥ (Matrix.of (foldKernel T.lift T.proj (convKer laplaceForm)) *ᵥ v)) ≤
      v ⬝ᵥ (Matrix.of (foldKernel T.lift T.proj (convKer κ)) *ᵥ v) := by
  obtain ⟨F₀, h₀⟩ := LaplaceForm.proof.1
  exact fold_conv_compare T
    (ObsEdgeLift.weighted_summable F.rate_pos.le (by simpa [FormDistLe] using hκ.decay))
    (ObsEdgeLift.weighted_summable F₀.rate_pos.le (by simpa [FormDistLe] using h₀.decay))
    (ObsEdgeLift.form_even hκ) (ObsEdgeLift.form_even h₀)
    (fun p hp => by rw [LaplaceForm.proof.2]; exact (hκ.elliptic p hp).1) v

end SigmaModel.LiftChartBounds
