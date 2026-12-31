module

public import SigmaModel.Proofs.Mass.Cylinder.Density
public import SigmaModel.Proofs.Excess.HilbertSchmidt.CountHS

/-! Cylinder spectral gap, L6561–L6567 and L6578. -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

namespace SigmaModel

namespace MassCylinderProof

variable {n w : ℕ} {β : ℝ}

private theorem coefficient_zero_of_decay (D : CountSpectrum n β w) (i : D.Index)
    (f : Bg.OperatorL2 (productUnif (Fin w) n)) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hi : ρ < D.weight i)
    (hC : ∀ t : ℕ, 1 ≤ t → (⟪f, (D.normalized ^ t) f⟫_ℂ).re ≤ C * ρ ^ t) :
    ⟪D.basis i, f⟫_ℂ = 0 := by
  have hp : 0 < D.weight i := hρ.trans_lt hi
  have hratio : |ρ / D.weight i| < 1 := by
    rw [abs_of_nonneg (div_nonneg hρ hp.le)]
    exact (div_lt_one hp).2 hi
  have hlim : Tendsto (fun t : ℕ => C * (ρ / D.weight i) ^ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio)
  have hle (t : ℕ) (ht : 1 ≤ t) :
      ‖D.basis.repr f i‖ ^ 2 ≤ C * (ρ / D.weight i) ^ t := by
    have h := normalized_moment D t f
    have hterm : D.weight i ^ t * ‖D.basis.repr f i‖ ^ 2 ≤
        (⟪f, (D.normalized ^ t) f⟫_ℂ).re := by
      rw [← h.tsum_eq]
      exact h.summable.le_tsum i (fun j _ => mul_nonneg
        (pow_nonneg (weight_nonneg D j) _) (sq_nonneg _))
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hp _)]
    rw [mul_comm]
    exact hterm.trans (hC t ht)
  have hz : ‖D.basis.repr f i‖ ^ 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact hle t ht
  rw [← D.basis.repr_apply_apply]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (D.basis.repr f i)])

private theorem excited_orthogonal_ground (D : CountSpectrum n β w)
    {v : Bg.OperatorL2 (productUnif (Fin w) n)}
    (hv : D.operator v = (‖D.operator‖ : ℂ) • v) (i : D.Index) (hi : i ≠ D.top) :
    ⟪D.basis i, v⟫_ℂ = 0 := by
  have h := diagonal_repr D.basis D.operator D.eigenvalue (fun j => (D.isEigenbasis j).2) v i
  rw [hv, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
  have hne : (‖D.operator‖ : ℂ) - (D.eigenvalue i : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
    exact fun he => hi (D.top_simple i he.symm)
  have he : ((‖D.operator‖ : ℂ) - (D.eigenvalue i : ℂ)) * D.basis.repr v i = 0 := by
    rw [sub_mul, h, sub_self]
  rw [← D.basis.repr_apply_apply]
  exact (mul_eq_zero.mp he).resolve_left hne

private theorem gap_norm (D : CountSpectrum n β w) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hgap : ∀ i, i ≠ D.top → D.weight i ≤ ρ)
    (f : Bg.OperatorL2 (productUnif (Fin w) n)) (hf : ⟪D.basis D.top, f⟫_ℂ = 0) :
    ‖D.normalized f‖ ≤ ρ * ‖f‖ := by
  have hrepr (i : D.Index) :
      D.basis.repr (D.normalized f) i = (D.weight i : ℂ) * D.basis.repr f i := by
    simpa only [pow_one] using
      diagonal_repr D.basis (D.normalized ^ 1) _ (normalized_pow_basis D 1) f i
  calc
    ‖D.normalized f‖ = ‖D.basis.repr (D.normalized f)‖ := (D.basis.repr.norm_map _).symm
    _ ≤ ‖(ρ : ℂ) • D.basis.repr f‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      rw [hrepr, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ,
        Real.norm_of_nonneg (weight_nonneg D i)]
      by_cases hi : i = D.top
      · subst i
        rw [D.basis.repr_apply_apply, hf, norm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hgap i hi) (norm_nonneg _)
    _ = ρ * ‖f‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ, D.basis.repr.norm_map]

private theorem no_orthogonal_polynomial_mode [IsFiniteMeasure (productUnif (Fin w) n)]
    (D : CountSpectrum n β w)
    (ψ : C(Config (Fin w) n, ℝ)) (hψ : D.IsGroundState ψ) (i : D.Index) (hi : i ≠ D.top)
    (hzero : ∀ (P : MvPolynomial (Fin w × Fin n) ℝ)
      (f : Bg.OperatorL2 (productUnif (Fin w) n)),
      f =ᵐ[productUnif (Fin w) n] (fun q =>
        (((massRowPolynomial P q - ∫ v, massRowPolynomial P v * ψ v ^ 2
          ∂productUnif (Fin w) n) * ψ q : ℝ) : ℂ)) → ⟪D.basis i, f⟫_ℂ = 0) :
    False := by
  let μ := productUnif (Fin w) n
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (productUnif (Fin w) n))
  obtain ⟨hpos, v, hv, _, hAv⟩ := hψ
  have hvorth := excited_orthogonal_ground D hAv i hi
  let g (q : Config (Fin w) n) := star (D.basis i q) * (ψ q : ℂ)
  have hg : MemLp g 2 μ := by
    have hψtop : MemLp (fun q => (ψ q : ℂ)) ∞ μ :=
      (Complex.continuous_ofReal.comp ψ.continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (Lp.memLp (D.basis i)).star.mul hψtop
  have hpoly (P : MvPolynomial (Fin w × Fin n) ℝ) :
      ∫ q, (massRowPolynomial P q : ℂ) * g q ∂μ = 0 := by
    let U (q : Config (Fin w) n) : ℂ := (massRowPolynomial P q * ψ q : ℝ)
    have hU : MemLp U 2 μ :=
      (Complex.continuous_ofReal.comp ((continuous_massRowPolynomial P).mul
        ψ.continuous)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let u := hU.toLp U
    let m := ∫ q, massRowPolynomial P q * ψ q ^ 2 ∂μ
    let f := u - (m : ℂ) • v
    have hf : f =ᵐ[μ] (fun q => (((massRowPolynomial P q - m) * ψ q : ℝ) : ℂ)) := by
      filter_upwards [hU.coeFn_toLp, hv, Lp.coeFn_sub u ((m : ℂ) • v),
        Lp.coeFn_smul (m : ℂ) v] with q hq hν hsub hsmul
      change u q = U q at hq
      change f q = u q - ((m : ℂ) • v) q at hsub
      change ((m : ℂ) • v) q = (m : ℂ) * v q at hsmul
      rw [hsub, hq, hsmul, hν, sub_mul, Complex.ofReal_sub, Complex.ofReal_mul]
      simp only [U, Complex.ofReal_mul]
    have hfzero := hzero P f hf
    have huzero : ⟪D.basis i, u⟫_ℂ = 0 := by
      simpa only [f, inner_sub_right, inner_smul_right, hvorth, mul_zero, sub_zero] using hfzero
    rw [L2.inner_def] at huzero
    rw [← huzero]
    apply integral_congr_ae
    filter_upwards [hU.coeFn_toLp] with q hq
    change u q = U q at hq
    rw [hq, RCLike.inner_apply]
    change (massRowPolynomial P q : ℂ) * (star (D.basis i q) * (ψ q : ℂ)) =
      (U q) * star (D.basis i q)
    simp only [U, Complex.ofReal_mul]
    ring
  have hgz := ae_zero_of_complex_polynomial_integrals hg hpoly
  have hb : D.basis i = 0 := by
    apply Lp.ext
    filter_upwards [hgz, Lp.coeFn_zero ℂ 2 μ] with q hq hz
    change star (D.basis i q) * (ψ q : ℂ) = 0 at hq
    have hnψ : (ψ q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos q).ne'
    rw [hz]
    exact star_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right hnψ)
  have hn := D.basis.orthonormal.norm_eq_one i
  rw [hb, norm_zero] at hn
  exact zero_ne_one hn

end MassCylinderProof

open MassCylinderProof in
theorem MassCylinder.proof_of (hmom : MassCylinderMoments.Stmt) : MassCylinder.Stmt := by
  intro n hn
  obtain ⟨L₀, hL₀, h⟩ := hmom n hn
  refine ⟨L₀, hL₀, fun L hL hdy => ?_⟩
  obtain ⟨H₀, hH₀, h⟩ := h L hL hdy
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨j₀, A₀, c, β₀, hA, hc, hHβ, h⟩ := h H hH
  refine ⟨j₀, A₀, c, β₀, hA, hc, hHβ, fun β hβ => ?_⟩
  obtain ⟨hj, hm⟩ := h β hβ
  refine ⟨hj, fun a w ha hw hw₃ D => ?_⟩
  have hβpos : 0 < β := by linarith
  let := ExcessHilbertSchmidt.isProbabilityMeasure_rows (by omega : 0 < n) w
  obtain ⟨ψ, hψ, _⟩ := CountHS.proof n hn β hβpos w hw₃ D
  let ρ := Real.exp (-c / rBeta n β)
  have hρ : 0 ≤ ρ := (Real.exp_pos _).le
  have hgap (i : D.Index) (hi : i ≠ D.top) : D.weight i ≤ ρ := by
    by_contra! hbad
    refine no_orthogonal_polynomial_mode D ψ hψ i hi fun P f hf => ?_
    obtain ⟨C, _, hC⟩ := hm a w ha hw hw₃ D ψ hψ P f hf
    refine coefficient_zero_of_decay D i f (C := C) hρ hbad fun t ht => ?_
    have he : Real.exp (-(c * t / rBeta n β)) = ρ ^ t := by
      dsimp only [ρ]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [← he]
    exact (hC t ht).2
  exact ⟨hgap, gap_norm D hρ hgap⟩

end SigmaModel
