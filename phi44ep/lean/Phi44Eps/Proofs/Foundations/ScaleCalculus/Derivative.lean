module

public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Means

/-!
# The derivative of a mean along the scales

Background for `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881). With `f_t = W_t/Z_t` one has `𝔼[Ψ(f_t(h_t))] = Z_R(h)⁻¹ ∫ (Z_t Ψ(f_t))(h + B_t w)`, where `B_t` is the root of
`D_{t,R}`. `Compose.lean` gives the derivative for `t < R`, where the root is differentiable: it is `-½ (α d_t/t) 𝔼[Ψ''(f_t(h_t)) |K_t^{1/2} ∂f_t(h_t)|²]`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology ContDiff

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

/-- The derivative of `𝔼[Ψ(f_t(h_t))]` for `t < R`. -/
theorem hasDerivAt_functional {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {g : ℝ≥0∞} (hg : 0 < g) (lam : ℝ) {R : ℝ≥0∞} (h : TorusField N) {s r r' : ℝ} (hs : 0 < s)
    (hr : s < r) (hR : ENNReal.ofReal r' ≤ R) {F : TorusField N × TorusField N → ℝ} (hF : Good F) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hp : ∃ (C : ℝ) (p : ℕ), ∀ x, |deriv (deriv Ψ) x| ≤ C * (1 + |x|) ^ p) {t : ℝ} (ht : t ∈ Ioo r r') :
    HasDerivAt (fun t => ∫ k, Ψ (scaleMean N ε g lam s F t k) ∂torusObsLaw N ε g lam t R h)
      (-(1 / 2 * (rate ε t * ∫ k, deriv (deriv Ψ) (scaleMean N ε g lam s F t k) * scaleGradientSq N ε g lam s F t k ∂torusObsLaw N ε g lam t R h))) t := by
  have hr0 := hs.trans hr
  have hrr : r ≤ r' := (ht.1.trans ht.2).le
  obtain ⟨W₁, W₂, Z₁, Z₂, c, hW, hZ, hc, hcZ⟩ := exists_setup (lam := lam) hε hε1 hg hs hr hrr hF
  obtain ⟨⟨cf, sf⟩, cq, sq⟩ := scale_data (lam := lam) hε hε1 hg hs hr hrr hF
  obtain ⟨c2, -, ⟨C₀, p₀, p0⟩⟩ := growth_data hΨ hp
  obtain ⟨C₂, p₂, p2⟩ := hp
  have h0 := (continuousOn_obsMean (lam := lam) hε hε1 hg hr0 hrr hR h (v := fun t k => Ψ (scaleMean N ε g lam s F t k)) (hΨ.continuous.comp_continuousOn cf) (sf.poly p0)).1
  have h2 := (continuousOn_obsMean (lam := lam) hε hε1 hg hr0 hrr hR h (v := fun t k => deriv (deriv Ψ) (scaleMean N ε g lam s F t k) * scaleGradientSq N ε g lam s F t k)
    ((c2.comp_continuousOn cf).mul cq) ((sf.poly p2).mul sq)).1
  have hK (t : ℝ) (ht : t ∈ Icc r r') : denom N ε g lam (r / 2) t = denom N ε g lam s t := funext fun k => by
    rw [denom_eq hε hε1 hg (by positivity) (by linarith [ht.1]), denom_eq hε hε1 hg hs (hr.le.trans ht.1)]
  have e (t : ℝ) (ht : t ∈ Icc r r') := scaleMean_eq (N := N) (lam := lam) hε hε1 hg hs (hr.le.trans ht.1) hF
  -- an interval away from `R`
  obtain ⟨m, hm1, hm2⟩ := exists_between ht.2
  obtain ⟨l1, l2, l3, l4⟩ := lowerRoot (N := N) hε hε1 R
  have hsub : Icc r m ⊆ {t | 0 < t ∧ ENNReal.ofReal t < R} := fun t ht =>
    ⟨hr0.trans_le ht.1, ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans_le (ht.1.trans (ht.2.trans hm2.le)))).2 (ht.2.trans_lt hm2)).trans_le hR⟩
  obtain ⟨M, hM⟩ := matBdd_of_continuousOn isCompact_Icc fun x y => (l1 x y).mono fun t (ht : t ∈ Icc r m) => (hsub ht).1
  obtain ⟨M', hM'⟩ := matBdd_of_continuousOn isCompact_Icc fun x y => (l3 x y).mono hsub
  have hJ : Ioo r m ⊆ Icc r r' := fun t ht => ⟨ht.1.le, (ht.2.trans hm2).le⟩
  have hD := hasDerivAt_ratio (continuousOn_rateMatrix ε fun t ht => hr0.trans_le ht.1) isCompact_Icc hW hZ hc hcZ hΨ ⟨C₂, p₂, p2⟩ isOpen_Ioo hJ
    (fun t ht => l2 t (hsub (Ioo_subset_Icc_self ht)).1 (hsub (Ioo_subset_Icc_self ht)).2) (hM.mono Ioo_subset_Icc_self) (hM'.mono Ioo_subset_Icc_self)
    (fun t ht => Matrix.ext fun x y => by
      rw [l4 t (hsub (Ioo_subset_Icc_self ht)).1 (hsub (Ioo_subset_Icc_self ht)).2, Matrix.neg_apply, rateMatrix, neg_mul]) h (t := t) ⟨ht.1, hm1⟩
  have htK : t ∈ Icc r r' := ⟨ht.1.le, ht.2.le⟩
  refine ((hD.const_mul (tilt g (-lam) (cutMatrix N ε lam R) (fun _ => 1) h)⁻¹).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t ht
    rw [(h0 t ⟨ht.1.le, ht.2.le⟩).2, hK t ⟨ht.1.le, ht.2.le⟩, e t ⟨ht.1.le, ht.2.le⟩]
    simp only [mul_comm]
  · have hg1 (k : TorusField N) : flux (rateMatrix N ε) Ψ (numer N ε g lam s F) (denom N ε g lam s) W₁ Z₁ t k =
        rate ε t / 2 * (deriv (deriv Ψ) (scaleMean N ε g lam s F t k) * scaleGradientSq N ε g lam s F t k * denom N ε g lam s t k) := by
      have hd : HasFDerivAt (scaleMean N ε g lam s F t) (form fun x => ratio₁ (numer N ε g lam s F) (denom N ε g lam s) W₁ Z₁ x t k) k := by
        rw [e t htK]
        exact hasFDerivAt_ratio (hW.d₁ t htK k) (hZ.d₁ t htK k) (hc.trans_le (hcZ t htK k)).ne'
      have hs : ∑ x, ∑ y, rateMatrix N ε t x y * (ratio₁ (numer N ε g lam s F) (denom N ε g lam s) W₁ Z₁ x t k * ratio₁ (numer N ε g lam s F) (denom N ε g lam s) W₁ Z₁ y t k) =
          rate ε t / 2 * scaleGradientSq N ε g lam s F t k := by
        simp only [scaleGradientSq_eq hd, rateMatrix, Finset.mul_sum, mul_assoc]
      rw [flux, hs, e t htK]
      ring
    rw [(h2 t htK).2, hK t htK]
    simp only [hg1, integral_const_mul]
    ring

end Phi44Eps.Proofs.Scale
