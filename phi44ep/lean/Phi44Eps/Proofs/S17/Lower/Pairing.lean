module

public import Phi44Eps.Proofs.S17.Lower.Gradient
public import Phi44Eps.Proofs.S17.TestVectors.Jensen
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# The pairing of the gradient with a function of `h_s`

Paper `paper/phi44eps.tex`, Step 2, lines 7006–7012. Given `h_ρ`, the observations `h_s` and `η` are independent (`lintegral_swap`). So for `u = u(h_s) ≥ 0` and `v(h_ρ) = E[K_s^{1/2} u(h_s) | h_ρ]` one has
`E[⟨u(h_s), 𝒢_s⟩] ≤ C E[⟨v(h_ρ), J_b⟩]` (`pairing_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {M : ObsModel} {J : JunctionConstants} {c₁ Rmax R s ρ κ : ℝ} {C : Consts} {h b : M.Fld} {u : M.Fld → M.Fld}

/-- Given `h_ρ`, the observations `h_s` and `η` are independent. -/
theorem lintegral_swap (hM : M.IsAdmissible) (hρ : M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) {g j : M.Fld → ℝ≥0∞} (hg : Measurable g) (hj : Measurable j) :
    ∫⁻ k', g k' * ∫⁻ η, j η ∂M.etaLaw (.ofReal s) k' ∂M.obsLaw s (.ofReal R) h = ∫⁻ k, (∫⁻ k', g k' ∂M.coarseLaw s ρ R h k) * ∫⁻ η, j η ∂M.etaLaw (.ofReal ρ) k ∂M.obsLaw ρ (.ofReal R) h := by
  have h0 := hM.s₀_pos
  have m1 : Measurable fun k => ∫⁻ η, j η ∂M.etaLaw (.ofReal ρ) k := measurableObsIntegralSites hM h0 hρ hj
  have h1 := TestVector.lintegral_coarse (h := h) hM (h0.trans_le hρ) hρs hsR hρR (F := fun p => g p.1 * ∫⁻ η, j η ∂M.etaLaw (.ofReal ρ) p.2) ((hg.comp measurable_fst).mul (m1.comp measurable_snd))
  have e1 (k' : M.Fld) : ∫⁻ q, g k' * ∫⁻ η, j η ∂M.etaLaw (.ofReal ρ) q ∂M.obsLaw ρ (.ofReal s) k' = g k' * ∫⁻ η, j η ∂M.etaLaw (.ofReal s) k' := by
    rw [lintegral_const_mul _ m1]
    congr 1
    exact obsIntegralTowerSites hM k' h0 hρ hρs hj
  have e2 (k : M.Fld) : ∫⁻ k', g k' * ∫⁻ η, j η ∂M.etaLaw (.ofReal ρ) k ∂M.coarseLaw s ρ R h k = (∫⁻ k', g k' ∂M.coarseLaw s ρ R h k) * ∫⁻ η, j η ∂M.etaLaw (.ofReal ρ) k := lintegral_mul_const _ hg
  simp only [e1, e2] at h1
  exact h1

/-- For `u ≥ 0` with finite first moments the conditional mean in `v` is a convergent integral. -/
theorem ofReal_testVector (hM : M.IsAdmissible) (hρ : 0 < ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hu : Measurable u) (hu0 : ∀ k, 0 ≤ u k)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) :
    ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, ∀ x, 0 ≤ M.testVector s s ρ R h u k x ∧ ∫⁻ k', .ofReal ((M.smooth s *ᵥ u k') x) ∂M.coarseLaw s ρ R h k = .ofReal (M.testVector s s ρ R h u k x) := by
  have hP : IsProbabilityMeasure (M.obsLaw s (.ofReal R) h) := NoiseLayer.isProbabilityMeasure_obsLaw hM s _ h
  have mK (x : TorusSite M.N) : Measurable fun k' => (M.smooth s *ᵥ u k') x := Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp hu).const_mul _
  have nK (x : TorusSite M.N) (k' : M.Fld) : 0 ≤ (M.smooth s *ᵥ u k') x := Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M s x y) (hu0 k' y)
  have hi : Integrable (fun k => sqNorm (u k)) (M.obsLaw s (.ofReal R) h) := by
    refine ⟨(Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp hu).pow_const 2).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun k => (Finset.sum_nonneg fun y _ => sq_nonneg _ : 0 ≤ sqNorm (u k)))).2 (lt_top_iff_ne_top.2 hfin)
  have hiu (y : TorusSite M.N) : Integrable (fun k => u k y) (M.obsLaw s (.ofReal R) h) := by
    refine (MemLp.integrable (q := 2) (by norm_num) ?_)
    refine (memLp_two_iff_integrable_sq ((measurable_pi_apply y).comp hu).aestronglyMeasurable).2 (hi.mono' (((measurable_pi_apply y).comp hu).pow_const 2).aestronglyMeasurable (.of_forall fun k => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun y => u k y ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ y)
  refine ae_all_iff.2 fun x => ?_
  have h1 : Integrable (fun k => (M.smooth s *ᵥ u k) x) (M.obsLaw s (.ofReal R) h) := integrable_finsetSum _ fun y _ => (hiu y).const_mul _
  have h2 := (hasFiniteIntegral_iff_ofReal (.of_forall (nK x))).1 h1.2
  have mF : Measurable fun p : M.Fld × M.Fld => ENNReal.ofReal ((M.smooth s *ᵥ u p.1) x) := ((mK x).comp measurable_fst).ennreal_ofReal
  have h3 := TestVector.lintegral_coarse (h := h) hM hρ hρs hsR hρR mF
  have h4 : ∫⁻ k, ∫⁻ k', .ofReal ((M.smooth s *ᵥ u k') x) ∂M.coarseLaw s ρ R h k ∂M.obsLaw ρ (.ofReal R) h ≠ ⊤ := by
    rw [← h3]
    refine ne_of_eq_of_ne (lintegral_congr fun k' => ?_) h2.ne
    have hQ : IsProbabilityMeasure (M.obsLaw ρ (.ofReal s) k') := NoiseLayer.isProbabilityMeasure_obsLaw hM ρ _ k'
    refine (lintegral_const (μ := M.obsLaw ρ (.ofReal s) k') (ENNReal.ofReal ((M.smooth s *ᵥ u k') x))).trans ?_
    rw [measure_univ, mul_one]
  filter_upwards [ae_lt_top (TestVector.measurable_lintegral_coarse mF) h4] with k hk
  refine ⟨integral_nonneg (nK x), ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal ⟨(mK x).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall (nK x))).2 hk⟩ (.of_forall (nK x))).symm

/-- **The gradient against the flux** (line 7006): `E[⟨u(h_s), 𝒢_s⟩] ≤ C E[⟨v(h_ρ), J_b⟩]`. -/
theorem pairing_le (I : Inputs c₁ C J M Rmax) (hC : 0 ≤ C.pos) (hρ : 4 * M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hκ : 0 < κ) (hb : 0 ≤ b) (hu : Measurable u) (hu0 : ∀ k, 0 ≤ u k)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) (hv : M.IsTestVector ρ (.ofReal R) h (M.testVector s s ρ R h u)) :
    ∫⁻ k, .ofReal (u k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal (C.pos * M.towerMean ρ (.ofReal R) h fun k η => M.testVector s s ρ R h u k ⬝ᵥ M.flux (.ofReal R) h κ b η) := by
  have hM := I.adm
  have h0 := hM.s₀_pos
  have hs : M.s₀ < s := by linarith
  have hρ' : M.s₀ < ρ := by linarith
  have hR : 4 * M.s₀ ≤ R := by linarith
  have mJ (z : TorusSite M.N) : Measurable fun η => M.flux (.ofReal R) h κ b η z := (measurable_pi_apply z).comp (measurable_flux _ _ _ _)
  have mK (x : TorusSite M.N) : Measurable fun k' => (M.smooth s *ᵥ u k') x := Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp hu).const_mul _
  have nK (x : TorusSite M.N) (k' : M.Fld) : 0 ≤ (M.smooth s *ᵥ u k') x := Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M s x y) (hu0 k' y)
  have mη (x : TorusSite M.N) {r : ℝ} (hr : M.s₀ ≤ r) : Measurable fun k => ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η x) ∂M.etaLaw (.ofReal r) k := measurableObsIntegralSites hM h0 hr (mJ x).ennreal_ofReal
  calc ∫⁻ k, .ofReal (u k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h
      ≤ ∫⁻ k', .ofReal C.pos * ∑ x, .ofReal ((M.smooth s *ᵥ u k') x) * ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η x) ∂M.etaLaw (.ofReal s) k' ∂M.obsLaw s (.ofReal R) h := by
        refine lintegral_mono_ae ?_
        filter_upwards [grad_mem (h := h) hM hs hsR hR hκ hb I, ae_condFlux (s := s) (R := R) (κ := κ) (b := b) (h := h) hM hs hsR hR hκ hb] with k hk hk2
        have h1 : u k ⬝ᵥ visGrad M s R h κ b k ≤ C.pos * ∑ x, (M.smooth s *ᵥ u k) x * M.condGrad s (M.flux (.ofReal R) h κ b) k x := by
          refine (dotProduct_le_dotProduct_of_nonneg_left hk.2 (hu0 k)).trans_eq ?_
          rw [dotProduct_smul, smul_eq_mul]
          congr 1
          exact (SmoothGrad.smooth_dotProduct M s (u k) _).symm
        refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
        rw [ENNReal.ofReal_mul hC]
        have n1 (x : TorusSite M.N) : 0 ≤ᵐ[M.etaLaw (.ofReal s) k] fun η => M.flux (.ofReal R) h κ b η x := (ae_signs hM hs hR hκ hb k).mono fun η hη => hη.2 x
        have n2 (x : TorusSite M.N) : 0 ≤ M.condGrad s (M.flux (.ofReal R) h κ b) k x := integral_nonneg_of_ae (n1 x)
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (nK x k) (n2 x)]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ENNReal.ofReal_mul (nK x k)]
        congr 1
        exact ofReal_integral_eq_lintegral_ofReal (hk2.1 x) (n1 x)
    _ = .ofReal C.pos * ∫⁻ k, ∑ x, (∫⁻ k', .ofReal ((M.smooth s *ᵥ u k') x) ∂M.coarseLaw s ρ R h k) * ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η x) ∂M.etaLaw (.ofReal ρ) k ∂M.obsLaw ρ (.ofReal R) h := by
        have mc (x : TorusSite M.N) : Measurable fun k => ∫⁻ k', ENNReal.ofReal ((M.smooth s *ᵥ u k') x) ∂M.coarseLaw s ρ R h k := TestVector.measurable_lintegral_coarse (F := fun p => ENNReal.ofReal ((M.smooth s *ᵥ u p.1) x)) ((mK x).comp measurable_fst).ennreal_ofReal
        have m1 (x : TorusSite M.N) : Measurable fun k' => ENNReal.ofReal ((M.smooth s *ᵥ u k') x) * ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η x) ∂M.etaLaw (.ofReal s) k' := (mK x).ennreal_ofReal.mul (mη x hs.le)
        have m2 (x : TorusSite M.N) : Measurable fun k => (∫⁻ k', ENNReal.ofReal ((M.smooth s *ᵥ u k') x) ∂M.coarseLaw s ρ R h k) * ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η x) ∂M.etaLaw (.ofReal ρ) k := (mc x).mul (mη x hρ'.le)
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => m1 x), lintegral_finsetSum _ fun x _ => m1 x, lintegral_finsetSum _ fun x _ => m2 x]
        congr 1
        exact Finset.sum_congr rfl fun x _ => lintegral_swap hM hρ'.le hρs hsR hρR (mK x).ennreal_ofReal (mJ x).ennreal_ofReal
    _ = _ := by
        obtain ⟨⟨-, t2⟩, -⟩ := twoScaleIdentity M hM (.ofReal R) h (FastPart.isLongBase hM hR h) ρ hρ ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hρR) κ κ hκ hκ b _ hv
        have key : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, 0 ≤ ∫ η, M.testVector s s ρ R h u k ⬝ᵥ M.flux (.ofReal R) h κ b η ∂M.etaLaw (.ofReal ρ) k ∧
            ∑ x, (∫⁻ k', .ofReal ((M.smooth s *ᵥ u k') x) ∂M.coarseLaw s ρ R h k) * ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η x) ∂M.etaLaw (.ofReal ρ) k =
              .ofReal (∫ η, M.testVector s s ρ R h u k ⬝ᵥ M.flux (.ofReal R) h κ b η ∂M.etaLaw (.ofReal ρ) k) := by
          filter_upwards [ofReal_testVector hM (h0.trans hρ') hρs hsR hρR hu hu0 hfin, ae_condFlux (s := ρ) (R := R) (κ := κ) (b := b) (h := h) hM hρ' hρR.le hR hκ hb] with k h1 h2
          have n1 (x : TorusSite M.N) : 0 ≤ᵐ[M.etaLaw (.ofReal ρ) k] fun η => M.flux (.ofReal R) h κ b η x := (ae_signs hM hρ' hR hκ hb k).mono fun η hη => hη.2 x
          have e : ∫ η, M.testVector s s ρ R h u k ⬝ᵥ M.flux (.ofReal R) h κ b η ∂M.etaLaw (.ofReal ρ) k = ∑ x, M.testVector s s ρ R h u k x * ∫ η, M.flux (.ofReal R) h κ b η x ∂M.etaLaw (.ofReal ρ) k := by
            simp only [dotProduct]
            rw [integral_finsetSum _ fun x _ => (h2.1 x).const_mul _]
            exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
          have n2 (x : TorusSite M.N) : 0 ≤ M.testVector s s ρ R h u k x * ∫ η, M.flux (.ofReal R) h κ b η x ∂M.etaLaw (.ofReal ρ) k := mul_nonneg (h1 x).1 (integral_nonneg_of_ae (n1 x))
          rw [e, ENNReal.ofReal_sum_of_nonneg fun x _ => n2 x]
          refine ⟨Finset.sum_nonneg fun x _ => n2 x, Finset.sum_congr rfl fun x _ => ?_⟩
          rw [ENNReal.ofReal_mul (h1 x).1, (h1 x).2, ofReal_integral_eq_lintegral_ofReal (h2.1 x) (n1 x)]
        rw [ENNReal.ofReal_mul hC, ObsModel.towerMean, ofReal_integral_eq_lintegral_ofReal t2 (key.mono fun k hk => hk.1)]
        exact congrArg _ (lintegral_congr_ae (key.mono fun k hk => hk.2))

end Phi44Eps.Proofs.Lower
