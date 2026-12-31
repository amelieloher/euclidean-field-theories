module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.FormDomain.Multiplier
import Phi44Eps.Proofs.Foundations.FormDomain.WeakGradient
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rules for the form domain

The target is `formDomainRules` (`paper/phi44eps.tex`, lines 6144, 6163, 6341 and 7640). The gradient in the form domain commutes with mollification. So a function with the gradient zero has constant
mollifications, and an increasing function has increasing mollifications; the claims follow since mollifications converge almost everywhere. The product rule is `HasFormGradient.mul`.
-/

public section

open MeasureTheory Filter Topology

namespace Phi44Eps.Proofs

namespace FormDomain

variable {X : Type} [Fintype X] [DecidableEq X] {U : (X → ℝ) → ℝ} {f : (X → ℝ) → ℝ} {V : (X → ℝ) → EuclideanSpace ℝ X}

/-- Only constants have the gradient zero. -/
theorem HasFormGradient.ae_const (hU : Continuous U) [IsProbabilityMeasure (gibbsMeasure U)] (h : HasFormGradient (gibbsMeasure U) f V) (hV : V =ᵐ[gibbsMeasure U] 0) :
    ∃ c : ℝ, ∀ᵐ φ ∂gibbsMeasure U, f φ = c := by
  have hl : LocallyIntegrable f := locallyIntegrable_of_memLp hU h.choose
  have hc (j : ℕ) (p q : X → ℝ) : moll j f p = moll j f q := by
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) ((moll_contDiff j hl).differentiable (by simp)) (fun p => ?_) p q
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_)
    have hx : (fun φ => (V φ).ofLp x) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [(ac_gibbsMeasure hU).ae_le hV] with φ hφ
      simp [hφ]
    have h₀ : moll j (fun _ : X → ℝ => (0 : ℝ)) p = 0 := abs_nonpos_iff.1 (moll_abs_le j (fun _ => abs_zero.le) p)
    simpa using (h.fderiv_moll hU j p x).trans ((congrFun (moll_congr j hx) p).trans h₀)
  have ht := moll_ae_tendsto hl
  obtain ⟨p, hp⟩ := ht.exists
  refine ⟨f p, (gibbsMeasure_ac U).ae_le ?_⟩
  filter_upwards [ht] with φ hφ
  exact tendsto_nhds_unique hφ (hp.congr fun j => hc j p φ)

/-- An increasing function has a nonnegative gradient. -/
theorem HasFormGradient.nonneg_of_monotone (hU : Continuous U) [IsProbabilityMeasure (gibbsMeasure U)] (h : HasFormGradient (gibbsMeasure U) f V) {g : (X → ℝ) → ℝ} (hg : Monotone g)
    (hfg : f =ᵐ[gibbsMeasure U] g) : ∀ᵐ φ ∂gibbsMeasure U, ∀ x, 0 ≤ (V φ).ofLp x := by
  have hl : LocallyIntegrable f := locallyIntegrable_of_memLp hU h.choose
  have hv : f =ᵐ[volume] g := (ac_gibbsMeasure hU).ae_le hfg
  have hp (j : ℕ) (p : X → ℝ) (x : X) : 0 ≤ moll j (fun φ => (V φ).ofLp x) p := by
    rw [← h.fderiv_moll hU j p x]
    have hm : Monotone (moll j f) := by
      rw [moll_congr j hv]
      exact moll_monotone j (hl.congr hv) hg
    have hline : HasDerivAt (fun s : ℝ => p + s • (Pi.single x 1 : X → ℝ)) (Pi.single x 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single x 1 : X → ℝ)).const_add p
    have hd : HasDerivAt (fun s : ℝ => moll j f (p + s • (Pi.single x 1 : X → ℝ))) (fderiv ℝ (moll j f) p (Pi.single x 1)) 0 :=
      ((moll_contDiff j hl).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [← hd.deriv]
    refine Monotone.deriv_nonneg fun s t hst => hm (add_le_add_right (smul_le_smul_of_nonneg_right hst ?_) p)
    exact Pi.single_nonneg.2 zero_le_one
  have hV : MemLp V 2 (gibbsMeasure U) := h.choose_spec.choose
  filter_upwards [(gibbsMeasure_ac U).ae_le (ae_all_iff.2 fun x => moll_ae_tendsto (locallyIntegrable_of_memLp hU (memLp_component hV x)))] with φ hφ x
  exact ge_of_tendsto' (hφ x) fun j => hp j φ x

end FormDomain

open FormDomain

/-- The rules for the form domain. -/
theorem formDomainRules : FormDomainRules.Stmt := by
  intro X _ _ U hU _ f V h
  have hf := hasFormGradient_coe h
  refine ⟨fun hV => hf.ae_const hU.continuous ?_, fun χ C hχ hb hd => ?_, fun g hg hfg => hf.nonneg_of_monotone hU.continuous hg hfg⟩
  · rw [hV]
    exact Lp.coeFn_zero _ _ _
  · have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
    have hN : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
    have hNC : 0 ≤ Fintype.card X * C := mul_nonneg hN hC
    have key := hf.mul hU.continuous hU.continuous hχ (K := Fintype.card X * C + C) (by positivity) (fun φ => by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hb φ).trans (le_add_of_nonneg_left hNC)) 2)
      (hd.mono fun φ hφ => by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
        exact ((norm_gradE_le χ φ).trans (mul_le_mul_of_nonneg_left hφ hN)).trans (le_add_of_nonneg_right hC))
    obtain ⟨h₁, h₂, h₃⟩ := key
    refine ⟨_, _, h₃, h₁.coeFn_toLp, ?_⟩
    filter_upwards [h₂.coeFn_toLp] with φ hφ x
    rw [hφ]
    rfl

end Phi44Eps.Proofs
