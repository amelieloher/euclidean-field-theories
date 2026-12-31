module

public import SigmaModel.Proofs.Del.ReverseResidualBias.LocalDerivative
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import SigmaModel.Proofs.Compact.PassExtension.Ambient

/-!
# Local derivative of the density product

P2:L3825–3835. A nonnegative cutoff has zero derivative at a zero.
At a positive cutoff the product estimate can be applied in an open chart.
-/

public section

open SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

theorem local_density_jet_bound (J A P L : Config X n → ℝ)
    (q : Config X n) (x : X) (v : Amb n) (Z : ℝ) (hZ : 0 < Z)
    (hA : ∀ q', 0 ≤ A q') (ha : A q ≤ 1)
    (hAd : DifferentiableAt ℝ (normalizedExtension A) (Bg.ambientConfig q))
    (G : (X → Amb n) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hJ : ∀ q', J q' = A q' * G (Bg.ambientConfig q'))
    {K B : ℝ} (hB : 0 ≤ B)
    (hpos : 0 < A q →
      (normalizedExtension J =ᶠ[𝓝 (Bg.ambientConfig q)]
        fun w => normalizedExtension A w * normalizedExtension P w *
          Real.exp (normalizedExtension L w) / Z) ∧
      DifferentiableAt ℝ (normalizedExtension P) (Bg.ambientConfig q) ∧
      DifferentiableAt ℝ (normalizedExtension L) (Bg.ambientConfig q) ∧
      |P q| ≤ 1 ∧ Real.exp (L q) / Z ≤ K ∧
      K * (|jet A q ![x] ![v]| + |jet P q ![x] ![v]| + |jet L q ![x] ![v]|) ≤ B) :
    |jet J q ![x] ![v]| ≤ B := by
  let c := Bg.ambientConfig q
  let w : X → Amb n := Pi.single x v
  by_cases hp : 0 < A q
  · obtain ⟨he, hPd, hLd, hP, hK, hfin⟩ := hpos hp
    let a := normalizedExtension A
    let p := normalizedExtension P
    let l := normalizedExtension L
    let f := fun u => a u * p u * Real.exp (l u)
    have hd : DifferentiableAt ℝ f c := (hAd.mul hPd).mul hLd.exp
    have hb := cut_probability_exp_fderiv_bound a p l hAd hPd hLd w
      (le_refl (Real.exp (l c)))
      (by rw [show a c = A q from CompactLocalCentres.normalizedExtension_coe A q,
              abs_of_nonneg (hA _)]; exact ha)
      (by change |p c| ≤ 1
          rw [show p c = P q from CompactLocalCentres.normalizedExtension_coe P q]
          exact hP)
    have hderiv : fderiv ℝ (normalizedExtension J) c =
        Z⁻¹ • fderiv ℝ f c := by
      have hmul := hd.hasFDerivAt.mul_const Z⁻¹
      have he' : normalizedExtension J =ᶠ[𝓝 c] (fun u => f u * Z⁻¹) := by
        simpa only [div_eq_mul_inv, f, a, p, l] using he
      exact (hmul.congr_of_eventuallyEq he').fderiv
    have hj (F : Config X n → ℝ) : jet F q ![x] ![v] =
        fderiv ℝ (normalizedExtension F) c w := by
      unfold jet
      simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
      rfl
    rw [hj J, hderiv, smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hZ.le)]
    refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hZ.le)).trans ?_
    rw [← mul_assoc, mul_comm Z⁻¹, ← div_eq_mul_inv,
      show l c = L q from CompactLocalCentres.normalizedExtension_coe L q]
    rw [hj A, hj P, hj L] at hfin
    apply le_trans _ hfin
    exact mul_le_mul_of_nonneg_right hK (by positivity)
  · have hc : normalizedExtension A c = 0 := by
      rw [show normalizedExtension A c = A q from
        CompactLocalCentres.normalizedExtension_coe A q]
      linarith [hA q]
    let r (u : X → Amb n) (x : X) := hat (u x)
    have hcont : ContDiffAt ℝ (⊤ : ℕ∞) r c := by
      refine contDiffAt_pi.2 fun x => ?_
      have hh : ContDiffAt ℝ (⊤ : ℕ∞) (hat (n := n)) (c x) :=
        CompactPass.hat_at (CompactLocalCentres.spin_ne_zero (q x))
      have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : X → Amb n => u x) c :=
        (contDiff_apply ℝ (Amb n) x).contDiffAt
      exact hh.comp (f := fun u : X → Amb n => u x) c ha
    have hcg : DifferentiableAt ℝ (G ∘ r) c :=
      hG.differentiable (by simp) |>.differentiableAt |>.comp c
        (hcont.differentiableAt (by simp))
    have hmin : IsLocalMin (normalizedExtension A) c := by
      apply Filter.Eventually.of_forall
      intro u
      rw [hc]
      unfold normalizedExtension
      split
      · exact hA _
      · exact le_rfl
    have hn : HasFDerivAt (normalizedExtension A) (0 : (X → Amb n) →L[ℝ] ℝ) c :=
      hmin.fderiv_eq_zero ▸ hAd.hasFDerivAt
    have hzero : HasFDerivAt (fun u => normalizedExtension A u * (G ∘ r) u)
        (0 : (X → Amb n) →L[ℝ] ℝ) c := by
      have hh := hn.mul hcg.hasFDerivAt
      change HasFDerivAt (normalizedExtension A * (G ∘ r)) 0 c
      convert hh using 1
      rw [hc, zero_smul, smul_zero, add_zero]
    have he : (fun u => normalizedExtension A u * (G ∘ r) u) =ᶠ[𝓝 c]
        normalizedExtension J := by
      filter_upwards [CompactPass.nonzero_nhds
        (w := c) (fun x => CompactLocalCentres.spin_ne_zero (q x))] with u hu
      simp only [normalizedExtension, dite_eq_left hu, Function.comp_apply]
      exact (hJ _).symm
    have hd := (hzero.congr_of_eventuallyEq he.symm).fderiv
    unfold jet
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
    change |fderiv ℝ (normalizedExtension J) c w| ≤ B
    rw [hd, zero_apply, abs_zero]
    exact hB

end SigmaModel.DelReverseResidualBias
