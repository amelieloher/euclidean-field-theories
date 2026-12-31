module

public import SigmaModel.Proofs.Exp.TransferSmooth.StepTest
public import SigmaModel.Proofs.Exp.TransferSmooth.Moving
public import SigmaModel.Proofs.Exp.TransferSmooth.Mean
public import SigmaModel.Proofs.Exp.TransferSmooth.Hemisphere

/-! The local step version of `DensityTransferSmooth` (L1487–L1491, L1507–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open MeasureTheory Filter GaussianCoordinates ObsJets
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

private theorem fillFree_measurable (B : Finset G') (μ : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B μ) n) :
    Measurable (fillFree X B μ V η) := by
  classical
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ X.free B μ
  · simp only [fillFree, hx, dite_true]
    exact measurable_pi_apply _
  · simp only [fillFree, hx, dite_false]
    exact measurable_const

private theorem fixedRead_measurable {ι : Type} [Fintype ι]
    (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measurable (fixedRead T S R) := by
  classical
  apply Measurable.of_eval
  intro i
  have hc : Measurable (fun v : ι → Amb n => chartSpin (T i) (v i)) :=
    (measurable_chartSpin_ambient (T i)).comp
      (show Measurable (fun v : ι → Amb n => v i) from measurable_pi_apply i)
  by_cases hi : i ∈ S
  · simpa only [fixedRead, hi, ite_true] using hc
  · simp only [fixedRead, hi, ite_false]
    have hm : Measurable (rotSpin (R i)) := by
      apply ((R i).continuous.comp continuous_subtype_val).measurable.subtype_mk
    exact hm.comp hc

private theorem sample_free_eq (B : Finset G') (μ : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B μ) n) (w : X.free B μ → Amb n) (x : X.free B μ) :
    X.sample B μ V η (flatten w) x =
      chartSpin (X.parent V x) (X.mu ⟨B, μ, V, X.withFixed B μ V η⟩ x + X.eps • w x) := by
  classical
  simp only [StepOn.sample, x.property, dite_true, tangentSample, flatten]
  apply chartSpin_congr_tang
  rw [tang_add, tang_add]
  congr 1
  have h (z : Amb n) : tang (X.parent V x : Amb n) (X.eps • z) =
      X.eps • tang (X.parent V x : Amb n) z := (tangL _).map_smul _ _
  rw [h, h]
  congr 1
  exact tang_eq_self _ ⟨_, tang_mem _ _⟩

open Classical in
/-- The smoothness conclusion for a single regular step with a positive covariance,
positive scales, and the small held-spin cap. -/
theorem stepCore {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hco : X.T.IsCoarse X.g X.T') (hε : 0 < X.eps) (hu : 0 < X.u')
    (hcap : |3 * X.Kc * X.u| ≤ 1 / 8)
    (B : Finset G') (μ : Finset (Mark G G')) (η : Config (X.fixed B μ) n)
    (hCov : (X.matC B μ).PosDef) (I₀ I : Finset G) (Ψ : Config G' n → Config G n → 𝕜)
    (V : Config G' n) (r : ℕ)
    (Good : Config G' n → Prop)
    (hGood : ∀ j (A : Fin j → G' → Skew n),
      ∀ᶠ z in 𝓝 (0 : Fin j → ℝ), Good (rotateSpins A z V))
    (_hI₀ : I₀ ⊆ I) (hI : I ⊆ X.free B μ)
    (hdepV : ∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G'))
    (hMeas : Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2))
    (hdepq : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (hsmall : ∀ V' q, Ψ V' q ≠ 0 → ∀ x ∈ I₀, X.turnSq V' q x ≤ (3 * X.Kc * X.u) ^ 2)
    (hs : ∀ V', Good V' → ∀ q j (A : Fin j → G' → Skew n),
      ContDiffAt ℝ r (fun z => Ψ (rotateSpins A z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) A z q)) 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ V', Good V' → ∀ q, ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ j (fun z => Ψ (rotateSpins A z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) A z q)) 0
        (fun i => Pi.single i 1)‖ ≤ C) :
    ∀ j (A : Fin j → G' → Skew n),
      ContDiffAt ℝ r (fun z =>
        ∫ Z, Ψ (rotateSpins A z V) (X.sample B μ (rotateSpins A z V) η Z) ∂X.noise n B μ) 0 := by
  classical
  intro j A
  let V' := fun z => rotateSpins A z V
  let T := fun x : X.free B μ => X.parent V x
  let A' : Fin j → X.free B μ → Skew n := fun i x => A i (X.T.blockOf X.g X.T' x)
  let R := fun z x => rotationIso A' z x
  let m := fun z (x : X.free B μ) => X.mu ⟨B, μ, V' z, X.withFixed B μ (V' z) η⟩ x
  let S := heldSites X B μ I₀
  let Φ := fun z q => Ψ (V' z) (fillFree X B μ V η q)
  have hR (z : Fin j → ℝ) (x : X.free B μ) :
      X.parent (V' z) x = rotSpin (R z x) (T x) := by
    apply Subtype.ext
    rw [show (X.parent (V' z) x : Amb n) =
      (rotateSpins A z V (X.T.blockOf X.g X.T' x) : Amb n) from rfl, rotateSpins_ambient]
    exact (rotationIso_apply A' z x (T x : Amb n)).symm
  have hm : ContDiff ℝ (r + 1 : ℕ) m := by
    apply contDiff_pi.mpr
    intro x
    apply mu_smooth X hg hco B μ η V' _ x
    intro y
    simp_rw [V', rotateSpins_ambient]
    exact ((rotationParam_smooth A y).of_le (by simp)).clm_apply contDiff_const
  have hΦcap (z q) (hn : Φ z q ≠ 0) (x : X.free B μ) (hx : x ∈ S) :
      ‖(q x : Amb n) - R z x (T x : Amb n)‖ ≤ 1 / 8 := by
    have hx0 : x.1 ∈ I₀ := (Finset.mem_filter.mp hx).2
    have hsq := hsmall (V' z) (fillFree X B μ V η q) hn x hx0
    rw [StepOn.turnSq, fillFree, dite_eq_left x.property, hR] at hsq
    have hh : ‖(q x : Amb n) - R z x (T x : Amb n)‖ ≤ |3 * X.Kc * X.u| := by
      apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      rw [sq_abs]
      exact hsq
    exact hh.trans hcap
  have hF := stepTest_jets X B μ V η I₀ I Ψ r j A hu hI hdepV hdepq Good
    (hGood j A) hs C hC hb
  have hmF (z : Fin j → ℝ) : Measurable (fun v => Φ z (fixedRead T S (R z) v)) :=
    hMeas.comp (measurable_const.prodMk
      ((fillFree_measurable X B μ V η).comp (fixedRead_measurable T S (R z))))
  have hsmooth := movingGaussianSmooth (P := Fin j → ℝ) r T S R m (X.matC B μ) hCov hε Φ
    (fun x => rotationIso_smooth A' x _) (fun x => rotationIso_symm_smooth A' x _)
    (rotationIso_zero A') hm hΦcap hF hmF
  have he (z : Fin j → ℝ) :
      (∫ Z, Ψ (V' z) (X.sample B μ (V' z) η Z) ∂X.noise n B μ) =
        ∫ w, fieldDensity (X.matC B μ) w • Φ z (spinSample T (R z) X.eps (m z) w) := by
    have hh (w : X.free B μ → Amb n) :
        Ψ (V' z) (X.sample B μ (V' z) η (flatten w)) =
          Φ z (spinSample T (R z) X.eps (m z) w) := by
      apply hdepq
      intro x hx
      rcases Finset.mem_union.mp hx with hi | hf
      · have hx' := hI hi
        let a : X.free B μ := ⟨x, hx'⟩
        change _ = fillFree X B μ V η (spinSample T (R z) X.eps (m z) w) x
        rw [fillFree, dite_eq_left hx', sample_free_eq X B μ (V' z) η w a]
        change _ = spinSample T (R z) X.eps (m z) w a
        rw [spinSample, ← hR]
      · have hn := fixed_not_free X B μ hf
        simp [StepOn.sample, hn, StepOn.withFixed, hf, fillFree]
    simp only [StepOn.noise]
    rw [show (fun Z => Ψ (V' z) (X.sample B μ (V' z) η Z)) =
      (fun Z => Φ z (spinSample T (R z) X.eps (m z) (unflatten Z))) from
      funext fun Z => by simpa only [flatten_unflatten] using hh (unflatten Z)]
    simpa only [componentwise, Matrix.kronecker] using
      gaussian_field_integral (n := n) (X.matC B μ) hCov
        (fun w => Φ z (spinSample T (R z) X.eps (m z) w))
  exact hsmooth.congr_of_eventuallyEq (Eventually.of_forall fun z => he z)

end

end SigmaModel.TransferSmooth

