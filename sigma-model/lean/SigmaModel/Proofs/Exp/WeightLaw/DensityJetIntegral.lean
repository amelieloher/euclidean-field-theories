module

public import SigmaModel.Proofs.Exp.WeightLaw.ExpDifference
public import SigmaModel.Proofs.Exp.TransferBound.UniformJets
public import SigmaModel.Proofs.Exp.TransferBound.RelativeMoving

/-! # Integrated moving Gaussian density differences from common log bounds (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound MeasureTheory Bg Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- A common quadratic tail and logarithmic jet bounds imply a uniform integrated
moving-density jet difference. The envelope is integrated over the full ambient space,
so its constant is independent of the held-spin cylinder. -/
theorem moving_density_jet_integral (r : ℕ) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ (T : ι → Sph n) (S : Finset ι)
      (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : E → ι → Amb n)
      (g : ℝ) (C C' : Matrix ι ι ℝ) (x : E) (t : ℝ), 0 ≤ t →
      (∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n)) →
      (∀ i, ContinuousAt
        (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x) →
      (∀ v ∈ transportDomain T S,
        let f := fun z => movingExponent T S (R z) (m z) g C v + chartLogWeight T S R v z
        let f' := fun z => movingExponent T S (R z) (m' z) g C' v + chartLogWeight T S R v z
        ContDiffAt ℝ r f x ∧ ContDiffAt ℝ r f' x ∧
        f x ≤ K-a*‖v‖^2 ∧ f' x ≤ K-a*‖v‖^2 ∧
        jetNorm r (fun z => f z-f x) x ≤ K*(1+‖v‖^2) ∧
        jetNorm r (fun z => f' z-f' x) x ≤ K*(1+‖v‖^2) ∧
        jetNorm r (fun z => f z-f' z) x ≤ K*t*(1+‖v‖^2)) →
      AEStronglyMeasurable (fun v => jetNorm r (fun z =>
        movingWeight T S R m g C v z-movingWeight T S R m' g C' v z) x)
          (volume.restrict (transportDomain T S)) →
      Integrable (fun v => jetNorm r (fun z =>
        movingWeight T S R m g C v z-movingWeight T S R m' g C' v z) x)
          (volume.restrict (transportDomain T S)) ∧
      (∫ v in transportDomain T S, jetNorm r (fun z =>
        movingWeight T S R m g C v z-movingWeight T S R m' g C' v z) x) ≤ L*t := by
  obtain ⟨D,hD,hExp⟩ := exponential_difference_jet r
  obtain ⟨P,hP,hPoly⟩ := polynomial_gauss (r+1) ha
  let B := D*Real.exp K*(1+2*K)^r*P*K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let H := fun v : ι → Amb n => Real.exp (-(a/2)*‖v‖^2)
  have hH : Integrable H volume := integrable_ambient_gauss (a/2) (by positivity)
  let L := 1+B*(∫ v, H v)
  have hInt : 0 ≤ ∫ v, H v := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨L,by dsimp [L]; positivity,?_⟩
  intro T S R m m' g C C' x t ht hR₀ hR hLog hMeas
  let U := transportDomain T S
  let J := fun v => jetNorm r (fun z =>
    movingWeight T S R m g C v z-movingWeight T S R m' g C' v z) x
  have hEq := movingWeight_log_uniform T S R m g C x hR₀ hR
  have hEq' := movingWeight_log_uniform T S R m' g C' x hR₀ hR
  have hDom (v : ι → Amb n) (hv : v ∈ U) : J v ≤ (B*t)*H v := by
    let f := fun z => movingExponent T S (R z) (m z) g C v + chartLogWeight T S R v z
    let f' := fun z => movingExponent T S (R z) (m' z) g C' v + chartLogWeight T S R v z
    obtain ⟨hs,hs',hf,hf',hJ,hJ',hd⟩ := hLog v hv
    have he : (fun z => movingWeight T S R m g C v z-movingWeight T S R m' g C' v z)
        =ᶠ[nhds x] fun z => Real.exp (f z)-Real.exp (f' z) :=
      (hEq.and hEq').mono fun z hz => congrArg₂ (· - ·) (hz.1 v hv) (hz.2 v hv)
    have hJ₀ : J v = jetNorm r (fun z => Real.exp (f z)-Real.exp (f' z)) x := by
      unfold J jetNorm jetNormOver
      exact Finset.sum_congr rfl fun k _ => by rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    rw [hJ₀]
    let s := ‖v‖^2
    let A := 1 + jetNorm r (fun z => f z-f x) x + jetNorm r (fun z => f' z-f' x) x
    have hA : 0 ≤ A := by
      dsimp [A]
      linarith [JetNormNonneg.proof r (fun z => f z-f x) x,
        JetNormNonneg.proof r (fun z => f' z-f' x) x]
    have hA' : A ≤ (1+2*K)*(1+s) := by
      dsimp [A,s]
      nlinarith [sq_nonneg ‖v‖]
    calc
      _ ≤ D*Real.exp (K-a*s)*A^r*jetNorm r (fun z => f z-f' z) x :=
        hExp f f' x (K-a*s) hs hs' hf hf'
      _ ≤ D*Real.exp (K-a*s)*((1+2*K)*(1+s))^r*(K*t*(1+s)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hA' r)
          (by positivity)) hd (JetNormNonneg.proof _ _ _) (by positivity)
      _ = (D*Real.exp K*(1+2*K)^r*K*t)*((1+s)^(r+1)*Real.exp (-a*s)) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul, mul_pow,pow_succ]
        ring
      _ ≤ (B*t)*H v := by
        have h := hPoly s (sq_nonneg ‖v‖)
        dsimp [B,H,s] at *
        convert mul_le_mul_of_nonneg_left h
          (show 0 ≤ D*Real.exp K*(1+2*K)^r*K*t by positivity) using 1; ring
  have hDom' : ∀ᵐ v ∂volume.restrict U, J v ≤ (B*t)*H v :=
    (ae_restrict_mem (transportDomain_open T S).measurableSet).mono hDom
  have hInt' : Integrable J (volume.restrict U) := by
    apply (hH.restrict.const_mul (B*t)).mono' hMeas
    filter_upwards [hDom'] with v hv
    simpa only [Real.norm_eq_abs, abs_of_nonneg (JetNormNonneg.proof r _ x)] using hv
  refine ⟨hInt', (integral_mono_ae hInt' (hH.restrict.const_mul (B*t)) hDom').trans ?_⟩
  rw [integral_const_mul]
  have h := setIntegral_le_integral (s := U) hH (Filter.Eventually.of_forall fun v =>
    (show 0 ≤ H v from (Real.exp_pos _).le))
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hB ht)).trans (by dsimp [L]; nlinarith)

end SigmaModel.WeightLaw


