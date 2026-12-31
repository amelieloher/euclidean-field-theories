module

public import SigmaModel.Proofs.Lift.InverseSource.CommonGaussian
public import SigmaModel.Proofs.Lift.InverseSource.PolynomialJets
public import SigmaModel.Proofs.Lift.GaussianCompare.Comparison

/-!
# Gaussian comparison for source polynomials

L4038–L4040. The common-frame parameters can be smoothly extended past
the parameter box. The comparison theorem then applies to the polynomial source.
-/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

private theorem matrix_mul_smooth {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] {x : E} {A B : E → Matrix I I ℝ}
    (hA : ContDiffAt ℝ (⊤ : ENat) A x) (hB : ContDiffAt ℝ (⊤ : ENat) B x) :
    ContDiffAt ℝ (⊤ : ENat) (fun w => A w * B w) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hA i) k).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hB k) j)

private theorem covariance_smooth {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] [DecidableEq I] {x : E}
    {H : E → Matrix I I ℝ} (s C : ℝ) (h : ContDiffAt ℝ (⊤ : ENat) H x) :
    ContDiffAt ℝ (⊤ : ENat) (fun w => liftGaussianCov s C (H w)) x := by
  unfold liftGaussianCov Bg.invSqrtMatrix
  have hk : ∀ k : ℕ, ContDiffAt ℝ (⊤ : ENat) (fun w => (1 - C⁻¹ • H w) ^ k) x := by
    intro k
    induction k with
    | zero => simpa using (contDiffAt_const (c := (1 : Matrix I I ℝ)) :
        ContDiffAt ℝ (⊤ : ENat) (fun _ : E => (1 : Matrix I I ℝ)) x)
    | succ k ih =>
      simpa only [pow_succ] using matrix_mul_smooth ih
        (contDiffAt_const.sub (h.const_smul C⁻¹))
  have hsum := ContDiffAt.sum (s := Finset.range (⌈s ^ 2⌉₊ + 1))
    (fun k _ => (hk k).const_smul ((Real.sqrt C)⁻¹ * invSqrtCoeff k))
  exact matrix_mul_smooth hsum hsum

private theorem mean_smooth {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] {x : E}
    {P : E → Matrix I I ℝ} {m : E → I → ℝ}
    (hP : ContDiffAt ℝ (⊤ : ENat) P x) (hm : ContDiffAt ℝ (⊤ : ENat) m x) :
    ContDiffAt ℝ (⊤ : ENat) (fun w => -(P w *ᵥ m w)) x := by
  apply ContDiffAt.neg
  apply contDiffAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun k _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hP i) k).mul (contDiffAt_pi.mp hm k)

/-- Smoothness of the two Gaussian parameter maps in the common chart. -/
theorem common_gaussian_smooth {n L : ℕ} [NeZero L]
    (D : LiftStepData n L) (e : Sph n) (C : ℝ)
    {w : D.OutputCoord → ℝ} (hw : w ∈ outputDomain D.chart e) :
    ContDiffAt ℝ (⊤ : ENat) (commonCovariance D e C) w ∧
      ContDiffAt ℝ (⊤ : ENat) (commonMean D e C) w := by
  have hp := covariance_smooth (Real.log D.strength) C
    (commonPrecision_smooth_at D.chart e hw)
  exact ⟨hp, mean_smooth hp (commonLinear_smooth_at D.chart e hw)⟩

private theorem clip_jet {Y F : Type*} [Fintype Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Y → ℝ) → F} {w : Y → ℝ}
    (R : ℝ) (hR : 0 < R) (hw : ‖w‖ ≤ R) {r : ℕ} {B : ℝ}
    (h : JetAt r f w B) : JetAt r (f ∘ parameterClip R hR) w B := by
  refine h.congr ?_
  filter_upwards [parameterClip_eventually_eq R hR w hw] with u hu
  simp [Function.comp_apply, hu]

private theorem clip_smooth {Y F : Type*} [Fintype Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Y → ℝ) → F} (R : ℝ) (hR : 0 < R)
    (hf : ∀ w, ‖w‖ ≤ R + 2 → ContDiffAt ℝ (⊤ : ENat) f w) :
    ContDiff ℝ (⊤ : ENat) (f ∘ parameterClip R hR) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  exact (hf _ (parameterClip_norm R hR w)).comp w
    (parameterClip_smooth R hR).contDiffAt

private theorem clip_jetLe {Y F : Type*} [Fintype Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Y → ℝ) → F} (R : ℝ) (hR : 0 < R)
    {r : ℕ} {B : ℝ} (h : ∀ w, ‖w‖ ≤ R → JetAt r f w B) :
    LiftJetLe r {w | ‖w‖ ≤ R} B (f ∘ parameterClip R hR) := by
  refine ⟨fun w hw => (clip_jet R hR hw (h w hw)).smooth.contDiffWithinAt, ?_⟩
  intro j hj w hw
  exact (clip_jet R hR hw (h w hw)).norm_le j hj

/-- The Gaussian comparison remains valid for parameter maps smooth on a
slightly enlarged output box, with the jet bounds needed only on the box itself. -/
theorem local_gaussian_compare (c C B : ℝ) (D d : ℕ)
    (hc : 0 < c) (hcC : c ≤ C) (hB : 0 < B) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧
      ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] (s η : ℝ),
        1 < s → 0 ≤ η → (Fintype.card I : ℝ) ≤ B * s ^ D →
        ∀ (P Q : (Y → ℝ) → Matrix I I ℝ) (m m' : (Y → ℝ) → I → ℝ)
          (f : ((Y → ℝ) × (I → ℝ)) → ℝ),
          let W := {w : Y → ℝ | ‖w‖ ≤ s ^ (45 : ℝ)}
          let U := {p : ((Y → ℝ) × (I → ℝ)) | p.1 ∈ W ∧ ‖p.2‖ ≤ s ^ (55 : ℝ)}
          (∀ w ∈ W, MatrixInSpectralInterval c C (P w) ∧
            MatrixInSpectralInterval c C (Q w)) →
          (∀ w, ‖w‖ ≤ s ^ (45 : ℝ) + 2 →
            ContDiffAt ℝ (⊤ : ENat) P w ∧ ContDiffAt ℝ (⊤ : ENat) Q w ∧
            ContDiffAt ℝ (⊤ : ENat) m w ∧ ContDiffAt ℝ (⊤ : ENat) m' w) →
          (∀ w ∈ W, JetAt 2 P w (B * s ^ d) ∧ JetAt 2 Q w (B * s ^ d) ∧
            JetAt 2 m w (B * s ^ d) ∧ JetAt 2 m' w (B * s ^ d) ∧
            JetAt 2 (P - Q) w (η * B * s ^ d) ∧
            JetAt 2 (m - m') w (η * B * s ^ d)) →
          ContDiff ℝ (⊤ : ENat) f →
          (∀ k ≤ 3, ∀ w ∈ W, ∀ z,
            ‖iteratedFDeriv ℝ k f (w, z)‖ ≤ B * s ^ d * (1 + ‖z‖) ^ d) →
          ∀ i, LiftJetLe 2 U (K * η * s ^ e) (fun p =>
            gaussianG0 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i -
            gaussianG0 (Q p.1) (m' p.1) (fun z => f (p.1, z)) p.2 i) := by
  obtain ⟨K, e, hK, h⟩ := LiftGaussianCompare.proof c C B D d 2 55 45
    hc hcC hB (by norm_num) (by norm_num)
  refine ⟨K, e, hK, ?_⟩
  intro I Y _ _ _ s η hs hη hcard P Q m m' f W U hspec hsm hjet hf hfg i
  let R := s ^ (45 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans hs) _
  let χ := parameterClip (I := Y) R hR
  have hχ (w : Y → ℝ) (hw : w ∈ W) : χ w = w :=
    parameterClip_eq R hR w (by change ‖w‖ ≤ R at hw; linarith)
  have hP := clip_smooth R hR (fun w hw => (hsm w hw).1)
  have hQ := clip_smooth R hR (fun w hw => (hsm w hw).2.1)
  have hm := clip_smooth R hR (fun w hw => (hsm w hw).2.2.1)
  have hm' := clip_smooth R hR (fun w hw => (hsm w hw).2.2.2)
  have hPj := clip_jetLe R hR (fun w hw => (hjet w hw).1)
  have hQj := clip_jetLe R hR (fun w hw => (hjet w hw).2.1)
  have hmj := clip_jetLe R hR (fun w hw => (hjet w hw).2.2.1)
  have hm'j := clip_jetLe R hR (fun w hw => (hjet w hw).2.2.2.1)
  have hpq := clip_jetLe R hR (fun w hw => (hjet w hw).2.2.2.2.1)
  have hmm := clip_jetLe R hR (fun w hw => (hjet w hw).2.2.2.2.2)
  have hh := h s η hs hη hcard (P ∘ χ) (Q ∘ χ) (m ∘ χ) (m' ∘ χ) f
    (fun w hw => by simpa only [Function.comp_apply, hχ w hw] using hspec w hw)
    hP hQ hm hm' hPj hQj hmj hm'j hpq hmm hf hfg i
  let a := fun p : ((Y → ℝ) × (I → ℝ)) =>
    gaussianG0 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i -
    gaussianG0 (Q p.1) (m' p.1) (fun z => f (p.1, z)) p.2 i
  let b := fun p : ((Y → ℝ) × (I → ℝ)) =>
    gaussianG0 (P (χ p.1)) (m (χ p.1)) (fun z => f (p.1, z)) p.2 i -
    gaussianG0 (Q (χ p.1)) (m' (χ p.1)) (fun z => f (p.1, z)) p.2 i
  change LiftJetLe 2 U (K * η * s ^ e) a
  change LiftJetLe 2 U (K * η * s ^ e) b at hh
  have he (p : ((Y → ℝ) × (I → ℝ))) (hp : p ∈ U) : a =ᶠ[𝓝 p] b := by
    have hχ' := (parameterClip_eventually_eq R hR p.1 hp.1).comp_tendsto
      continuous_fst.continuousAt
    filter_upwards [hχ'] with q hq
    change parameterClip R hR q.1 = q.1 at hq
    simp only [a, b, χ, hq]
  refine ⟨hh.1.congr fun p hp => (he p hp).eq_of_nhds, ?_⟩
  intro j hj p hp
  rw [((he p hp).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hh.2 j hj p hp

end

end SigmaModel.LiftInverseSource


