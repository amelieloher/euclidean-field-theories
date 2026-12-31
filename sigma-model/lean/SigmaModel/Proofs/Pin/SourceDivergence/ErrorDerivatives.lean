module

public import SigmaModel.Proofs.Pin.SourceDivergence.CommonPullback
public import SigmaModel.Proofs.Pin.SourceDivergence.PhysicalError
public import SigmaModel.Proofs.Pin.SourceDivergence.Germs

/-! PinSourceDivergence, L4440–L4457. A single physical rotation of the
joint error costs at most the first jet of the common-coordinate map. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter LiftUncutSmoothProof LiftPushforward LiftFlatScore
open scoped Matrix Topology

noncomputable section

open Classical in
theorem basisDeriv_local_bound {X : Type} [Fintype X] {n : ℕ} (a : LiftLabel X n)
    (q : Config X n) (F : Config X n → ℝ) (G : (X → Amb n) → ℝ)
    (he : ∀ᶠ v in 𝓝 q, G (ambientConfig v) = F v)
    (hG : ContDiffAt ℝ 1 G (ambientConfig q))
    (B : ℝ) (hB : ‖fderiv ℝ G (ambientConfig q)‖ ≤ B) :
    |liftBasisDeriv a F q| ≤ B := by
  classical
  let w : LocWord X n := [(a.1, planeGenerator a.2)]
  have hw : w.IsUnit := by
    intro b hb
    simp only [w,List.mem_singleton] at hb
    subst b
    exact LiftGrowth.plane_unit a.2
  have h := local_ambient_word w hw q G F he
  unfold liftBasisDeriv
  change |locWordDeriv w F q| ≤ _
  rw [h, LocNear.ambient_word_jet w hw q _ G (fun _ => rfl) (by exact hG)]
  change ‖fderiv ℝ G (ambientConfig q)
    (siteGenerator a.1 (planeGenerator a.2) (ambientConfig q))‖ ≤ B
  have hv : ‖siteGenerator a.1 (planeGenerator a.2) (ambientConfig q)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro x
    by_cases hx : x = a.1
    · subst x
      simp only [siteGenerator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
        Pi.single_eq_same, ContinuousLinearMap.proj_apply]
      exact ((planeGenerator a.2).le_opNorm (q a.1)).trans (by
        rw [show ‖(q a.1 : Amb n)‖ = 1 by simp, mul_one]
        exact (LiftGrowth.plane_unit a.2).2)
    · simp [siteGenerator,hx]
  exact ((fderiv ℝ G (ambientConfig q)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hB)

section Joint

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

omit [Fintype X] [Fintype Y] in
private theorem ambient_sum (q : Config X n) (V : Config Y n) :
    ambientConfig (Sum.elim q V) = Sum.elim (ambientConfig q) (ambientConfig V) := by
  funext i
  cases i <;> rfl

private theorem left_slice_deriv (V : Config Y n) (u : X → Amb n) :
    ∃ L : (X → Amb n) →L[ℝ] (X ⊕ Y → Amb n),
      ‖L‖ ≤ 1 ∧ HasFDerivAt (fun v => Sum.elim v (ambientConfig V)) L u := by
  let L : (X → Amb n) →L[ℝ] (X ⊕ Y → Amb n) :=
    ContinuousLinearMap.pi fun i => match i with
      | .inl x => ContinuousLinearMap.proj x
      | .inr _ => 0
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    cases i with
    | inl x => exact norm_le_pi_norm u x
    | inr y => change ‖(0 : Amb n)‖ ≤ ‖u‖; simp
  refine ⟨L,hL,?_⟩
  have he : (fun v : X → Amb n => Sum.elim v (ambientConfig V)) =
      fun v => L v + Sum.elim (0 : X → Amb n) (ambientConfig V) := by
    funext v i
    cases i with
    | inl x => change v x = v x + 0; simp
    | inr y => change (V y : Amb n) = 0 + (V y : Amb n); simp
  rw [he]
  exact L.hasFDerivAt.add_const _

private theorem right_slice_deriv (q : Config X n) (u : Y → Amb n) :
    ∃ L : (Y → Amb n) →L[ℝ] (X ⊕ Y → Amb n),
      ‖L‖ ≤ 1 ∧ HasFDerivAt (fun v => Sum.elim (ambientConfig q) v) L u := by
  let L : (Y → Amb n) →L[ℝ] (X ⊕ Y → Amb n) :=
    ContinuousLinearMap.pi fun i => match i with
      | .inl _ => 0
      | .inr y => ContinuousLinearMap.proj y
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    cases i with
    | inl x => change ‖(0 : Amb n)‖ ≤ ‖u‖; simp
    | inr y => exact norm_le_pi_norm u y
  refine ⟨L,hL,?_⟩
  have he : (fun v : Y → Amb n => Sum.elim (ambientConfig q) v) =
      fun v => L v + Sum.elim (ambientConfig q) (0 : Y → Amb n) := by
    funext v i
    cases i with
    | inl x => change (q x : Amb n) = 0 + (q x : Amb n); simp
    | inr y => change v y = v y + 0; simp
  rw [he]
  exact L.hasFDerivAt.add_const _

theorem joint_left_bound (q : Config X n) (V : Config Y n) (a : LiftLabel X n)
    (F : Config X n → Config Y n → ℝ) (G : (X ⊕ Y → Amb n) → ℝ)
    (he : ∀ᶠ v in 𝓝 (Sum.elim q V),
      G (ambientConfig v) = F (v ∘ Sum.inl) (v ∘ Sum.inr))
    (hG : ContDiffAt ℝ 1 G (ambientConfig (Sum.elim q V))) (B : ℝ)
    (hB : ‖fderiv ℝ G (ambientConfig (Sum.elim q V))‖ ≤ B) :
    |liftBasisDeriv a (fun r => F r V) q| ≤ B := by
  let g (u : X → Amb n) := G (Sum.elim u (ambientConfig V))
  have ht : Continuous (fun r : Config X n => Sum.elim r V) := by
    apply continuous_pi
    intro i
    cases i with
    | inl x => exact continuous_apply x
    | inr y => exact continuous_const
  have he' : ∀ᶠ r in 𝓝 q, g (ambientConfig r) = F r V :=
    by
      filter_upwards [ht.continuousAt.tendsto.eventually he] with r hr
      rw [ambient_sum] at hr
      exact hr
  obtain ⟨L,hL,hd⟩ := left_slice_deriv V (ambientConfig q)
  have hslice : ContDiff ℝ 1 (fun u : X → Amb n => Sum.elim u (ambientConfig V)) := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl x => exact (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n).contDiff
    | inr y => exact contDiff_const
  rw [ambient_sum] at hG hB
  refine basisDeriv_local_bound a q _ g he' (hG.comp (ambientConfig q) hslice.contDiffAt) B ?_
  have he := (hG.differentiableAt (by norm_num)).hasFDerivAt.comp (ambientConfig q) hd
  change HasFDerivAt g _ _ at he
  rw [he.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hL).trans hB)

theorem joint_right_bound (q : Config X n) (V : Config Y n) (a : LiftLabel Y n)
    (F : Config X n → Config Y n → ℝ) (G : (X ⊕ Y → Amb n) → ℝ)
    (he : ∀ᶠ v in 𝓝 (Sum.elim q V),
      G (ambientConfig v) = F (v ∘ Sum.inl) (v ∘ Sum.inr))
    (hG : ContDiffAt ℝ 1 G (ambientConfig (Sum.elim q V))) (B : ℝ)
    (hB : ‖fderiv ℝ G (ambientConfig (Sum.elim q V))‖ ≤ B) :
    |liftBasisDeriv a (F q) V| ≤ B := by
  let g (u : Y → Amb n) := G (Sum.elim (ambientConfig q) u)
  have ht : Continuous (fun r : Config Y n => Sum.elim q r) := by
    apply continuous_pi
    intro i
    cases i with
    | inl x => exact continuous_const
    | inr y => exact continuous_apply y
  have he' : ∀ᶠ r in 𝓝 V, g (ambientConfig r) = F q r :=
    by
      filter_upwards [ht.continuousAt.tendsto.eventually he] with r hr
      rw [ambient_sum] at hr
      exact hr
  obtain ⟨L,hL,hd⟩ := right_slice_deriv q (ambientConfig V)
  have hslice : ContDiff ℝ 1 (fun u : Y → Amb n => Sum.elim (ambientConfig q) u) := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl x => exact contDiff_const
    | inr y => exact (ContinuousLinearMap.proj y : (Y → Amb n) →L[ℝ] Amb n).contDiff
  rw [ambient_sum] at hG hB
  refine basisDeriv_local_bound a V _ g he' (hG.comp (ambientConfig V) hslice.contDiffAt) B ?_
  have he := (hG.differentiableAt (by norm_num)).hasFDerivAt.comp (ambientConfig V) hd
  change HasFDerivAt g _ _ at he
  rw [he.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hL).trans hB)

end Joint

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem physicalError_bounds (hn : 3 ≤ n) (hr : ChartReady D)
    (S : ChartScale D.chart) (hsize : (n+1 : ℝ) ≤ Real.log D.strength)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (V : Config (Coarse D) n) (hV : D.chart.IsCoherent e V)
    (z : D.InputCoord → ℝ)
    (hz : ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ ≤ Real.log D.strength ^ 55)
    (α : LiftLabel (Coarse D) n) (B K : ℝ)
    (hj : LiftJetLe 1 (D.commonBox 55) B (commonError D e α))
    (hcoord : LiftFlatScore.JetAt 1 (ambientCoords D e)
      (ambientConfig (Sum.elim (D.chart.read V z) V)) K) :
    let q := D.chart.read V z
    |physicalError D α q V| ≤ B ∧
      (∀ a : LiftLabel (Fine D) n,
        |liftBasisDeriv a (fun r => physicalError D α r V) q| ≤ B*K) ∧
      (∀ a : LiftLabel (Coarse D) n,
        |liftBasisDeriv a (physicalError D α q) V| ≤ B*K) := by
  intro q
  let v : Config (JointSite D) n := Sum.elim q V
  let u := ambientConfig v
  let p : D.CommonCoords := (ambientOutput D e u, (D.chart.commonFrame e V)ᵀ *ᵥ z)
  have ⟨hp,hread,hcoh⟩ := common_point D e V hV hr S hsize z hz
  change p ∈ D.commonBox 55 at hp
  change D.commonRead e p = (q,V) at hread
  have hvalue := hj.2 0 (by decide) p hp
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, commonError, hread] at hvalue
  refine ⟨hvalue, ?_⟩
  have hsmooth : ContDiffAt ℝ 1 (commonError D e α) p := by
    apply commonError_smooth D hn hr hc hcC hl hupper hspec e p hp.1 _ α
    rw [hread]
    exact hcoh
  let δ := p.2 - ambientInput D e u
  let Cmap := fun u' : AmbientPair D => ambientCoords D e u' + (0,δ)
  have hbase : Cmap u = p := by
    ext
    · simp [Cmap, ambientCoords, p]
    · simp [Cmap, ambientCoords, δ]
  have hCmap : ContDiffAt ℝ 1 Cmap u := hcoord.smooth.add contDiffAt_const
  let G := commonError D e α ∘ Cmap
  have hG : ContDiffAt ℝ 1 G u := by
    exact (show ContDiffAt ℝ 1 (commonError D e α) (Cmap u) by rwa [hbase]).comp u hCmap
  have hD : ‖fderiv ℝ G u‖ ≤ B*K := by
    have hD₁ := hj.2 1 le_rfl p hp
    have hD₂ := hcoord.norm_le 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hD₁ hD₂
    have hC : fderiv ℝ Cmap u = fderiv ℝ (ambientCoords D e) u := by
      unfold Cmap
      exact fderiv_add_const _
    have hh := hsmooth.differentiableAt (by norm_num)
    rw [show G = commonError D e α ∘ Cmap from rfl,
      fderiv_comp u (show DifferentiableAt ℝ (commonError D e α) (Cmap u) by rwa [hbase])
        (hCmap.differentiableAt (by norm_num)), hbase, hC]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hD₁ hD₂
      (norm_nonneg _) ((norm_nonneg _).trans hD₁))
  have he : ∀ᶠ w in 𝓝 v, G (ambientConfig w) =
      physicalError D α (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    filter_upwards [shifted_readback_at D e S hr hsize V hV z hz] with w hw
    change physicalError D α (D.commonRead e (Cmap (ambientConfig w))).1
      (D.commonRead e (Cmap (ambientConfig w))).2 = _
    have hC : Cmap (ambientConfig w) =
        (ambientOutput D e (ambientConfig w), ambientInput D e (ambientConfig w) + δ) := by
      simp [Cmap, ambientCoords]
    rw [hC, hw]
  exact ⟨fun a => joint_left_bound q V a (physicalError D α) G he hG (B*K) hD,
    fun a => joint_right_bound q V a (physicalError D α) G he hG (B*K) hD⟩

end

end SigmaModel.PinSourceDivergenceProof

