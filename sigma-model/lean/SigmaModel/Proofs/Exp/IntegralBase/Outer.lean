module

public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
public import SigmaModel.Proofs.Obs.Jets.SpinJetOfRotationDeriv
public import SigmaModel.Proofs.Bg.Gauss.Charts.Bound
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-! Integration over the fixed spins in SelectionIntegralBase, L1485–L1491 and L1514. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set MeasureTheory Bg ObsJets
open scoped Matrix

open Classical in
private noncomputable def asConfig {ι : Type} {n : ℕ} (V : Config ι n)
    (p : ι → Amb n) : Config ι n := fun i =>
  if h : p i ∈ Metric.sphere (0 : Amb n) 1 then ⟨p i,h⟩ else V i

private theorem asConfig_coe {ι : Type} {n : ℕ} (V V' : Config ι n) :
    asConfig V (fun i => (V' i : Amb n)) = V' := by
  classical
  funext i
  simp [asConfig]

private theorem ambient_real_jet {ι : Type} [Fintype ι] {n r : ℕ}
    {u B : ℝ} (hu : 0 < u) {V : Config ι n} {f : Config ι n → ℝ}
    (h : JetAt r u f V B) (V₀ : Config ι n) :
    let F := f ∘ asConfig V₀
    ContDiffAt ℝ r (F ∘ moveSpins (fun _ => u) V) 0 ∧
      ∀ m ≤ r, ∀ A : Fin m → ι → Skew n,
        (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
          |iteratedFDeriv ℝ m (fun z => F (fun i => (rotateSpins A z V i : Amb n))) 0
            (fun j => Pi.single j 1)| ≤ B := by
  intro F
  refine ⟨(AmbientSmooth.proof r (fun _ => u) V F (fun _ => hu)).2 ?_, ?_⟩
  · intro j A
    simpa [F, Function.comp_def, asConfig_coe] using h.1 j A
  · intro m hm A hA
    simpa [F, Function.comp_def, asConfig_coe, Real.norm_eq_abs] using h.2 m hm A hA

private theorem chart_spec {ι : Type} [Fintype ι] {n j : ℕ} (u : ℝ) (hu : 0 < u)
    (V : Config ι n) (A : Fin j → ι → Skew n) :
    ∃ T : (Fin j → ℝ) → ι → Amb n, T 0 = 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) T 0 ∧
      ∀ᶠ z in nhds 0, moveSpins (fun _ => u) V (T z) =
        fun i => (rotateSpins A z V i : Amb n) := by
  let B := fun i => parameterGenerator (fun j => A j i) u⁻¹
  let T := fun z i => rotationChart u (V i) (B i) z
  refine ⟨T, funext fun i => rotationChart_zero _ _ _, contDiffAt_pi.mpr fun i =>
    rotationChart_smooth _ _ _, ?_⟩
  have h (i : ι) := rotationChart_spec hu (V i) (B i)
    (parameterGenerator_skew (fun j => A j i) _)
  filter_upwards [Filter.eventually_all.mpr h] with z hz
  funext i
  change normalizeVector ((V i : Amb n) + u • T z i) = _
  rw [hz i, rotateSpins_ambient, rotated]
  dsimp only [B]
  rw [parameterGenerator_apply, Finset.smul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, mul_left_comm, mul_inv_cancel₀ hu.ne', mul_one]

private theorem chart_local_bound {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : E → V} {r : ℕ}
    (hT : ContDiffAt ℝ (⊤ : ℕ∞) T 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in nhds 0,
      ContDiffAt ℝ r T z ∧ ∀ k ≤ r, ‖iteratedFDeriv ℝ k T z‖ ≤ D := by
  have h (k : ℕ) : ∀ᶠ z in nhds 0, ‖iteratedFDeriv ℝ k T z‖ <
      ‖iteratedFDeriv ℝ k T 0‖ + 1 := by
    exact (hT.continuousAt_iteratedFDeriv (by simp)).norm.eventually_lt
      continuousAt_const (by linarith)
  let D := 1 + ∑ k ∈ Finset.range (r+1), ‖iteratedFDeriv ℝ k T 0‖
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  filter_upwards [(hT.of_le (show (r : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp),
    (eventually_all_finset
    (Finset.range (r+1))).mpr fun k _ => h k] with z hz hz'
  refine ⟨hz, fun k hk => (hz' k (Finset.mem_range.mpr (by omega))).le.trans ?_⟩
  dsimp [D]
  linarith [Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k T 0‖)
    (fun _ _ => norm_nonneg _) (show k ∈ Finset.range (r+1) from Finset.mem_range.mpr (by omega))]

private theorem uniform_real_domination {ι Ω : Type} [Fintype ι] {n j r : ℕ}
    (u B : ℝ) (hu : 0 < u) (hB : 0 ≤ B)
    (V : Config ι n) (A : Fin j → ι → Skew n)
    (f : Ω → Config ι n → ℝ) (Good : Config ι n → Prop)
    (hgood : ∀ᶠ z in nhds 0, Good (rotateSpins A z V))
    (h : ∀ p, Good p → ∀ η, JetAt r u (f η) p B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in nhds 0,
      ∀ η, ContDiffAt ℝ r (fun y => f η (rotateSpins A y V)) z ∧
        ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun y => f η (rotateSpins A y V)) z‖ ≤ D := by
  obtain ⟨T,hT0,hT,he⟩ := chart_spec u hu V A
  obtain ⟨D,hD,hD'⟩ := chart_local_bound (r := r) hT
  obtain ⟨C,hC,hrot⟩ := SpinJetOfRotationDeriv.proof r
  obtain ⟨C',hC',hchart⟩ := SpinJetChartBound.proof r
  obtain ⟨C'',hC'',hcomp⟩ := JetNormComp.proof r
  let K := max 1 u
  have hK : 1 ≤ K := le_max_left _ _
  let E := C' * (1 + 1 * K ^ r) ^ r * (C * K ^ r * B)
  let N := C'' * E * (1 + (r + 1 : ℕ) * D) ^ r
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hs : ∀ᶠ z in nhds 0, ‖u • T z‖ < 1/2 := by
    have hs' : ContinuousAt (fun z : Fin j → ℝ => ‖u • T z‖) 0 :=
      ((continuousAt_const (y := u)).smul hT.continuousAt).norm
    exact hs'.eventually_lt continuousAt_const (by simp [hT0])
  refine ⟨r.factorial * N, by positivity, ?_⟩
  have he' : ∀ᶠ z in nhds 0, ∀ᶠ y in nhds z,
      moveSpins (fun _ => u) V (T y) = fun i => (rotateSpins A y V i : Amb n) :=
    by
      obtain ⟨U,hU,hopen,h0⟩ := mem_nhds_iff.mp he
      filter_upwards [hopen.mem_nhds h0] with z hz
      filter_upwards [hopen.mem_nhds hz] with y hy
      exact hU hy
  filter_upwards [he,he',hs,hD',hgood] with z hz hz' hsz hd hg η
  let p := rotateSpins A z V
  let F := f η ∘ asConfig V
  have hj := ambient_real_jet hu (h p hg η) V
  have hspin := hrot (fun _ => u) K B p F hK
    (fun _ => ⟨hu,le_max_right _ _⟩) hj.1 hj.2
  have hc := hchart V p (fun _ => u) (fun _ => u) (T z) F 1 K
    zero_le_one hK (fun i => ⟨hu,by rw [abs_of_pos hu,one_mul], by
      rw [abs_of_pos hu]; exact le_max_right _ _, by
      exact (norm_le_pi_norm (u • T z) i).trans hsz.le⟩)
    (fun i => (congrFun hz i).symm) hj.1
  have hjet : jetNorm r (F ∘ moveSpins (fun _ => u) V) (T z) ≤ E :=
    hc.2.trans (mul_le_mul_of_nonneg_left hspin (by positivity))
  have htranslated : jetNorm r (fun y => T y - T z) z ≤ (r + 1 : ℕ) * D := by
    apply jet_le_of_derivatives
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      simp [norm_iteratedFDeriv_zero,hD]
    · rw [show (fun y => T y - T z) = T - fun _ => T z from rfl,
        iteratedFDeriv_sub_apply (hd.1.of_le (by exact_mod_cast hk)) contDiffAt_const,
        iteratedFDeriv_const_of_ne hk0,Pi.zero_apply,sub_zero]
      exact hd.2 k hk
  have hcomp' := hcomp T (F ∘ moveSpins (fun _ => u) V) z hd.1 hc.1
  have hbound : jetNorm r ((F ∘ moveSpins (fun _ => u) V) ∘ T) z ≤ N :=
    hcomp'.trans (by
      have hjn : 0 ≤ jetNorm r (fun y => T y - T z) z := by
        unfold jetNorm jetNormOver
        positivity
      dsimp [N]
      gcongr)
  have hfun : ((F ∘ moveSpins (fun _ => u) V) ∘ T) =ᶠ[nhds z]
      fun y => f η (rotateSpins A y V) := by
    filter_upwards [hz'] with y hy
    simp only [Function.comp_apply,hy,F,asConfig_coe]
  refine ⟨(hc.1.comp z hd.1).congr_of_eventuallyEq hfun.symm, fun k hk => ?_⟩
  rw [← (hfun.iteratedFDeriv ℝ k).eq_of_nhds]
  refine (norm_iterated_le_jet hk _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hN)

private theorem jet_projection {ι 𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {u B : ℝ}
    (V : Config ι n) (f : Config ι n → 𝕜) (h : JetAt r u f V B)
    (L : 𝕜 →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) : JetAt r u (L ∘ f) V B := by
  refine ⟨fun j A => L.contDiff.contDiffAt.comp 0 (h.1 j A), ?_⟩
  intro j hj A hA
  change ‖iteratedFDeriv ℝ j (L ∘ fun z => f (rotateSpins A z V)) 0
      (fun i => Pi.single i 1)‖ ≤ B
  rw [L.iteratedFDeriv_comp_left (h.1 j A) (by exact_mod_cast hj)]
  have hh := hL
    (iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0 (fun i => Pi.single i 1))
  change ‖L (iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0
    (fun i => Pi.single i 1))‖ ≤ B
  simpa only [Real.norm_eq_abs] using hh.trans (h.2 j hj A hA)

private theorem norm_from_parts {𝕜 : Type} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  have hsq : ‖z‖ ^ 2 = |RCLike.re z| ^ 2 + |RCLike.im z| ^ 2 := by
    rw [sq_abs,sq_abs,RCLike.norm_sq_eq_def]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [mul_nonneg (abs_nonneg (RCLike.re z)) (abs_nonneg (RCLike.im z))]

private theorem parts_domination {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (f : E → 𝕜) (z : E) (D E' : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E')
    (hr : ContDiffAt ℝ r (RCLike.reCLM ∘ f) z)
    (hi : ContDiffAt ℝ r (RCLike.imCLM ∘ f) z)
    (hb : ∀ k ≤ r, ‖iteratedFDeriv ℝ k (RCLike.reCLM ∘ f) z‖ ≤ D)
    (hb' : ∀ k ≤ r, ‖iteratedFDeriv ℝ k (RCLike.imCLM ∘ f) z‖ ≤ E') :
    ContDiffAt ℝ r f z ∧ ∀ k ≤ r, ‖iteratedFDeriv ℝ k f z‖ ≤ D + E' := by
  have hs : ContDiffAt ℝ r f z := by
    have he : f = fun y => (RCLike.reCLM (f y) : 𝕜) +
        (RCLike.imCLM (f y) : 𝕜) * RCLike.I := funext fun y => (RCLike.re_add_im (f y)).symm
    rw [he]
    exact (((RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).toContinuousLinearMap.contDiff.contDiffAt.comp z hr).add
      (((RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).toContinuousLinearMap.contDiff.contDiffAt.comp z hi).mul
        contDiffAt_const))
  refine ⟨hs, fun k hk => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound (add_nonneg hD hE)
  intro v
  have hre := DFunLike.congr_fun (RCLike.reCLM.iteratedFDeriv_comp_left hs (by exact_mod_cast hk)) v
  have him := DFunLike.congr_fun (RCLike.imCLM.iteratedFDeriv_comp_left hs (by exact_mod_cast hk)) v
  have h1 := (iteratedFDeriv ℝ k (RCLike.reCLM ∘ f) z).le_opNorm v
  have h2 := (iteratedFDeriv ℝ k (RCLike.imCLM ∘ f) z).le_opNorm v
  rw [hre] at h1
  rw [him] at h2
  refine (norm_from_parts _).trans ?_
  rw [add_mul]
  exact add_le_add (h1.trans (mul_le_mul_of_nonneg_right (hb k hk) (by positivity)))
    (h2.trans (mul_le_mul_of_nonneg_right (hb' k hk) (by positivity)))

theorem uniform_domination {ι Ω 𝕜 : Type} [Fintype ι] [RCLike 𝕜] {n j r : ℕ}
    (u B : ℝ) (hu : 0 < u) (hB : 0 ≤ B)
    (V : Config ι n) (A : Fin j → ι → Skew n)
    (f : Ω → Config ι n → 𝕜) (Good : Config ι n → Prop)
    (hgood : ∀ᶠ z in nhds 0, Good (rotateSpins A z V))
    (h : ∀ p, Good p → ∀ η, JetAt r u (f η) p B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in nhds 0,
      ∀ η, ContDiffAt ℝ r (fun y => f η (rotateSpins A y V)) z ∧
        ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun y => f η (rotateSpins A y V)) z‖ ≤ D := by
  obtain ⟨D,hD,hd⟩ := uniform_real_domination u B hu hB V A
    (fun η => RCLike.reCLM ∘ f η) Good hgood
    (fun p hp η => jet_projection p (f η) (h p hp η) _ RCLike.abs_re_le_norm)
  obtain ⟨E,hE,he⟩ := uniform_real_domination u B hu hB V A
    (fun η => RCLike.imCLM ∘ f η) Good hgood
    (fun p hp η => jet_projection p (f η) (h p hp η) _ RCLike.abs_im_le_norm)
  refine ⟨D+E,add_nonneg hD hE,?_⟩
  filter_upwards [hd,he] with z hz hz' η
  exact parts_domination _ z D E hD hE (hz η).1 (hz' η).1 (hz η).2 (hz' η).2

/-- A uniform rotation jet survives integration of an auxiliary probability variable. -/
theorem integral_jet {ι Ω 𝕜 : Type} [Fintype ι] [MeasurableSpace Ω] [RCLike 𝕜]
    {n r : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u B : ℝ) (hu : 0 < u) (hB : 0 ≤ B)
    (V : Config ι n) (f : Ω → Config ι n → 𝕜) (Good : Config ι n → Prop)
    (hgood : ∀ j (A : Fin j → ι → Skew n), ∀ᶠ z in nhds 0, Good (rotateSpins A z V))
    (h : ∀ p, Good p → ∀ η, JetAt r u (f η) p B)
    (hmeas : ∀ p, Good p → Measurable fun η => f η p) :
    JetAt r u (fun p => ∫ η, f η p ∂μ) V B := by
  have hs (j : ℕ) (A : Fin j → ι → Skew n) :
      ContDiffAt ℝ r (fun z => ∫ η, f η (rotateSpins A z V) ∂μ) 0 ∧
      ∀ k ≤ r, Integrable (fun η => iteratedFDeriv ℝ k
        (fun z => f η (rotateSpins A z V)) 0) μ ∧
      iteratedFDeriv ℝ k (fun z => ∫ η, f η (rotateSpins A z V) ∂μ) 0 =
        ∫ η, iteratedFDeriv ℝ k (fun z => f η (rotateSpins A z V)) 0 ∂μ := by
    obtain ⟨D,hD,hd⟩ := uniform_domination u B hu hB V A f Good (hgood j A) h
    obtain ⟨U,hU,hopen,h0⟩ := mem_nhds_iff.mp (hd.and (hgood j A))
    let F := fun (z : Fin j → ℝ) η => f η (rotateSpins A z V)
    have hFD (z : Fin j → ℝ) (hz : z ∈ U) (η : Ω) :
        ContDiffAt ℝ r (F · η) z ∧ ∀ k ≤ r, ‖iteratedFDeriv ℝ k (F · η) z‖ ≤ D :=
      (hU hz).1 η
    have hFD' : ∀ᵐ η ∂μ, ContDiffOn ℝ r (F · η) U ∧
        ∀ z ∈ U, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (F · η) z‖ ≤ D :=
      Filter.Eventually.of_forall fun η => ⟨fun z hz => (hFD z hz η).1.contDiffWithinAt,
        fun z hz => (hFD z hz η).2⟩
    have hm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ :=
      fun z hz => (hmeas _ (hU hz).2).aestronglyMeasurable
    have hp := ParametricIntegralJet.proof μ r U F (fun _ => D) hopen
      (integrable_const D) (IteratedFDerivMeasurable.proof μ r U F hopen hm
        (hFD'.mono fun η hη => hη.1)) hFD'
    exact ⟨hp.1.contDiffAt (hopen.mem_nhds h0), (hp.2 0 h0).1⟩
  refine ⟨fun j A => (hs j A).1, fun j hj A hA => ?_⟩
  obtain ⟨hi,he⟩ := (hs j A).2 j hj
  rw [he,ContinuousMultilinearMap.integral_apply hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hV : Good V := by simpa only [rotate_zero A V] using (hgood j A).self_of_nhds
  have hh (η : Ω) := (h V hV η).2 j hj A hA
  have hi' := ((ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin j => Fin j → ℝ) 𝕜 (fun i => Pi.single i 1)).integrable_comp hi).norm
  exact (integral_mono hi' (integrable_const B) hh).trans_eq (by simp)

end SigmaModel.IntegralBase








