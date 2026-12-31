module

public import SigmaModel.Statements.Cal.Entropy
public import SigmaModel.Proofs.Cal.EntropyTransfer.Forward
public import SigmaModel.Proofs.Cal.EntropyTransfer.Bounds

/-!
# `CalEntropyChordTransfer`, P2:L4803–4813
At a noisy forward step the restored laws of a window are images of the input laws under a kernel
which is Lipschitz on the support of the input, so any coupling of the input windows gives a bound
by its mean maximum chord cost.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

namespace CalEntropyChordTransfer

open Compact Stiff Cal CalEntropyTransfer

/-- The distance of the images of the two marginals of a coupling under a kernel which is
Lipschitz on a closed set carrying both marginals, P2:L4809–4813. -/
theorem tv_le_coupling {X Z : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Z] (κ : Kernel X Z) [IsMarkovKernel κ]
    (π : Measure (X × X)) [IsProbabilityMeasure π] (F : Set X)
    (h1 : (π.map Prod.fst) Fᶜ = 0) (h2 : (π.map Prod.snd) Fᶜ = 0)
    {d : X × X → ℝ} (hd : Integrable d π) (hd0 : ∀ z, 0 ≤ d z) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x ∈ F, ∀ y ∈ F, (Bg.tv (κ x) (κ y)).toReal ≤ C * d (x, y)) :
    (Bg.tv (κ ∘ₘ π.map Prod.fst) (κ ∘ₘ π.map Prod.snd)).toReal ≤ C * ∫ z, d z ∂π := by
  have hcomp : ∀ f : X × X → X, ∀ hf : Measurable f,
      κ ∘ₘ π.map f = κ.comap f hf ∘ₘ π := by
    intro f hf
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [Measure.lintegral_bind κ.aemeasurable hg.aemeasurable,
      Measure.lintegral_bind (κ.comap f hf).aemeasurable hg.aemeasurable,
      lintegral_map hg.lintegral_kernel hf]
    rfl
  have hmix := (EntropyMixtureTV.proof (X × X) Z π π (κ.comap Prod.fst measurable_fst)
    (κ.comap Prod.snd measurable_snd)).1
  rw [← hcomp Prod.fst measurable_fst, ← hcomp Prod.snd measurable_snd] at hmix
  have hae1 : ∀ᵐ z ∂π, z.1 ∈ F :=
    ae_of_ae_map measurable_fst.aemeasurable (ae_iff.mpr h1)
  have hae2 : ∀ᵐ z ∂π, z.2 ∈ F :=
    ae_of_ae_map measurable_snd.aemeasurable (ae_iff.mpr h2)
  have hle : Bg.tv (κ ∘ₘ π.map Prod.fst) (κ ∘ₘ π.map Prod.snd) ≤
      ENNReal.ofReal (C * ∫ z, d z ∂π) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hd.const_mul C)
      (Filter.Eventually.of_forall fun z => mul_nonneg hC (hd0 z))]
    refine hmix.trans (lintegral_mono_ae ?_)
    filter_upwards [hae1, hae2] with z hz1 hz2
    rw [Kernel.comap_apply, Kernel.comap_apply,
      ← ENNReal.ofReal_toReal (tv_ne_top (κ z.1) (κ z.2))]
    exact ENNReal.ofReal_le_ofReal (hlip _ hz1 _ hz2)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (integral_nonneg hd0)) hle

theorem lift_bind_mk {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X]
    [MeasurableSpace Y] (κ : Kernel U X) [IsMarkovKernel κ] (μ : Measure U) (y : Y) :
    lift κ ∘ₘ μ.map (Prod.mk y) = (κ ∘ₘ μ).map (Prod.mk y) := by
  have hm : Measurable (Prod.mk y : X → Y × X) := measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind (lift κ).aemeasurable hg.aemeasurable,
    lintegral_map hg.lintegral_kernel measurable_prodMk_left, lintegral_map hg hm,
    Measure.lintegral_bind κ.aemeasurable (show AEMeasurable (fun x => g (y, x)) (κ ∘ₘ μ) from
      (hg.comp hm).aemeasurable)]
  refine lintegral_congr fun u => ?_
  rw [lift_apply, lintegral_map hg hm]

end CalEntropyChordTransfer

open Compact Stiff Cal CalEntropyTransfer CalEntropyChordTransfer

/-- u.cal.entropy, the noisy forward step with an arbitrary coupling of the input windows,
P2:L4803–4813, from the restricted forward coupling. -/
theorem CalEntropyChordTransfer.proof_of (fwd : CalRestrictedForward.Stmt) :
    CalEntropyChordTransfer.Stmt := by
  refine Cal.forLargeRules_mono ?_ (forward_mean.{0, 0} fwd)
  rintro r - ⟨H₀, hH₀, h⟩
  refine ⟨H₀, hH₀, fun H hH k diam mult => ?_⟩
  obtain ⟨c, hc, s₀, hs₀, h⟩ := h H hH k diam mult
  refine ⟨max 4 (Real.exp (c * s₀)), c, lt_max_of_lt_left four_pos, hc, fun radius hrad => ?_⟩
  by_cases hbig : s₀ ≤ radius
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro s hs D _ E hE i _ tr m hm A _ T S _ _ _ _ _ _ B input out π _
    have hsum : (∑ a : Fin m, (Bg.tv (T.map (out a)) (S.map (out a))).toReal) / m ≤ 1 := by
      refine mean_tv_le_one hm _ _ (fun a => ?_) (fun a => ?_) <;>
        exact isProbabilityMeasure_map' _
          ((measurable_restrictField _).comp (measurable_level i.succ))
    have htriv := one_le_exp_term (C := max 4 (Real.exp (c * s₀))) hc.le
      (le_max_right _ _) (Nat.le_of_lt (not_le.mp hbig))
    have h0 : 0 ≤ 1 * (∑ a : Fin m, ∫ z, ⨆ x : B a, ‖(z.1 x : Amb s.n) - (z.2 x : Amb s.n)‖
        ∂π a) / m :=
      div_nonneg (mul_nonneg zero_le_one (Finset.sum_nonneg fun a _ =>
        integral_nonneg fun z => Real.iSup_nonneg fun _ => norm_nonneg _)) (Nat.cast_nonneg _)
    refine (hsum.trans htriv).trans ?_
    exact (le_add_of_nonneg_left h0).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  obtain ⟨Cf, hCf, N, h⟩ := h radius hbig
  refine ⟨max Cf (8 * N), lt_max_of_lt_left hCf, ?_⟩
  intro s hs D hHs E hE i hdepth tr m hm A hA T S hT hS hTac hSac hTkl hSkl B input out π hπ
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have htarget : depth tr.target ≤ k := by
    refine le_trans ?_ hdepth
    change s.J - (i.val + 1) ≤ s.J - i.val
    omega
  have hin : Measurable (tr.input E) := measurable_transitionInput hE tr
  have hres : Measurable (tr.result E) := measurable_transitionResult hE tr
  have : Nonempty (Sph s.n) := nonempty_spin hs
  have hio : Measurable (fun z => (tr.input E z, tr.result E z)) := hin.prodMk hres
  have := isProbabilityMeasure_map' E.P hio
  obtain ⟨K0, hK0m, hK0⟩ : ∃ K0 : Kernel (Level s true tr.source) (Level s true tr.target),
      IsMarkovKernel K0 ∧ E.P.map (fun z => (tr.input E z, tr.result E z)) =
        E.P.map (tr.input E) ⊗ₘ K0.comap id measurable_id := by
    refine ⟨(E.P.map (fun z => (tr.input E z, tr.result E z))).condKernel, inferInstance, ?_⟩
    have hfst : (E.P.map (fun z => (tr.input E z, tr.result E z))).fst = E.P.map (tr.input E) := by
      change (E.P.map (fun z => (tr.input E z, tr.result E z))).map Prod.fst = _
      rw [Measure.map_map measurable_fst hio]
      rfl
    rw [Kernel.comap_id, ← hfst]
    exact (Measure.disintegrate _ _).symm
  have hsup : ∀ a, Measurable (fun z : Config (B a) s.n × Config (B a) s.n =>
      ⨆ x : B a, ‖(z.1 x : Amb s.n) - (z.2 x : Amb s.n)‖) := fun a =>
    Measurable.iSup fun x => ((measurable_subtype_coe.comp
      ((measurable_pi_apply x).comp measurable_fst)).sub
      (measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_snd))).norm
  have hmean := h s hs D hHs E hE tr trivial hdepth htarget m A hA
    (Level s true tr.source) (tr.input E) id hin measurable_id (fun _ => rfl) K0 hK0
    (fun _ => Unit) (fun _ _ => ()) (fun _ => measurable_const) T S hT hS hTkl hSkl
    (fun a => Cf * ∫ z, ⨆ x : B a, ‖(z.1 x : Amb s.n) - (z.2 x : Amb s.n)‖ ∂π a)
    (fun a κ hκ hlip => by
      obtain ⟨hπp, hπ1, hπ2⟩ := hπ a
      have hu : Measurable (input a) := (measurable_restrictField _).comp hin
      have key : ∀ R : Measure (Run s true), IsProbabilityMeasure R →
          lift κ ∘ₘ R.map (fun z => ((), input a z)) = (κ ∘ₘ R.map (input a)).map (Prod.mk ()) := by
        intro R _
        rw [← lift_bind_mk, Measure.map_map measurable_prodMk_left hu]
        rfl
      change (Bg.tv (lift κ ∘ₘ T.map (fun z => ((), input a z)))
        (lift κ ∘ₘ S.map (fun z => ((), input a z)))).toReal ≤ _
      rw [key T hT, key S hS]
      have := isProbabilityMeasure_map' T hu
      have := isProbabilityMeasure_map' S hu
      refine le_trans (ENNReal.toReal_mono (tv_ne_top _ _)
        (Bg.TotalVariation.map _ _ measurable_prodMk_left)) ?_
      rw [← hπ1, ← hπ2]
      -- the support of the input windows
      let F := restrictField (B a) '' levelSupport D r.t true i.castSucc
      have hF : IsClosed F := by
        have hc : Continuous (restrictField (B a) :
            Level s true i.castSucc → Config (B a) s.n) :=
          continuous_pi fun x => continuous_apply x.val
        have hsupp : IsClosed (levelSupport D r.t true i.castSucc) := by
          unfold levelSupport
          exact isClosed_closure
        exact (hsupp.isCompact.image hc).isClosed
      have hnull : ∀ R : Measure (Run s true), R ≪ E.P → (R.map (input a)) Fᶜ = 0 := by
        intro R hR
        rw [Measure.map_apply hu hF.measurableSet.compl]
        have h0 : E.P (Run.v i.castSucc ⁻¹' (levelSupport D r.t true i.castSucc)ᶜ) = 0 := by
          refine le_antisymm ?_ zero_le
          rw [← hE.2.2.2.2.2.2.2.2.1 i.castSucc]
          exact Measure.le_map_apply (measurable_level _).aemeasurable _
        refine measure_mono_null (fun z hz => ?_) (hR h0)
        exact fun hmem => hz ⟨_, hmem, rfl⟩
      refine tv_le_coupling κ (π a) F (hπ1 ▸ hnull T hTac)
        (hπ2 ▸ hnull S hSac) ?_ (fun z => Real.iSup_nonneg fun _ => norm_nonneg _) hCf.le ?_
      · refine Integrable.of_bound (hsup a).aestronglyMeasurable 2
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
        refine Real.iSup_le (fun x => (norm_sub_le _ _).trans ?_) zero_le_two
        rw [mem_sphere_zero_iff_norm.mp (z.1 x).2, mem_sphere_zero_iff_norm.mp (z.2 x).2]
        norm_num
      · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
        exact hlip i rfl v hv v' hv')
  have hout : ∀ a, Measurable (out a) := fun a =>
    (measurable_restrictField _).comp (measurable_level i.succ)
  have hle : ∑ a : Fin m, (Bg.tv (T.map (out a)) (S.map (out a))).toReal ≤
      ∑ a : Fin m, (Bg.tv (T.map (fun z => ((), out a z)))
        (S.map (fun z => ((), out a z)))).toReal := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hm' : Measurable (fun z => ((), out a z)) := measurable_const.prodMk (hout a)
    have := isProbabilityMeasure_map' T hm'
    have := isProbabilityMeasure_map' S hm'
    refine ENNReal.toReal_mono (tv_ne_top _ _) ?_
    have hsnd : ∀ R : Measure (Run s true),
        R.map (out a) = (R.map (fun z => ((), out a z))).map Prod.snd := by
      intro R
      rw [Measure.map_map measurable_snd hm']
      rfl
    rw [hsnd T, hsnd S]
    exact Bg.TotalVariation.map _ _ measurable_snd
  rw [← Finset.mul_sum] at hmean
  exact chord_final hm (Finset.sum_nonneg fun a _ =>
      integral_nonneg fun z => Real.iSup_nonneg fun _ => norm_nonneg _)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (le_max_left Cf (8 * N)) (le_max_right _ _)
    (le_max_left 4 (Real.exp (c * s₀))) (Real.exp_pos (-c * radius)).le (hle.trans hmean)

end SigmaModel
