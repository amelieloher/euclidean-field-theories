module

public import SigmaModel.Proofs.FormCalc.Restrict.Fibres
public import SigmaModel.Proofs.Bg.Forms.Fibres.SmoothFormFix

/-! Closed exterior derivatives restrict to the child spins (L4840, L5924–L5927). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.FormCalc.Restrict

open Bg FibreFields

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ} (R : Region n t w)

private theorem approximate (sp : R.Q → ℝ)
    (P : WithLp 2 (FormSp 𝕜 R.ν p × FormSp 𝕜 R.ν (p + 1)))
    (hP : P ∈ extGraph 𝕜 R.ν sp p) :
    ∃ a : ℕ → Smooth 𝕜 R.Q n p,
      Summable (fun k => ‖cls R.ν (a k).val - P.fst‖ ^ 2) ∧
      Summable (fun k => ‖cls R.ν ((a k).ext sp) - P.snd‖ ^ 2) := by
  have hp : P ∈ closure (Set.range (testPair R.ν sp : Smooth 𝕜 R.Q n p → _)) := by
    rw [← extGraph_eq_closure R.ν sp]
    exact hP
  have h (k : ℕ) := Metric.mem_closure_iff.mp hp ((1 / 2 : ℝ) ^ k) (by positivity)
  choose b hb hdist using h
  choose a ha using hb
  have hbound (k : ℕ) : ‖testPair R.ν sp (a k) - P‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
    have hk : ‖testPair R.ν sp (a k) - P‖ ≤ (1 / 2 : ℝ) ^ k := by
      rw [ha]
      simpa only [dist_eq_norm, norm_sub_rev] using (hdist k).le
    have hone : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg (testPair R.ν sp (a k) - P)]
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hprod (k : ℕ) : ‖testPair R.ν sp (a k) - P‖ ^ 2 =
      ‖cls R.ν (a k).val - P.fst‖ ^ 2 + ‖cls R.ν ((a k).ext sp) - P.snd‖ ^ 2 :=
    by
      obtain ⟨hV, hT, _⟩ := testPair_class R.ν sp (a k)
      obtain ⟨hV', hT', _⟩ := (SmoothFormClass.proof 𝕜 R.Q n p (a k) sp).2.2 R.ν
      have heV : (testPair R.ν sp (a k)).fst = cls R.ν (a k).val :=
        Subtype.ext (Lp.ext (hV.trans hV'.symm))
      have heT : (testPair R.ν sp (a k)).snd = cls R.ν ((a k).ext sp) :=
        Subtype.ext (Lp.ext (hT.trans hT'.symm))
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, heV, heT]
  refine ⟨a, ?_, ?_⟩
  · exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      linarith [hprod k, hbound k, sq_nonneg ‖cls R.ν ((a k).ext sp) - P.snd‖]
  · exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      linarith [hprod k, hbound k, sq_nonneg ‖cls R.ν (a k).val - P.fst‖]

private theorem error_summable (W : ℕ → Config R.Q n → Idx R.Q n p → 𝕜)
    (U : Config R.Q n → Idx R.Q n p → 𝕜) (V : ℕ → FormSp 𝕜 R.ν p)
    (v : FormSp 𝕜 R.ν p) (hV : ∀ k, IsClass (V k) (W k)) (hv : IsClass v U)
    (hs : Summable fun k => ‖V k - v‖ ^ 2) :
    Summable fun k => ∫ q,
      ‖restrictArray R.s (arr (W k q)) - restrictArray R.s (arr (U q))‖ ^ 2 ∂R.ν := by
  refine hs.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) fun k => ?_
  have he : (∫ q, ‖arr (W k q) - arr (U q)‖ ^ 2 ∂R.ν) = ‖V k - v‖ ^ 2 := by
    have hsub : IsClass (V k - v) (fun q I => W k q I - U q I) := by
      filter_upwards [Lp.coeFn_sub (V k).val v.val, hV k, hv] with q hq hq' hq''
      change ((V k).val - v.val) q = _
      rw [hq, Pi.sub_apply, show (V k).val q = arr (W k q) from hq',
        show v.val q = arr (U q) from hq'']
      apply PiLp.ext
      intro I
      simp [arr, mul_sub]
    have h := norm_class_lintegral hsub
    have hm : MemLp (fun q => arr (W k q) - arr (U q)) 2 R.ν :=
      ((memLp_congr_ae (hV k)).mp (Lp.memLp (V k).val)).sub
        ((memLp_congr_ae hv).mp (Lp.memLp v.val))
    have ha (q : Config R.Q n) : arr (fun I => W k q I - U q I) =
        arr (W k q) - arr (U q) := by
      ext I
      simp [arr, mul_sub]
    simp_rw [ha] at h
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
      (.of_forall fun _ => sq_nonneg _)] at h
    exact ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)).mp h).symm
  rw [← he]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ?_ (.of_forall fun q => ?_)
  · have hm : MemLp (fun q => arr (W k q) - arr (U q)) 2 R.ν :=
      ((memLp_congr_ae (hV k)).mp (Lp.memLp (V k).val)).sub
        ((memLp_congr_ae hv).mp (Lp.memLp v.val))
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  · rw [← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictArray_le R.s_injective _) 2

theorem Region.ae_restrict_classes_limit (W : ℕ → Config R.Q n → Idx R.Q n p → 𝕜)
    (U : Config R.Q n → Idx R.Q n p → 𝕜) (V : ℕ → FormSp 𝕜 R.ν p)
    (v : FormSp 𝕜 R.ν p) (hW : ∀ k, Measurable (W k)) (hU : Measurable U)
    (hV : ∀ k, IsClass (V k) (W k)) (hv : IsClass v U)
    (hs : Summable fun k => ‖V k - v‖ ^ 2) :
    ∀ᵐ q ∂R.ν, Tendsto (fun k => cls (R.μ q) (R.restrictField (W k) q))
      atTop (𝓝 (cls (R.μ q) (R.restrictField U q))) := by
  let b (k : ℕ) : Config R.Q n → Arr 𝕜 R.Y n p :=
    fun q => restrictArray R.s (arr (W k q))
  let u : Config R.Q n → Arr 𝕜 R.Y n p := fun q => restrictArray R.s (arr (U q))
  have hb (k : ℕ) : Measurable (b k) :=
    (restrictArray R.s).continuous.measurable.comp (continuous_arr.measurable.comp (hW k))
  have hu : Measurable u :=
    (restrictArray R.s).continuous.measurable.comp (continuous_arr.measurable.comp hU)
  have ht := R.ae_limit_fibre b u hb hu (fun k => R.memLp_restrictArray (hV k))
    (R.memLp_restrictArray hv) (error_summable R W U V v hV hv hs)
  filter_upwards [ht, ae_all_iff.2 (fun k => R.ae_class_restrict (hW k) (hV k)),
    R.ae_memLp_restrict hU hv] with q hq hc hm
  have hb' (k : ℕ) (r : Config R.Y n) : b k (R.e q r) =
      arr (R.restrictField (W k) q r) := restrictArray_arr R.s _
  have hu' (r : Config R.Y n) : u (R.e q r) =
      arr (R.restrictField U q r) := restrictArray_arr R.s _
  simp_rw [hb', hu'] at hq
  exact (isClass_tendsto_of_eLpNorm _ _ _ hc hm hq).2

theorem Region.ext_restrict (sp : R.Q → ℝ)
    (V : FormSp 𝕜 R.ν p) (T : FormSp 𝕜 R.ν (p + 1))
    (hG : WithLp.toLp 2 (V,T) ∈ extGraph 𝕜 R.ν sp p)
    (W : Config R.Q n → Idx R.Q n p → 𝕜) (hW : Measurable W) (hV : IsClass V W)
    (D : Config R.Q n → Idx R.Q n (p + 1) → 𝕜) (hD : Measurable D) (hT : IsClass T D) :
    ∀ᵐ q ∂R.ν, WithLp.toLp 2 (cls (R.μ q) (R.restrictField W q),
      cls (R.μ q) (R.restrictField D q)) ∈ extGraph 𝕜 (R.μ q) (sp ∘ R.s) p := by
  obtain ⟨a, ha, hd⟩ := approximate R sp (WithLp.toLp 2 (V,T)) hG
  have hv := R.ae_restrict_classes_limit (fun k => (a k).val) W _ V
    (fun k => (SmoothFormClass.proof 𝕜 R.Q n p (a k) sp).2.1.measurable) hW
    (fun k => ((SmoothFormClass.proof 𝕜 R.Q n p (a k) sp).2.2 R.ν).1) hV ha
  have ht := R.ae_restrict_classes_limit (fun k => (a k).ext sp) D _ T
    (fun k => by rw [← Smooth.val_d]; exact
      (SmoothFormClass.proof 𝕜 R.Q n (p+1) ((a k).d sp) sp).2.1.measurable) hD
    (fun k => ((SmoothFormClass.proof 𝕜 R.Q n p (a k) sp).2.2 R.ν).2.1) hT hd
  filter_upwards [hv, ht] with q hq hq'
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (hq.prodMk_nhds hq'))
  apply Eventually.of_forall
  intro k
  obtain ⟨b, hb, hb'⟩ := SmoothFormFix.proof 𝕜 R.Q R.Y n p R.s R.s_injective q (R.e q)
    (R.e_at q) (R.e_off q) (a k)
  have he : R.restrictField (a k).val q = b.val := by
    funext r I
    change (a k).val (R.e q r) (fun j => (R.s (I j).1, (I j).2)) = b.val r I
    exact (hb r I).symm
  have he' : R.restrictField ((a k).ext sp) q = b.ext (sp ∘ R.s) := by
    funext r I
    change (a k).ext sp (R.e q r) (fun j => (R.s (I j).1, (I j).2)) =
      b.ext (sp ∘ R.s) r I
    exact (hb' sp r I).symm
  change WithLp.toLp 2 (cls (R.μ q) (R.restrictField (a k).val q),
    cls (R.μ q) (R.restrictField ((a k).ext sp) q)) ∈ _
  rw [he, he']
  exact ((SmoothFormClass.proof 𝕜 R.Y n p b (sp ∘ R.s)).2.2 (R.μ q)).2.2

end SigmaModel.FormCalc.Restrict
