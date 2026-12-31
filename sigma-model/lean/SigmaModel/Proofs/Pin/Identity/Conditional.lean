module

public import SigmaModel.Proofs.Pin.Identity.Box
public import SigmaModel.Proofs.Pin.Identity.FibreCore
public import SigmaModel.Proofs.Pin.Identity.Multiplier

/-! Restriction of the microscopic weak identity to the adjoint graph in a box (L4710). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PinIdentity

open FormCalc Bg

variable {n t w : ℕ} [NeZero t] [NeZero w]
variable (β : ℝ) (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "μ" => torusLaw β t w n
local notation "One" => Ω → Idx (Site t w) n 1 → ℝ
local notation "Two" => Ω → Idx (Site t w) n 2 → ℝ

/-- The difference of the two fibre test pairings, evaluated on a full configuration. -/
@[expose] noncomputable def testDifference (F E : One) (V : Two)
    (a : Smooth ℝ Q n 1) (q : Ω) : ℝ :=
  (∑ I : Idx Q n 2, V q (fun j => ((I j).1, (I j).2)) *
    a.ext (fun _ => 1) (Q.restrict q) I) / 2 -
  ∑ I : Idx Q n 1, (F q (fun j => ((I j).1, (I j).2)) -
    E q (fun j => ((I j).1, (I j).2))) * a.val (Q.restrict q) I

private theorem difference_integrable (hn : 0 < n) (F E : One) (V : Two)
    (hF : ∀ I, MemLp (fun q => F q I) 2 μ)
    (hE : ∀ I, MemLp (fun q => E q I) 2 μ)
    (hV : ∀ I, MemLp (fun q => V q I) 2 μ)
    (a : Smooth ℝ Q n 1) : Integrable (testDifference Q F E V a) μ := by
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β t w
  have hc (I : Idx Q n 1) : Continuous (fun q : Ω => a.val (Q.restrict q) I) :=
    (continuous_apply I).comp ((SmoothFormClass.proof ℝ Q n 1 a (fun _ => 1)).2.1.comp
      (continuous_pi fun x => continuous_apply x.val))
  have hd (I : Idx Q n 2) : Continuous (fun q : Ω => a.ext (fun _ => 1) (Q.restrict q) I) := by
    rw [← Smooth.val_d]
    exact (continuous_apply I).comp
      ((SmoothFormClass.proof ℝ Q n 2 (a.d (fun _ => 1)) (fun _ => 1)).2.1.comp
        (continuous_pi fun x => continuous_apply x.val))
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have mul_integrable {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Continuous g) :
      Integrable (fun q => f q * g q) μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact hf.mul_bdd hg.aestronglyMeasurable (.of_forall fun q => hC q trivial)
  unfold testDifference
  apply Integrable.sub
  · apply Integrable.div_const
    exact integrable_finsetSum _ fun I _ => mul_integrable ((hV _).integrable (by norm_num)) (hd I)
  · exact integrable_finsetSum _ fun I _ => mul_integrable
      (((hF _).sub (hE _)).integrable (by norm_num)) (hc I)

private theorem exterior_pair (Q : Finset (Site t w)) (F E : One) (V : Two)
    (hV : ∀ q I, (∃ j, (I j).1 ∉ Q) → V q I = 0)
    (a : Smooth ℝ Q n 1) (φ : ({x : Site t w // x ∉ Q} → Amb n) → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) :
    ∃ c : Smooth ℝ (Site t w) n 1, ∀ q : Ω,
      (∑ I, V q I * c.ext (fun _ => 1) q I) / 2 -
        ∑ I, (F q I - E q I) * c.val q I =
        φ (ambient (exterior Q q)) * testDifference Q F E V a q := by
  classical
  let s : Q → Site t w := Subtype.val
  let e : {x : Site t w // x ∉ Q} → Site t w := Subtype.val
  let f (u : Site t w → Amb n) := φ (readSites e u)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := hφ.comp (readSites e).contDiff
  refine ⟨mulTest f hf (pullTest s a), fun q => ?_⟩
  have hleft : (∑ I, V q I * (mulTest f hf (pullTest s a)).ext (fun _ => 1) q I) =
      f (ambient q) * ∑ I : Idx Q n 2, V q (fun j => ((I j).1, (I j).2)) *
        a.ext (fun _ => 1) (Q.restrict q) I := by
    rw [sum_included s Subtype.val_injective _ (fun I h => ?_), Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro I _
      have hz (j : Fin 2) :
          fderiv ℝ f (ambient q) (frame q (s (I j).1, (I j).2)) = 0 := by
        apply exterior_deriv_zero e φ hφ
        rintro ⟨x, hx⟩
        change x.val = (I j).1.val at hx
        exact x.property (hx.symm ▸ (I j).1.property)
      rw [mulTest_ext_of_zero f hf _ _ _ hz, pullTest_ext s Subtype.val_injective]
      change V q (fun j => ((I j).1.val, (I j).2)) *
        (f (ambient q) * a.ext (fun _ => 1) (Q.restrict q) I) = _
      ring
    · have hz : (∃ j, (I j).1 ∉ Q) := by
        obtain ⟨j, hj⟩ := h
        exact ⟨j, fun hq => hj ⟨⟨(I j).1, hq⟩, rfl⟩⟩
      rw [hV q I hz, zero_mul]
  have hright : (∑ I, (F q I - E q I) * (mulTest f hf (pullTest s a)).val q I) =
      f (ambient q) * ∑ I : Idx Q n 1, (F q (fun j => ((I j).1, (I j).2)) -
        E q (fun j => ((I j).1, (I j).2))) * a.val (Q.restrict q) I := by
    rw [sum_included s Subtype.val_injective _ (fun I h => ?_), Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro I _
      rw [mulTest_val, pullTest_val s Subtype.val_injective]
      change (F q (fun j => ((I j).1.val, (I j).2)) - E q (fun j => ((I j).1.val, (I j).2))) *
        (f (ambient q) * a.val (Q.restrict q) I) = _
      ring
    · obtain ⟨j, hj⟩ := h
      rw [mulTest_val, pullTest_val_off s a q I j hj, mul_zero, mul_zero]
  rw [hleft, hright, testDifference]
  have he : f (ambient q) = φ (ambient (exterior Q q)) := by
    apply congrArg φ
    funext x
    exact readSites_apply e (ambient q) x
  rw [← he]
  ring

omit [NeZero t] [NeZero w] in
private theorem sub_class {ν : Measure (Config Q n)} {F E : Config Q n → Idx Q n 1 → ℝ}
    {f e : FormSp ℝ ν 1} (hf : IsClass f F) (he : IsClass e E) :
    IsClass (f - e) (fun q I => F q I - E q I) := by
  filter_upwards [hf, he, Lp.coeFn_sub f.val e.val] with q hq hq' hsub
  change (f.val - e.val) q = _
  rw [hsub, Pi.sub_apply, show f.val q = arr (F q) from hq,
    show e.val q = arr (E q) from hq']
  apply PiLp.ext
  intro I
  simp [arr, mul_sub]

/-- A supported global weak identity implies the conditional adjoint identity. -/
theorem conditional_adjoint (hn : 0 < n) (F E : One) (V : Two)
    (hF : ∀ I, MemLp (fun q => F q I) 2 μ)
    (hE : ∀ I, MemLp (fun q => E q I) 2 μ)
    (hV : ∀ I, MemLp (fun q => V q I) 2 μ)
    (hf : ∀ᵐ q ∂μ, arr (F q) ∈ fibre ℝ q 1)
    (he : ∀ᵐ q ∂μ, arr (E q) ∈ fibre ℝ q 1)
    (hv : ∀ᵐ q ∂μ, arr (V q) ∈ fibre ℝ q 2)
    (hs : ∀ q I, (∃ j, (I j).1 ∉ Q) → V q I = 0)
    (hweak : ∀ a : Smooth ℝ (Site t w) n 1,
      let L (q : Ω) := (∑ I, V q I * a.ext (fun _ => 1) q I) / 2
      let U (q : Ω) := ∑ I, (F q I - E q I) * a.val q I
      Integrable L μ ∧ Integrable U μ ∧ (∫ q, L q ∂μ) = ∫ q, U q ∂μ) :
    ∀ᵐ η ∂μ,
      let f := boxCls β Q F η
      let v := boxCls β Q V η
      let e := boxCls β Q E η
      IsClass f (boxArr Q F η) ∧ IsClass v (boxArr Q V η) ∧
        IsClass e (boxArr Q E η) ∧
        GraphAdjoint (extGraph ℝ (condLaw β Q η) (fun _ => 1) 1) v (f - e) := by
  classical
  let ν (η : Ω) := condLaw β Q η
  let : ∀ η, IsProbabilityMeasure (ν η) := fun η => isProbabilityMeasure_condLaw hn β Q η
  let f (η : Ω) := boxCls β Q F η
  let e (η : Ω) := boxCls β Q E η
  let v (η : Ω) := boxCls β Q V η
  have hf' := box_class_ae β Q hn F hF hf
  have he' := box_class_ae β Q hn E hE he
  have hv' := box_class_ae β Q hn V hV hv
  have htest (a : Smooth ℝ Q n 1) :
      ∀ᵐ η ∂μ, (∫ q, testDifference Q F E V a (glue Q q η) ∂ν η) = 0 := by
    apply ae_cond_mean_zero hn β Q _ (difference_integrable β Q hn F E V hF hE hV a)
    intro φ hφ _
    obtain ⟨c, hc⟩ := exterior_pair Q F E V hs a φ hφ
    obtain ⟨hL, hU, hEq⟩ := hweak c
    rw [← integral_congr_ae (.of_forall hc), integral_sub hL hU, hEq, sub_self]
  have hadj : ∀ᵐ η ∂μ,
      GraphAdjoint (extGraph ℝ (ν η) (fun _ => 1) 1) (v η) (f η - e η) := by
    apply FibreFields.ae_graphAdjoint_of_smooth_tests μ ν (fun _ => 1) v (fun η => f η - e η)
    intro a
    filter_upwards [hf', he', hv', htest a] with η hηf hηe hηv hηtest
    have hsub := sub_class Q hηf hηe
    obtain ⟨ha, hda, _⟩ := FibreFields.testPair_class (ν η) (fun _ => 1) a
    obtain ⟨hU, hUeq⟩ := (FieldClass.proof ℝ Q n 1 (ν η)).2.1 _ _ _ _ hsub ha
    obtain ⟨hL, hLeq⟩ := (FieldClass.proof ℝ Q n 2 (ν η)).2.1 _ _ _ _ hηv hda
    rw [hUeq, hLeq]
    have hglue (q : Config Q n) : Q.restrict (glue Q q η) = q :=
      funext fun x => glue_of_mem q η x.property
    simp only [testDifference, hglue] at hηtest
    simp only [starRingEnd_apply, star_trivial, Nat.factorial_one, Nat.cast_one, inv_one,
      Nat.factorial_two, Nat.cast_ofNat, div_eq_mul_inv] at hηtest ⊢
    have heq : (∫ q, (∑ I, boxArr Q V η q I * a.ext (fun _ => 1) q I) / 2 -
      ∑ I, (boxArr Q F η q I - boxArr Q E η q I) * a.val q I ∂ν η) = 0 := hηtest
    rw [integral_sub (by simpa using hL.div_const 2) (by simpa using hU),
      integral_div] at heq
    simp only [div_eq_mul_inv] at heq
    norm_num [RCLike.ofReal_real_eq_id]
    linarith
  filter_upwards [hf', he', hv', hadj] with η hηf hηe hηv hη
  exact ⟨hηf, hηv, hηe, hη⟩

end SigmaModel.PinIdentity
