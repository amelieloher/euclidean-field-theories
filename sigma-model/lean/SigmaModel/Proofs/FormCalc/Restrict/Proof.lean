module

public import SigmaModel.Statements.FormCalc.TwoLabels
public import SigmaModel.Proofs.FormCalc.Restrict.Adjoint
public import SigmaModel.Proofs.Cost.ExteriorTwo.FibreEnergy

/-!
# HodgeRestrict
The conditional joint energy is measurable and dropping exterior spins can only decrease the
averaged energy (paper L4836–L4840, L5924–L5933).
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel

open FormCalc FormCalc.Restrict

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ}

private theorem pair_lintegral (R : Region n t w)
    (P : WithLp 2 (FormSp 𝕜 R.ν (p + 1) × PairSp 𝕜 R.ν p))
    (W : Config R.Q n → Idx R.Q n (p + 1) → 𝕜)
    (D : Config R.Q n → Idx R.Q n p → 𝕜)
    (T : Config R.Q n → Idx R.Q n (p + 1 + 1) → 𝕜)
    (hW : Measurable W) (hD : Measurable D)
    (hV : IsClass P.fst W) (hf : IsClass P.snd.fst D) (ht : IsClass P.snd.snd T) :
    ENNReal.ofReal (‖P‖ ^ 2) = ∫⁻ q,
      ENNReal.ofReal (‖arr (W q)‖ ^ 2) +
        (ENNReal.ofReal (‖arr (D q)‖ ^ 2) + ENNReal.ofReal (‖arr (T q)‖ ^ 2)) ∂R.ν := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 P.snd,
    ENNReal.ofReal_add (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    norm_class_lintegral hV, norm_class_lintegral hf, norm_class_lintegral ht]
  have h₁ : Measurable (fun q => ENNReal.ofReal (‖arr (W q)‖ ^ 2)) :=
    ((Bg.FibreFields.continuous_arr.measurable.comp hW).norm.pow_const 2).ennreal_ofReal
  have h₂ : Measurable (fun q => ENNReal.ofReal (‖arr (D q)‖ ^ 2)) :=
    ((Bg.FibreFields.continuous_arr.measurable.comp hD).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_add_left h₁, lintegral_add_left h₂]

private theorem restrict_energy_bound (R : Region n t w) (sp : R.Q → ℝ)
    (P : WithLp 2 (FormSp 𝕜 R.ν (p + 1) × PairSp 𝕜 R.ν p))
    (hP : P ∈ hodgeGraph 𝕜 R.ν sp p)
    (W : Config R.Q n → Idx R.Q n (p + 1) → 𝕜)
    (hW : Measurable W) (hV : IsClass P.fst W)
    (hSupp : ∀ q I, (∃ k, (I k).1.val ∉ R.Y) → W q I = 0) :
    (∫⁻ q, hodgeEnergy (sp ∘ R.s) (cls (R.μ q) (R.restrictField W q)) ∂R.ν) ≤
      ENNReal.ofReal (‖P‖ ^ 2) := by
  obtain ⟨D,hD,_,hf⟩ := (Bg.FieldClass.proof 𝕜 R.Q n p R.ν).2.2 P.snd.fst
  obtain ⟨T,hT,_,ht⟩ := (Bg.FieldClass.proof 𝕜 R.Q n (p + 1 + 1) R.ν).2.2 P.snd.snd
  have ha := R.adjoint_restrict sp P.fst P.snd.fst hP.1 W hW hV hSupp D hD hf
  have he := R.ext_restrict sp P.fst P.snd.snd hP.2 W hW hV T hT ht
  have hcV := R.ae_class_restrict hW hV
  have hcf := R.ae_class_restrict hD hf
  have hct := R.ae_class_restrict hT ht
  let F (q : Config R.Q n) :=
    ENNReal.ofReal (‖arr (W q)‖ ^ 2) +
      (ENNReal.ofReal (‖arr (D q)‖ ^ 2) + ENNReal.ofReal (‖arr (T q)‖ ^ 2))
  have hF : Measurable F :=
    (((Bg.FibreFields.continuous_arr.measurable.comp hW).norm.pow_const 2).ennreal_ofReal).add
      ((((Bg.FibreFields.continuous_arr.measurable.comp hD).norm.pow_const 2).ennreal_ofReal).add
        ((Bg.FibreFields.continuous_arr.measurable.comp hT).norm.pow_const 2).ennreal_ofReal)
  rw [pair_lintegral R P W D T hW hD hV hf ht, ← R.lintegral_fibre F hF]
  apply lintegral_mono_ae
  filter_upwards [ha,he,hcV,hcf,hct] with q hqa hqe hqV hqf hqt
  let Z := WithLp.toLp 2 (cls (R.μ q) (R.restrictField W q), WithLp.toLp 2
    (cls (R.μ q) (R.restrictField D q), cls (R.μ q) (R.restrictField T q)))
  have hZ : Z ∈ hodgeGraph 𝕜 (R.μ q) (sp ∘ R.s) p := ⟨hqa,hqe⟩
  have hbound : hodgeEnergy (sp ∘ R.s) (cls (R.μ q) (R.restrictField W q)) ≤
      ENNReal.ofReal (‖Z‖ ^ 2) := by
    unfold hodgeEnergy
    exact iInf_le_of_le Z (iInf_le_of_le hZ (iInf_le_of_le rfl le_rfl))
  apply hbound.trans
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 Z.snd,
    ENNReal.ofReal_add (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  change ENNReal.ofReal (‖cls (R.μ q) (R.restrictField W q)‖ ^ 2) +
    (ENNReal.ofReal (‖cls (R.μ q) (R.restrictField D q)‖ ^ 2) +
      ENNReal.ofReal (‖cls (R.μ q) (R.restrictField T q)‖ ^ 2)) ≤ _
  rw [norm_class_lintegral hqV, norm_class_lintegral hqf, norm_class_lintegral hqt]
  have hm {d : ℕ} (A : Config R.Q n → Idx R.Q n d → 𝕜) (hA : Measurable A) :
      Measurable fun r => ENNReal.ofReal (‖arr (R.restrictField A q r)‖ ^ 2) := by
    have h : Measurable fun r => arr (R.restrictField A q r) :=
      (restrictArray R.s).continuous.measurable.comp
        (Bg.FibreFields.continuous_arr.measurable.comp (hA.comp (R.measurable_e q)))
    exact (h.norm.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left (hm D hD), ← lintegral_add_left (hm W hW)]
  apply lintegral_mono
  intro r
  have h {d : ℕ} (A : Config R.Q n → Idx R.Q n d → 𝕜) :
      ENNReal.ofReal (‖arr (R.restrictField A q r)‖ ^ 2) ≤
        ENNReal.ofReal (‖arr (A (R.e q r))‖ ^ 2) := by
    change ENNReal.ofReal (‖arr (A (R.e q r) ∘ idx R.s)‖ ^ 2) ≤ _
    rw [← restrictArray_arr]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_restrictArray_le R.s_injective _) 2)
  exact add_le_add (h W) (add_le_add (h D) (h T))

theorem FormCalc.HodgeRestrict.proof : FormCalc.HodgeRestrict.Stmt := by
  intro 𝕜 _ n p t w hn β Y Q hY η sp hsp U hU hSupp hLp hCls
  let R : Region n t w := ⟨β,Y,Q,hY,η,hn⟩
  let sQ : R.Q → ℝ := fun x => sp x.val
  let W : Config R.Q n → Idx R.Q n (p + 1) → 𝕜 := boxArr Q U η
  have hW : Measurable W := Measurable.of_eval fun I =>
    (measurable_pi_apply _).comp (hU.comp R.measurable_g)
  have hS : ∀ q I, (∃ k, (I k).1.val ∉ R.Y) → W q I = 0 := by
    intro q I h
    exact hSupp _ _ h
  have hEq (q : Config R.Q n) : R.restrictField W q = boxArr Y U (R.g q) := by
    funext r I
    change U (R.g (R.e q r)) _ = U (glue Y r (R.g q)) _
    rw [show R.g (R.e q r) = glue Y r (R.g q) from
      Subdivision.glue_resample hY η q r]
    rfl
  have hm := CostFibreEnergyMeasurable.proof 𝕜 n p t w hn β Y
    (fun x : Y => sp x.val) (fun x => hsp x.val) U hU
  refine ⟨(hm.comp R.measurable_g).aemeasurable, ?_⟩
  change (∫⁻ q, hodgeEnergy (sQ ∘ R.s) (boxCls β Y U (R.g q)) ∂R.ν) ≤
    hodgeEnergy sQ (boxCls β Q U η)
  simp only [boxCls, ← hEq]
  unfold hodgeEnergy
  refine le_iInf fun P => le_iInf fun hP => le_iInf fun hPV => ?_
  have hv : IsClass P.fst W := by
    rw [hPV]
    exact hCls
  have hb := restrict_energy_bound R sQ P hP W hW hv hS
  exact hb

end SigmaModel
