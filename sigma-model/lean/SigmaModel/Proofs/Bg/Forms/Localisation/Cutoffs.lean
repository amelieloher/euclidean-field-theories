module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.SiteSplit.Cutoff

/-!
# Label multipliers for localisation

Closed site graphs and the multipliers with one site inserted or removed (L4827–L4834,
L5785–L5791). The array multiplier uses the construction in this repository's
`SigmaModel/Proofs/Bg/Forms/SiteSplit/Cutoff.lean`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.Localisation

open FormCalc

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

private noncomputable def labelArray (Φ : (Fin p → ι) → ℝ) :
    Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n p :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Idx ι n p => 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => (Φ (labels I) : 𝕜) • PiLp.proj 2 _ I)

private theorem labelArray_apply (Φ : (Fin p → ι) → ℝ) (v : Arr 𝕜 ι n p) (I : Idx ι n p) :
    labelArray Φ v I = (Φ (labels I) : 𝕜) * v I := rfl

private theorem labelArray_mem (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (q : Config ι n) (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 q p) :
    labelArray Φ v ∈ fibre 𝕜 q p := by
  classical
  obtain ⟨ha, ht⟩ := hv
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · rw [labelArray_apply, labelArray_apply, ha I k l hkl, mul_neg]
    have he : labels (I ∘ Equiv.swap k l) = labels I ∘ Equiv.swap k l := rfl
    rw [he, hΦ]
  · have he (i : Fin n) :
        labels (Function.update I k (x, i)) = Function.update (labels I) k x := by
      funext j
      by_cases hj : j = k <;> simp [labels, hj, Function.update_of_ne]
    simp_rw [labelArray_apply, he, mul_left_comm _ (↑(Φ _) : 𝕜), ← Finset.mul_sum]
    rw [ht I k x, mul_zero]

private theorem exists_labelMul (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) (V : FormSp 𝕜 ν p) :
    ∃ W, IsLabelMul Φ V W := by
  let L := labelArray (𝕜 := 𝕜) (n := n) Φ
  have hL := L.coeFn_compLp V.val
  refine ⟨⟨L.compLp V.val, ?_⟩, ?_⟩
  · change ∀ᵐ q ∂ν, L.compLp V.val q ∈ fibre 𝕜 q p
    filter_upwards [hL, V.property] with q hq hV
    exact hq ▸ labelArray_mem Φ hΦ q (V.val q) hV
  · filter_upwards [hL] with q hq I
    exact (congrArg (fun v : Arr 𝕜 ι n p => v I) hq).trans (labelArray_apply Φ _ I)

omit [Fintype ι] in
private theorem remove_perm (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (σ : Equiv.Perm (Fin (p + 1))) (l : Fin (p + 1) → ι) (k : Fin (p + 1)) :
    Φ (l ∘ σ ∘ k.succAbove) = Φ (l ∘ (σ k).succAbove) := by
  let e := (finSuccEquiv' k).symm.trans (σ.trans (finSuccEquiv' (σ k)))
  have he : e none = none := by simp [e]
  have hs (j : Fin p) : σ (k.succAbove j) = (σ k).succAbove (e.removeNone j) := by
    have hne : e (some j) ≠ none := fun h => Option.some_ne_none j (e.injective (h.trans he.symm))
    have hr := e.removeNone_some (Option.ne_none_iff_exists'.mp hne)
    have h := congrArg (finSuccEquiv' (σ k)).symm hr
    simpa [e] using h.symm
  have hl : l ∘ σ ∘ k.succAbove = (l ∘ (σ k).succAbove) ∘ e.removeNone :=
    funext fun j => congrArg l (hs j)
  rw [hl, hΦ]

private noncomputable def eraseLabel (x : ι) (Φ : (Fin p → ι) → ℝ)
    (l : Fin (p + 1) → ι) : ℝ := by
  classical
  exact (∑ k, if l k = x then Φ (l ∘ k.succAbove) else 0) /
    (∑ k, if l k = x then (1 : ℝ) else 0)

omit [Fintype ι] in
private theorem eraseLabel_symm (x : ι) (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (σ : Equiv.Perm (Fin (p + 1))) (l : Fin (p + 1) → ι) :
    eraseLabel x Φ (l ∘ σ) = eraseLabel x Φ l := by
  classical
  unfold eraseLabel
  simp only [Function.comp_apply]
  congr 1
  · refine Finset.sum_equiv σ (by simp) fun k _ => ?_
    rw [show (l ∘ σ) ∘ k.succAbove = l ∘ σ ∘ k.succAbove from rfl,
      remove_perm Φ hΦ]
  · exact Equiv.sum_comp σ (fun k => if l k = x then (1 : ℝ) else 0)

omit [Fintype ι] in
private theorem eraseLabel_cons (x : ι) (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) (l : Fin p → ι) :
    eraseLabel x Φ (Fin.cons x l) = Φ l := by
  classical
  let m : Fin (p + 1) → ι := Fin.cons x l
  have hslot (k : Fin (p + 1)) (hk : m k = x) : Φ (m ∘ k.succAbove) = Φ l := by
    let σ := Equiv.swap (0 : Fin (p + 1)) k
    have hm : m ∘ σ = m := by
      funext j
      by_cases hj : j = 0
      · subst j
        simpa [σ, m] using hk
      by_cases hjk : j = k
      · subst j
        simpa [σ, m] using hk.symm
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hj hjk]
    have h := remove_perm Φ hΦ σ m 0
    rw [← Function.comp_assoc, hm, Equiv.swap_apply_left] at h
    simpa [m, Fin.succAbove_zero, Function.comp_def] using h.symm
  change eraseLabel x Φ m = _
  unfold eraseLabel
  have hpos : 0 < ∑ k, if m k = x then (1 : ℝ) else 0 := by
    apply Finset.sum_pos' (fun k _ => by split_ifs <;> norm_num)
    exact ⟨0, Finset.mem_univ _, by simp [m]⟩
  apply (div_eq_iff (ne_of_gt hpos)).2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs with hk <;> simp [hslot, hk]

omit [Fintype ι] in
private theorem prepend_symm (x : ι) (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    (σ : Equiv.Perm (Fin p)) (l : Fin p → ι) :
    Φ (Fin.cons x (l ∘ σ)) = Φ (Fin.cons x l) := by
  let σ' := (finSuccEquiv p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv p).symm)
  have he : Fin.cons x l ∘ σ' = Fin.cons x (l ∘ σ) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [σ', Equiv.optionCongr]
    · simp [σ', Equiv.optionCongr]
  rw [← he, hΦ]

private theorem labelMul_inner {Φ : (Fin p → ι) → ℝ} {V V₁ V₂ : FormSp 𝕜 ν p}
    (h₁ : IsLabelMul Φ V V₁) (h₂ : IsLabelMul (fun l => Φ l ^ 2) V V₂) :
    RCLike.re ⟪V₂, V⟫_𝕜 = ‖V₁‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜)]
  congr 1
  change ⟪V₂.val, V.val⟫_𝕜 = ⟪V₁.val, V₁.val⟫_𝕜
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hq₁ I, hq₂ I, map_mul, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal]
  push_cast
  ring

/-- The two cutoffs preserve the site domains and have the same diagonal site energy pairing. -/
theorem cutoff_site [IsFiniteMeasure ν] (x : ι) (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    {V V₁ V₂ : FormSp 𝕜 ν (p + 1)} {f : FormSp 𝕜 ν p} {T : FormSp 𝕜 ν (p + 1 + 1)}
    (hf : GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V f)
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν (siteSpeed x) (p + 1))
    (h₁ : IsLabelMul Φ V V₁) (h₂ : IsLabelMul (fun l => Φ l ^ 2) V V₂) :
    ∃ f₁ f₂ T₁ T₂,
      GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V₁ f₁ ∧
      GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V₂ f₂ ∧
      WithLp.toLp 2 (V₁, T₁) ∈ extGraph 𝕜 ν (siteSpeed x) (p + 1) ∧
      WithLp.toLp 2 (V₂, T₂) ∈ extGraph 𝕜 ν (siteSpeed x) (p + 1) ∧
      RCLike.re ⟪f₂, f⟫_𝕜 = ‖f₁‖ ^ 2 ∧ RCLike.re ⟪T₂, T⟫_𝕜 = ‖T₁‖ ^ 2 := by
  let Ψ := eraseLabel x Φ
  have hΨ : ∀ (σ : Equiv.Perm (Fin (p + 1 + 1))) l, Ψ (l ∘ σ) = Ψ l :=
    eraseLabel_symm x Φ hΦ
  have hpre := prepend_symm x Φ hΦ
  obtain ⟨f₁, hf₁⟩ := exists_labelMul (fun l => Φ (Fin.cons x l)) hpre f
  obtain ⟨f₂, hf₂⟩ := exists_labelMul (fun l => Φ (Fin.cons x l) ^ 2)
    (fun σ l => by rw [hpre σ l]) f
  obtain ⟨T₁, hT₁⟩ := exists_labelMul Ψ hΨ T
  obtain ⟨T₂, hT₂⟩ := exists_labelMul (fun l => Ψ l ^ 2)
    (fun σ l => by rw [hΨ σ l]) T
  have hcons : (fun l => Ψ (Fin.cons x l)) = Φ := funext (eraseLabel_cons x Φ hΦ)
  refine ⟨f₁, f₂, T₁, T₂, ?_, ?_, ?_, ?_, labelMul_inner hf₁ hf₂, labelMul_inner hT₁ hT₂⟩
  · exact (SiteCutoff.proof 𝕜 ι n p ν x Φ hΦ V V₁ f f₁ h₁ hf₁).1 hf
  · exact (SiteCutoff.proof 𝕜 ι n p ν x _ (fun σ l => by rw [hΦ σ l])
      V V₂ f f₂ h₂ hf₂).1 hf
  · have h₁' : IsLabelMul (fun l => Ψ (Fin.cons x l)) V V₁ := hcons.symm ▸ h₁
    exact (SiteCutoff.proof 𝕜 ι n (p + 1) ν x Ψ hΨ T T₁ V V₁ hT₁ h₁').2 hT
  · have h₁' : IsLabelMul (fun l => Ψ (Fin.cons x l) ^ 2) V V₂ := by
      simpa only [show (fun l => Ψ (Fin.cons x l) ^ 2) = (fun l => Φ l ^ 2) from
        funext (fun l => congrArg (· ^ 2) (congrFun hcons l))] using h₂
    exact (SiteCutoff.proof 𝕜 ι n (p + 1) ν x _ (fun σ l => by rw [hΨ σ l])
      T T₂ V V₂ hT₂ h₁').2 hT

end SigmaModel.Bg.Localisation
