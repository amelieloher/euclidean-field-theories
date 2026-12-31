module

public import SigmaModel.Proofs.Screen.SlowEnergy.Weights

/-!
# Label multiplication for ScreenSlowEnergy and ScreenSmallEnergy

The cutoff on arrays and its pairings with label energies (L5737–L5739, L5786–L5792).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenEnergy

open FormCalc

noncomputable section

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

private def labelArray (Φ : (Fin p → ι) → ℝ) : Arr ℝ ι n p →L[ℝ] Arr ℝ ι n p :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx ι n p => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => Φ (labels I) • PiLp.proj 2 _ I)

private theorem labelArray_apply (Φ : (Fin p → ι) → ℝ) (v : Arr ℝ ι n p) (I : Idx ι n p) :
    labelArray Φ v I = Φ (labels I) * v I := rfl

private theorem labelArray_mem (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (q : Config ι n) {v : Arr ℝ ι n p} (hv : v ∈ fibre ℝ q p) :
    labelArray Φ v ∈ fibre ℝ q p := by
  classical
  obtain ⟨ha, ht⟩ := hv
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · simp only [labelArray_apply, show labels (I ∘ Equiv.swap k l) =
      labels I ∘ Equiv.swap k l from rfl, hΦ, ha I k l hkl, mul_neg]
  · have he (i : Fin n) : labels (Function.update I k (x, i)) =
        Function.update (labels I) k x := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [labels]
      · simp [labels, Function.update_of_ne hj]
    simp_rw [labelArray_apply, he, mul_left_comm _ (Φ _), ← Finset.mul_sum]
    rw [ht I k x, mul_zero]

/-- A symmetric multiplier on labels acts on the space of square-integrable forms. -/
def labelMul (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (V : FormSp ℝ ν p) : FormSp ℝ ν p :=
  ⟨(labelArray Φ).compLpL 2 ν V.val, by
    have hv : ∀ᵐ q ∂ν, V.val q ∈ fibre ℝ q p := V.property
    filter_upwards [(labelArray Φ).coeFn_compLp V.val, hv] with q hq hvq
    exact hq ▸ labelArray_mem Φ hΦ q hvq⟩

theorem labelMul_ae (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (V : FormSp ℝ ν p) : IsLabelMul Φ V (labelMul Φ hΦ V) := by
  filter_upwards [(labelArray Φ).coeFn_compLp V.val] with q hq I
  exact (congrArg (fun v : Arr ℝ ι n p => v I) hq).trans (labelArray_apply Φ _ I)

omit [Fintype ι] in
/-- Degree-one label functions are invariant under permutations. -/
theorem cutoffOne_perm (φ : ι → ℝ) (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ι) :
    φ ((l ∘ σ) 0) = φ (l 0) := by
  simp [show σ 0 = 0 from Subsingleton.elim _ _]

/-- Sum an array by its first site, first coordinate and remaining indices. -/
theorem sum_first (f : Idx ι n (p + 1) → ℝ) :
    ∑ x, ∑ i : Fin n, ∑ I : Idx ι n p, f (Fin.cons (x, i) I) = ∑ I, f I := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (p + 1) => ι × Fin n)) f

/-- Each coefficient of a form is square integrable. -/
theorem coordMemLp (V : FormSp ℝ ν p) (I : Idx ι n p) :
    MemLp (fun q => (V : Config ι n → Arr ℝ ι n p) q I) 2 ν :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Idx ι n p => ℝ) I).comp_memLp V.val

private theorem energy_integrable (V : FormSp ℝ ν (p + 1)) (x : ι) :
    Integrable (fun q => ∑ i : Fin n, ∑ I : Idx ι n p,
      ((V : Config ι n → Arr ℝ ι n (p + 1)) q (Fin.cons (x, i) I)) ^ 2) ν :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
    (coordMemLp V (Fin.cons (x, i) I)).integrable_sq

theorem siteEnergy_nonneg (V : FormSp ℝ ν (p + 1)) (x : ι) : 0 ≤ siteEnergy V x :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A weighted sum of energies can be written as one integral over the array. -/
theorem sum_weighted_siteEnergy (a : ι → ℝ) (V : FormSp ℝ ν (p + 1)) :
    ∑ x, a x * siteEnergy V x =
      ∫ q, ∑ I : Idx ι n (p + 1), a (I 0).1 *
        ((V : Config ι n → Arr ℝ ι n (p + 1)) q I) ^ 2 ∂ν := by
  simp only [siteEnergy, Real.norm_eq_abs, sq_abs, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun x _ => (energy_integrable V x).const_mul (a x))]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [Finset.mul_sum]
  exact sum_first (fun I => a (I 0).1 * ((V : Config ι n → Arr ℝ ι n (p + 1)) q I) ^ 2)

/-- The degree-two squared coefficients can be summed with the weight on either slot. -/
private theorem swap_weight (a : ι → ℝ) (V : FormSp ℝ ν 2) :
    ∀ᵐ q ∂ν,
      ∑ I : Idx ι n 2, a (I 1).1 * (V.val q I) ^ 2 =
        ∑ I : Idx ι n 2, a (I 0).1 * (V.val q I) ^ 2 := by
  have hv : ∀ᵐ q ∂ν, V.val q ∈ fibre ℝ q 2 := V.property
  filter_upwards [hv] with q hq
  let e : Idx ι n 2 ≃ Idx ι n 2 :=
    Equiv.arrowCongr (Equiv.swap 0 1) (Equiv.refl (ι × Fin n))
  refine Fintype.sum_equiv e _ _ fun I => ?_
  change a (I 1).1 * V.val q I ^ 2 =
    a (I (Equiv.swap 0 1 0)).1 * (V.val q (I ∘ Equiv.swap 0 1)) ^ 2
  rw [Equiv.swap_apply_left, hq.1 I 0 1 Fin.zero_ne_one, neg_sq]

private theorem inner_eq_integral (V W : FormSp ℝ ν p) :
    ⟪V, W⟫_ℝ = ∫ q, ∑ I : Idx ι n p, V.val q I * W.val q I ∂ν := by
  rw [Submodule.coe_inner, L2.inner_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Moving an entire squared cutoff to one side leaves the inner product of two cutoffs. -/
theorem labelMul_sq_inner (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (V W : FormSp ℝ ν p) :
    ⟪labelMul (fun l => Φ l ^ 2) (fun σ l => by rw [hΦ σ l]) V, W⟫_ℝ =
      ⟪labelMul Φ hΦ V, labelMul Φ hΦ W⟫_ℝ := by
  simp only [inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [labelMul_ae (fun l => Φ l ^ 2) (fun σ l => by rw [hΦ σ l]) V,
    labelMul_ae Φ hΦ V, labelMul_ae Φ hΦ W] with q h₂ hV hW
  refine Finset.sum_congr rfl fun I _ => ?_
  change _ * W.val q I = _
  rw [h₂ I, hV I, hW I]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- The squared norm of the cutoff in degree one. -/
theorem cutoffOne_norm_sq (φ : ι → ℝ) (V : FormSp ℝ ν 1) :
    ‖labelMul (fun l => φ (l 0)) (cutoffOne_perm φ) V‖ ^ 2 =
      ∑ x, φ x ^ 2 * siteEnergy V x := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral, sum_weighted_siteEnergy]
  apply integral_congr_ae
  filter_upwards [labelMul_ae (fun l => φ (l 0)) (cutoffOne_perm φ) V] with q hq
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hq I]
  simp only [labels, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- The squared norm of the symmetric cutoff in degree two. -/
theorem cutoffTwo_norm_sq (φ : ι → ℝ) (V : FormSp ℝ ν 2) :
    ‖labelMul (cutoffTwo φ) (cutoffTwo_perm φ) V‖ ^ 2 =
      ∑ x, φ x ^ 2 * siteEnergy V x := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral, sum_weighted_siteEnergy]
  apply integral_congr_ae
  filter_upwards [labelMul_ae (cutoffTwo φ) (cutoffTwo_perm φ) V,
    swap_weight (fun x => φ x ^ 2) V] with q hq hswap
  have h (I : Idx ι n 2) :
      (labelMul (cutoffTwo φ) (cutoffTwo_perm φ) V).val q I *
        (labelMul (cutoffTwo φ) (cutoffTwo_perm φ) V).val q I =
      (φ (I 0).1 ^ 2 * (V.val q I) ^ 2 + φ (I 1).1 ^ 2 * (V.val q I) ^ 2) / 2 := by
    rw [hq I]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← pow_two, mul_pow, cutoffTwo_sq]
    simp only [labels]
    ring
  calc
    _ = ∑ I : Idx ι n 2, (φ (I 0).1 ^ 2 * (V.val q I) ^ 2 +
          φ (I 1).1 ^ 2 * (V.val q I) ^ 2) / 2 :=
      Finset.sum_congr rfl fun I _ => h I
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hswap]
      ring

/-- The site energies exhaust the squared norm. -/
theorem sum_siteEnergy (V : FormSp ℝ ν (p + 1)) : ∑ x, siteEnergy V x = ‖V‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  simpa only [one_mul, pow_two] using sum_weighted_siteEnergy (fun _ => 1) V

end

end SigmaModel.ScreenEnergy

