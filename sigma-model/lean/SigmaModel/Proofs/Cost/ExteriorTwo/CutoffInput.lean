module

public import SigmaModel.Statements.FormCalc.TwoLabels
public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Screen.Wave.FormCompression

/-! Auxiliary IMS estimate for L4827–L4834.
The label multiplier adapts the repository's Bg/Forms/Localisation/Cutoffs.lean.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.CostExteriorTwo
open FormCalc Bg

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

theorem exists_labelMul (Φ : (Fin p → ι) → ℝ)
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

private theorem graph_fst_injective {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {w : ι → ℝ}
    {V W : WithLp 2 (FormSp 𝕜 (expLaw U) (p + 1) × PairSp 𝕜 (expLaw U) p)}
    (hV : V ∈ hodgeGraph 𝕜 (expLaw U) w p) (hW : W ∈ hodgeGraph 𝕜 (expLaw U) w p)
    (he : V.fst = W.fst) : V = W := by
  obtain ⟨hf, hT⟩ := hV
  obtain ⟨hg, hS⟩ := hW
  have h₁ : V.snd.fst = W.snd.fst := by
    apply (ExtGraphClosed.proof 𝕜 ι n p U hU w).2.1.eq_of_inner_left 𝕜
    rintro a ⟨b, hb⟩
    exact (hf _ hb).trans (by rw [he]; exact (hg _ hb).symm)
  have h₂ : V.snd.snd = W.snd.snd := by
    apply sub_eq_zero.mp
    apply (ExtGraphClosed.proof 𝕜 ι n (p + 1) U hU w).1
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, he, sub_self] using
      (extGraph 𝕜 (expLaw U) w (p + 1)).sub_mem hT hS
  exact WithLp.ofLp_injective 2 (Prod.ext he (WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)))

private theorem label_family_sum {F : Type} [Fintype F]
    (Φ : F → (Fin p → ι) → ℝ) (κ : ℝ) (hκ : ∀ l, ∑ i, Φ i l = κ)
    (V : FormSp 𝕜 ν p) (Z : F → FormSp 𝕜 ν p) (hZ : ∀ i, IsLabelMul (Φ i) V (Z i)) :
    ∑ i, Z i = (κ : 𝕜) • V := by
  classical
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (Z i).val),
    Lp.coeFn_smul (κ : 𝕜) V.val, ae_all_iff.2 hZ] with q hq hq' hlocal
  rw [hq, hq']
  apply PiLp.ext
  intro I
  change (PiLp.projₗ (𝕜 := 𝕜) 2 (fun _ : Idx ι n p => 𝕜) I)
    (∑ i, (Z i).val q) = _
  rw [map_sum]
  change (∑ i, (Z i).val q I) = ((κ : 𝕜) • (V.val q)) I
  rw [PiLp.smul_apply, smul_eq_mul]
  simp_rw [hlocal, ← Finset.sum_mul, ← RCLike.ofReal_sum, hκ]

private theorem cutoffGraph
    (hn : 2 ≤ n) (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ)
    (P : Set ι) (hc : ∀ x y, c x y = c y x) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hlocal : ∀ u v, Set.EqOn u v P → K u = K v) (w : ι → ℝ) (hw : ∀ x, w x ≠ 0)
    (Φ : (Fin (p + 1) → ι) → ℝ)
    (hs : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    (hd : ∀ x ∈ P, ∀ y ∈ P, ∀ l, cutoffDiff Φ x y l = 0) :
    let μ := expLaw (fun u => pairPotential β c g u + K u)
    ∀ V : WithLp 2 (FormSp 𝕜 μ (p + 1) × PairSp 𝕜 μ p),
      V ∈ hodgeGraph 𝕜 μ w p →
      ∃ Z Z₂ : WithLp 2 (FormSp 𝕜 μ (p + 1) × PairSp 𝕜 μ p),
        Z ∈ hodgeGraph 𝕜 μ w p ∧ Z₂ ∈ hodgeGraph 𝕜 μ w p ∧
        IsLabelMul Φ V.fst Z.fst ∧ IsLabelMul (fun l => Φ l ^ 2) V.fst Z₂.fst ∧
        ‖Z‖ ^ 2 = RCLike.re ⟪Z₂, V⟫_𝕜 + cutoffError β c w Φ V.fst := by
  intro μ V hV
  obtain ⟨v₁, h₁⟩ := exists_labelMul Φ hs V.fst
  obtain ⟨v₂, h₂⟩ := exists_labelMul (fun l => Φ l ^ 2) (fun σ l => by rw [hs σ l]) V.fst
  obtain ⟨f₁, f₂, T₁, T₂, hf₁, hT₁, hf₂, hT₂, he⟩ :=
    LocalisationPair.proof 𝕜 ι n p hn β c g K P hc hK hlocal w hw Φ hs hd
      V.fst v₁ v₂ V.snd.fst V.snd.snd hV.1 hV.2 h₁ h₂
  refine ⟨WithLp.toLp 2 (v₁, WithLp.toLp 2 (f₁, T₁)),
    WithLp.toLp 2 (v₂, WithLp.toLp 2 (f₂, T₂)), ⟨hf₁, hT₁⟩, ⟨hf₂, hT₂⟩, h₁, h₂, ?_⟩
  have hh := labelMul_inner h₁ h₂
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, map_add]
  change ‖v₁‖ ^ 2 + (‖f₁‖ ^ 2 + ‖T₁‖ ^ 2) =
    RCLike.re ⟪v₂, V.fst⟫_𝕜 +
      (RCLike.re ⟪f₂, V.snd.fst⟫_𝕜 + RCLike.re ⟪T₂, V.snd.snd⟫_𝕜) +
      cutoffError β c w Φ V.fst
  linarith only [hh, he]

private theorem normalized_family
    (hn : 2 ≤ n) (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ)
    (P : Set ι) (hc : ∀ x y, c x y = c y x) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hlocal : ∀ u v, Set.EqOn u v P → K u = K v) (w : ι → ℝ) (hw : ∀ x, w x ≠ 0)
    {F : Type} [Fintype F] (Φ : F → (Fin (p + 1) → ι) → ℝ)
    (hs : ∀ i (σ : Equiv.Perm (Fin (p + 1))) l, Φ i (l ∘ σ) = Φ i l)
    (hd : ∀ i, ∀ x ∈ P, ∀ y ∈ P, ∀ l, cutoffDiff (Φ i) x y l = 0)
    (κ : ℝ) (hκ : ∀ l, ∑ i, Φ i l ^ 2 = κ) :
    let μ := expLaw (fun u => pairPotential β c g u + K u)
    ∀ V : WithLp 2 (FormSp 𝕜 μ (p + 1) × PairSp 𝕜 μ p),
      V ∈ hodgeGraph 𝕜 μ w p →
      ∃ Z : F → WithLp 2 (FormSp 𝕜 μ (p + 1) × PairSp 𝕜 μ p),
        (∀ i, Z i ∈ hodgeGraph 𝕜 μ w p ∧ IsLabelMul (Φ i) V.fst (Z i).fst) ∧
        ∑ i, ‖Z i‖ ^ 2 = κ * ‖V‖ ^ 2 + ∑ i, cutoffError β c w (Φ i) V.fst := by
  classical
  intro μ V hV
  choose Z Z₂ hZ hZ₂ hmul hmul₂ he using fun i =>
    cutoffGraph hn β c g K P hc hK hlocal w hw (Φ i) (hs i) (hd i) V hV
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => pairPotential β c g u + K u) :=
    (ScreenWaveProof.pair_smooth β c g).add hK
  have hsum : ∑ i, Z₂ i = (κ : 𝕜) • V := by
    apply graph_fst_injective hU
      ((hodgeGraph 𝕜 μ w p).sum_mem fun i _ => hZ₂ i)
      ((hodgeGraph 𝕜 μ w p).smul_mem _ hV)
    have hh := label_family_sum (fun i l => Φ i l ^ 2) κ hκ V.fst
      (fun i => (Z₂ i).fst) hmul₂
    change (WithLp.fstL 2 𝕜 _ _) (∑ i, Z₂ i) = (WithLp.fstL 2 𝕜 _ _) ((κ : 𝕜) • V)
    rw [map_sum, map_smul]
    exact hh
  refine ⟨Z, fun i => ⟨hZ i, hmul i⟩, ?_⟩
  simp_rw [he, Finset.sum_add_distrib]
  rw [← map_sum, ← sum_inner, hsum, inner_smul_left V V (κ : 𝕜), RCLike.conj_ofReal]
  rw [RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]

private theorem coeff_memLp (V : FormSp 𝕜 ν p) (I : Idx ι n p) :
    MemLp (fun q => V.val q I) 2 ν :=
  (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Idx ι n p => 𝕜) I).comp_memLp V.val

private theorem coeff_pair_integrable (V : FormSp 𝕜 ν p) (I J : Idx ι n p) :
    Integrable (fun q => RCLike.re (starRingEnd 𝕜 (V.val q I) * V.val q J)) ν := by
  have h := (L2.integrable_inner (𝕜 := 𝕜) ((coeff_memLp V J).toLp _)
    ((coeff_memLp V I).toLp _)).re
  apply h.congr
  filter_upwards [(coeff_memLp V I).coeFn_toLp, (coeff_memLp V J).coeFn_toLp] with q hi hj
  simp [hi, hj, RCLike.inner_apply]

private theorem site_integrable (V : FormSp 𝕜 ν (p + 1)) (x : ι) :
    Integrable (fun q => ∑ i : Fin n, ∑ I : Idx ι n p, ‖V.val q (Fin.cons (x, i) I)‖ ^ 2) ν :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
    (coeff_memLp V (Fin.cons (x, i) I)).integrable_norm_pow (by decide)

private theorem siteEnergy_nonneg (V : FormSp 𝕜 ν (p + 1)) (x : ι) :
    0 ≤ siteEnergy V x :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sum_siteEnergy (V : FormSp 𝕜 ν (p + 1)) : ∑ x, siteEnergy V x = ‖V‖ ^ 2 := by
  unfold siteEnergy
  rw [← integral_finsetSum _ fun x _ => site_integrable V x,
    norm_sq_eq_re_inner (𝕜 := 𝕜)]
  change _ = RCLike.re ⟪V.val, V.val⟫_𝕜
  rw [L2.inner_def, ← integral_re (L2.integrable_inner V.val V.val)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  dsimp only
  rw [← norm_sq_eq_re_inner (𝕜 := 𝕜), PiLp.norm_sq_eq_of_L2]
  let f (b : (ι × Fin n) × Idx ι n p) := ‖V.val q (Fin.cons b.1 b.2)‖ ^ 2
  calc
    _ = ∑ b : ι × Fin n, ∑ I : Idx ι n p, f (b, I) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ b : (ι × Fin n) × Idx ι n p, f b := (Fintype.sum_prod_type f).symm
    _ = _ := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (p + 1) => ι × Fin n)) _ _
      fun _ => rfl

private theorem pointwise_bond_le (a δ b : ℝ) (hb : 0 ≤ b) (hbd : b ≤ δ) (x y : 𝕜) :
    a * b * RCLike.re (starRingEnd 𝕜 x * y) ≤ |a| * δ * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have hδ : 0 ≤ δ := hb.trans hbd
  have h := RCLike.abs_re_le_norm (starRingEnd 𝕜 x * y)
  rw [norm_mul, starRingEnd_apply, norm_star] at h
  calc
    _ ≤ |a * b * RCLike.re (starRingEnd 𝕜 x * y)| := le_abs_self _
    _ = |a| * b * |RCLike.re (starRingEnd 𝕜 x * y)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb]
    _ ≤ |a| * b * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ |a| * δ * (‖x‖ * ‖y‖) := by gcongr
    _ ≤ _ := by
      have hh : ‖x‖ * ‖y‖ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

private theorem integrated_bond_le (V : FormSp 𝕜 ν (p + 1)) (x y : ι)
    (a δ : ℝ) (D : (Fin p → ι) → ℝ)
    (hD : ∀ l, 0 ≤ D l) (hδ : ∀ l, D l ≤ δ) :
    a * (∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, D (labels I) *
      RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
        V.val q (Fin.cons (y, i) I)) ∂ν) ≤
      |a| * δ * (siteEnergy V x + siteEnergy V y) / 2 := by
  rw [← integral_const_mul]
  unfold siteEnergy
  rw [← integral_add (site_integrable V x) (site_integrable V y),
    ← integral_const_mul, ← integral_div]
  apply integral_mono_ae
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
      (coeff_pair_integrable V (Fin.cons (x, i) I) (Fin.cons (y, i) I)).const_mul _).const_mul _
  · exact (((site_integrable V x).add (site_integrable V y)).const_mul _).div_const _
  · filter_upwards with q
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, mul_assoc]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun I _ => by
      have hh := pointwise_bond_le a δ (D (labels I)) (hD _) (hδ _)
        (V.val q (Fin.cons (x, i) I)) (V.val q (Fin.cons (y, i) I))
      simpa only [mul_assoc] using hh

private theorem bond_family_sum {F : Type} [Fintype F]
    (Φ : F → (Fin (p + 1) → ι) → ℝ) (V : FormSp 𝕜 ν (p + 1)) (x y : ι) :
    (∑ j, ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, cutoffDiff (Φ j) x y (labels I) ^ 2 *
      RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
        V.val q (Fin.cons (y, i) I)) ∂ν) =
    ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, (∑ j, cutoffDiff (Φ j) x y (labels I) ^ 2) *
      RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
        V.val q (Fin.cons (y, i) I)) ∂ν := by
  rw [← integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
      (coeff_pair_integrable V (Fin.cons (x, i) I) (Fin.cons (y, i) I)).const_mul _]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem row_bound {a : ι → ι → ℝ} (ha : ∀ x y, a x y = a y x)
    (e : ι → ℝ) (he : ∀ x, 0 ≤ e x) (δ Λ : ℝ) (hδ : 0 ≤ δ)
    (hrow : ∀ x, ∑ y, |a x y| ≤ Λ) :
    (∑ x, ∑ y, |a x y| * δ * (e x + e y) / 2) ≤ δ * Λ * ∑ x, e x := by
  have hs : (∑ x, ∑ y, |a x y| * e y) = ∑ x, ∑ y, |a x y| * e x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [ha y x]
  calc
    _ = δ / 2 * ((∑ x, ∑ y, |a x y| * e x) + ∑ x, ∑ y, |a x y| * e y) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = δ * ∑ x, (∑ y, |a x y|) * e x := by
      rw [hs, ← two_mul]
      simp only [Finset.sum_mul]
      ring
    _ ≤ δ * ∑ x, Λ * e x := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hrow x) (he x)) hδ
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

private theorem cutoff_family_error {F : Type} [Fintype F]
    (β : ℝ) (c : ι → ι → ℝ) (hc : ∀ x y, c x y = c y x) (w : ι → ℝ)
    (Φ : F → (Fin (p + 1) → ι) → ℝ) (δ Λ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ x y l, c x y ≠ 0 → ∑ i, cutoffDiff (Φ i) x y l ^ 2 ≤ δ)
    (hrow : ∀ x, ∑ y, |β * c x y * (w x * w y)| ≤ Λ)
    (V : FormSp 𝕜 ν (p + 1)) :
    ∑ i, cutoffError β c w (Φ i) V ≤ (p + 1 : ℕ) * δ * Λ / 2 * ‖V‖ ^ 2 := by
  let a (x y : ι) := β * c x y * w x * w y
  let E (x : ι) := siteEnergy V x
  let b (j : F) (x y : ι) := a x y *
    ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, cutoffDiff (Φ j) x y (labels I) ^ 2 *
      RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
        V.val q (Fin.cons (y, i) I)) ∂ν
  have hb (x y : ι) : ∑ j, b j x y ≤ |a x y| * δ * (E x + E y) / 2 := by
    by_cases hz : c x y = 0
    · simp [b, a, hz]
    rw [show (∑ j, b j x y) = a x y * ∑ j, ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p,
      cutoffDiff (Φ j) x y (labels I) ^ 2 *
        RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
          V.val q (Fin.cons (y, i) I)) ∂ν by simp only [b, Finset.mul_sum],
      bond_family_sum Φ V x y]
    exact integrated_bond_le V x y (a x y) δ (fun l => ∑ j, cutoffDiff (Φ j) x y l ^ 2)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun l => hd x y l hz)
  have ha (x y : ι) : a x y = a y x := by dsimp [a]; rw [hc x y]; ring
  have hrow' (x : ι) : ∑ y, |a x y| ≤ Λ := by
    simpa only [a, mul_assoc] using hrow x
  change (∑ j, ((p + 1 : ℕ) : ℝ) / 2 * ∑ x, ∑ y, b j x y) ≤ _
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he : (∑ x, ∑ j, ∑ y, b j x y) = ∑ x, ∑ y, ∑ j, b j x y :=
    Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [he]
  calc
    _ ≤ ((p + 1 : ℕ) : ℝ) / 2 * ∑ x, ∑ y, |a x y| * δ * (E x + E y) / 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ => hb x y) (by positivity)
    _ ≤ ((p + 1 : ℕ) : ℝ) / 2 * (δ * Λ * ∑ x, E x) :=
      mul_le_mul_of_nonneg_left
        (row_bound ha E (siteEnergy_nonneg V) δ Λ hδ hrow') (by positivity)
    _ = _ := by simp only [E, sum_siteEnergy]; ring

/-- The extra cutoff of L4831 has a squared difference no larger than the original family's. -/
private theorem deficit_diff {F : Type} [Fintype F] (a b : F → ℝ) (κ : ℝ)
    (hκ : 0 ≤ κ) (ha : ∑ i, a i ^ 2 ≤ κ) (hb : ∑ i, b i ^ 2 ≤ κ) :
    (√(2 * κ - ∑ i, a i ^ 2) - √(2 * κ - ∑ i, b i ^ 2)) ^ 2 ≤
      ∑ i, (a i - b i) ^ 2 := by
  let A := ∑ i, a i ^ 2
  let B := ∑ i, b i ^ 2
  let D := ∑ i, (a i - b i) ^ 2
  let x := √(2 * κ - A)
  let y := √(2 * κ - B)
  change (x - y) ^ 2 ≤ D
  have hA : A ≤ κ := ha
  have hB : B ≤ κ := hb
  have hx : x ^ 2 = 2 * κ - A := Real.sq_sqrt (by linarith)
  have hy : y ^ 2 = 2 * κ - B := Real.sq_sqrt (by linarith)
  have hx₀ : 0 ≤ x := Real.sqrt_nonneg _
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have huv : ∑ i, (a i + b i) ^ 2 ≤ 4 * κ := by
    calc
      _ ≤ ∑ i, (2 * a i ^ 2 + 2 * b i ^ 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]
      _ = 2 * A + 2 * B := by simp only [A, B, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hAB : (A - B) ^ 2 ≤ D * (4 * κ) := by
    have he : A - B = ∑ i, (a i - b i) * (a i + b i) := by
      dsimp [A, B]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i - b i)
      (fun i => a i + b i)).trans (mul_le_mul_of_nonneg_left huv hD)
  have hs : 4 * κ ≤ (x + y) ^ 2 := by
    have hx' : √κ ≤ x := (Real.sqrt_le_left hx₀).2 (by linarith)
    have hy' : √κ ≤ y := (Real.sqrt_le_left hy₀).2 (by linarith)
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * √κ)
      (show 2 * √κ ≤ x + y by linarith) 2
    rw [mul_pow, Real.sq_sqrt hκ] at hh
    norm_num at hh
    exact hh
  have hm : (x - y) ^ 2 * (x + y) ^ 2 = (A - B) ^ 2 := by
    calc
      _ = (x ^ 2 - y ^ 2) ^ 2 := by ring
      _ = _ := by rw [hx, hy]; ring
  by_cases hxy : x + y = 0
  · have : x = y := by linarith
    rw [this, sub_self]
    simpa using hD
  · apply le_of_mul_le_mul_right _ (show 0 < (x + y) ^ 2 by positivity)
    calc
      _ = _ := hm
      _ ≤ D * (4 * κ) := hAB
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hD

/-- The finite-family IMS bound, deduced from the available single-cutoff identity. -/
theorem cutoffFamily_input : CutoffFamily.Stmt := by
  intro 𝕜 _ ι _ n p hn β c g K P hc hK hlocal w hw F _ Φ hs hd κ δ Λ hκ hδ hsq hdiff hrow
    ν V hV
  have hh : 0 ≤ (p + 1 : ℕ) * δ * Λ * ‖V.fst‖ ^ 2 := by
    by_cases hι : Nonempty ι
    · obtain ⟨x⟩ := hι
      have hΛ : 0 ≤ Λ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hrow x)
      positivity
    · let : IsEmpty ι := not_nonempty_iff.mp hι
      have hzero : ‖V.fst‖ ^ 2 = 0 := by rw [← sum_siteEnergy]; simp
      rw [hzero, mul_zero]
  push_cast at hh
  by_cases hnorm : ∀ l, ∑ i, Φ i l ^ 2 = κ
  · obtain ⟨Z, hZ, he⟩ := normalized_family hn β c g K P hc hK hlocal w hw Φ hs hd κ hnorm V hV
    have hErr := cutoff_family_error β c hc w Φ δ Λ hδ hdiff hrow V.fst
    push_cast at hErr
    have hbound : ∑ i, ‖Z i‖ ^ 2 ≤
        κ * ‖V‖ ^ 2 + (p + 1 : ℝ) * δ * Λ / 2 * ‖V.fst‖ ^ 2 := by
      rw [he]
      exact add_le_add le_rfl hErr
    refine ⟨Z, hZ, hbound.trans ?_, fun _ => hbound⟩
    nlinarith only [hh, mul_nonneg hκ (sq_nonneg ‖V‖)]
  · let Ψ (i : Option F) (l : Fin (p + 1) → ι) : ℝ :=
      i.elim (√(2 * κ - ∑ j, Φ j l ^ 2)) (fun j => Φ j l)
    have hΨ (i : Option F) (σ : Equiv.Perm (Fin (p + 1))) (l : Fin (p + 1) → ι) :
        Ψ i (l ∘ σ) = Ψ i l := by cases i <;> simp [Ψ, hs]
    have hP' (i : Option F) (x : ι) (hx : x ∈ P) (y : ι) (hy : y ∈ P) (l : Fin p → ι) :
        cutoffDiff (Ψ i) x y l = 0 := by
      have he (j : F) : Φ j (Fin.cons x l) = Φ j (Fin.cons y l) :=
        sub_eq_zero.mp (hd j x hx y hy l)
      cases i <;> simp [cutoffDiff, Ψ, he]
    have hnorm' (l : Fin (p + 1) → ι) : ∑ i, Ψ i l ^ 2 = 2 * κ := by
      rw [Fintype.sum_option]
      simp only [Ψ, Option.elim_none, Option.elim_some]
      rw [Real.sq_sqrt (by linarith [hsq l])]
      ring
    have hdiff' (x y : ι) (l : Fin p → ι) (hxy : c x y ≠ 0) :
        ∑ i, cutoffDiff (Ψ i) x y l ^ 2 ≤ 2 * δ := by
      have hb := deficit_diff (fun j => Φ j (Fin.cons x l)) (fun j => Φ j (Fin.cons y l))
        κ hκ (hsq _) (hsq _)
      have h := hdiff x y l hxy
      rw [Fintype.sum_option]
      simp only [cutoffDiff, Ψ, Option.elim_none, Option.elim_some] at *
      linarith
    obtain ⟨Z, hZ, he⟩ := normalized_family hn β c g K P hc hK hlocal w hw Ψ hΨ hP'
      (2 * κ) hnorm' V hV
    have hErr := cutoff_family_error β c hc w Ψ (2 * δ) Λ (by positivity) hdiff' hrow V.fst
    refine ⟨fun i => Z (some i), fun i => hZ (some i), ?_, fun h => (hnorm h).elim⟩
    have hsum : (∑ i, ‖Z (some i)‖ ^ 2) ≤ ∑ i, ‖Z i‖ ^ 2 := by
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_left (sq_nonneg _)
    refine hsum.trans ?_
    rw [he]
    push_cast at hErr
    exact (add_le_add (le_refl (2 * κ * ‖V‖ ^ 2)) hErr).trans_eq (by ring)

end SigmaModel.CostExteriorTwo

