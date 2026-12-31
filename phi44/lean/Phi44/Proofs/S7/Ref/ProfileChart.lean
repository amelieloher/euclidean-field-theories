module

public import Phi44.Proofs.S7.Ref.ProfileSymbol
import Phi44.Proofs.S7.Ref.StripPrecision

/-!
# Holomorphy and bounds on the profile charts

The cleared central term is regular. An absolute summable majorant
controls the other terms, including a scaled difference.
-/

open Filter Metric Complex
open scoped BigOperators Topology

namespace Phi44.Proofs

private abbrev Parameters := ℂ × ℂ × (Fin 4 → ℂ)

private theorem clearedProfile_diffAt {s : ℕ} [NeZero s] (τ : ℝ)
    (d : Site) (j : Option (Fin 4)) {w : Parameters}
    (hne : ∀ k ∈ (centredBlock s).erase 0, complexAliasDenominator s w.1 w.2.1 w.2.2 k ≠ 0)
    (hD : clearedReferenceDenom s τ w.1 w.2.1 w.2.2 ≠ 0) :
    DifferentiableAt ℂ (fun u : Parameters => ∑ k ∈ centredBlock s,
      clearedProfileNumerator s u.1 u.2.1 u.2.2 k / clearedReferenceDenom s τ u.1 u.2.1 u.2.2 *
        profileOffsetPhase s u.2.2 k d * profileOffsetDifference s u.2.2 k j) w := by
  classical
  have hΩ (k : Site) : DifferentiableAt ℂ (fun u : Parameters => complexScaledOmega s u.2.2 k) w := by
    unfold complexScaledOmega complexAliasMomentum
    exact DifferentiableAt.fun_sum fun i _ => by fun_prop
  have hd (k : Site) : DifferentiableAt ℂ (fun u : Parameters =>
      complexAliasDenominator s u.1 u.2.1 u.2.2 k) w := by
    unfold complexAliasDenominator
    fun_prop
  have hden := (clearedReferenceDenom_diffAt τ hne).inv hD
  apply DifferentiableAt.fun_sum
  intro k hk
  have hb : DifferentiableAt ℂ (fun u : Parameters => complexAliasSmoothing s u.2.2 k) w := by
    unfold complexAliasSmoothing
    fun_prop
  have hf : DifferentiableAt ℂ (fun u : Parameters => complexAliasWeight s u.2.2 k) w := by
    have hh (i : Fin 4) : DifferentiableAt ℂ (fun u : Parameters =>
        complexAliasFactor s (complexAliasMomentum s u.2.2 k i)) w :=
      (complexAliasFactor_analytic s _).differentiableAt.comp w (by unfold complexAliasMomentum; fun_prop)
    unfold complexAliasWeight
    simpa only [Finset.prod_apply] using (HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 4)))
      (fun i _ => (hh i).hasFDerivAt)).differentiableAt
  have hp : DifferentiableAt ℂ (fun u : Parameters => profileOffsetPhase s u.2.2 k d) w := by
    have hh : DifferentiableAt ℂ (fun u : Parameters =>
        ∑ i, complexAliasMomentum s u.2.2 k i * (d i : ℂ)) w := by
      unfold complexAliasMomentum
      exact DifferentiableAt.fun_sum fun i _ => by fun_prop
    unfold profileOffsetPhase
    fun_prop
  have hgrad : DifferentiableAt ℂ (fun u : Parameters => profileOffsetDifference s u.2.2 k j) w := by
    cases j <;> unfold profileOffsetDifference complexAliasMomentum <;> fun_prop
  have hn : DifferentiableAt ℂ (fun u : Parameters => clearedProfileNumerator s u.1 u.2.1 u.2.2 k) w := by
    by_cases h0 : k = 0
    · simp only [clearedProfileNumerator, h0, ite_true, mul_one]
      subst k
      exact hb.mul hf
    · simp only [clearedProfileNumerator, h0, ite_false, div_eq_mul_inv]
      exact (hb.mul hf).mul ((hd 0).mul ((hd k).inv (hne k (Finset.mem_erase.mpr ⟨h0, hk⟩))))
  simp only [div_eq_mul_inv]
  change DifferentiableAt ℂ (((fun u : Parameters => clearedProfileNumerator s u.1 u.2.1 u.2.2 k) *
    (fun u : Parameters => clearedReferenceDenom s τ u.1 u.2.1 u.2.2)⁻¹ *
    (fun u : Parameters => profileOffsetPhase s u.2.2 k d)) *
    (fun u : Parameters => profileOffsetDifference s u.2.2 k j)) w
  exact ((hn.mul hden).mul hp).mul hgrad

private theorem aliasWeight_norm_le {s : ℕ} [NeZero s] (hs : Odd s)
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ Real.pi)
    (hq : ∀ i, ‖q i - (x i : ℂ)‖ ≤ 1 / 256) {k : Site} (hk : k ∈ centredBlock s) :
    ‖complexAliasWeight s q k‖ ≤ (4 + Real.exp 1) ^ 4 * ∏ i, (max 1 |(k i : ℝ)|)⁻¹ := by
  have h : (4 + Real.exp 1) ^ 4 = ∏ _i : Fin 4, (4 + Real.exp 1) := by simp
  rw [complexAliasWeight, norm_prod, h, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => by simpa only [div_eq_mul_inv] using
      complexAliasFactor_alias_norm_le hs hx hq (centeredMem_bound hk) i)

private theorem aliasDenom_ne {s : ℕ} [NeZero s] {w : Parameters} {x : Fin 4 → ℝ}
    (hx : ∀ i, |x i| ≤ Real.pi) (hq : ∀ i, ‖w.2.2 i - (x i : ℂ)‖ ≤ 1 / 256)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hν' : ‖w.1 - (ν : ℂ)‖ ≤ 1 / 256) (ht' : ‖w.2.1 - (t : ℂ)‖ ≤ 1 / 256)
    (k : Site) (hk : k ∈ (centredBlock s).erase 0) :
    complexAliasDenominator s w.1 w.2.1 w.2.2 k ≠ 0 := by
  have hk' := Finset.ne_of_mem_erase hk
  have h := complexAliasDenominator_re_ge hx hq (centeredMem_bound (Finset.mem_of_mem_erase hk))
    hk' hν ht hν' ht'
  intro he
  rw [he, zero_re] at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk'
  have hle : (k i : ℝ) ^ 2 ≤ ∑ j, (k j : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact (sq_pos_of_ne_zero (show (k i : ℝ) ≠ 0 by exact_mod_cast hi)).not_ge (hle.trans h)

private theorem clearedProfile_norm_le {s : ℕ} [NeZero s] (hs : Odd s)
    (τ ν₀ t₀ : ℝ) (hν₀ : ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (ν t : ℂ) (hν : ‖ν - (ν₀ : ℂ)‖ ≤ 1 / 256) (ht : ‖t - (t₀ : ℂ)‖ ≤ 1 / 256)
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ Real.pi)
    (hq : ∀ i, ‖q i - (x i : ℂ)‖ ≤ 1 / 256)
    (hD : (1 / 1024 : ℝ) ≤ (clearedReferenceDenom s τ ν t q).re)
    (d : Site) (hd : ∀ i, |(d i : ℝ)| ≤ s) (j : Option (Fin 4)) {A : ℝ}
    (hA : ∑ k ∈ (centredBlock s).erase 0, profileAliasMajorant k ≤ A) :
    ‖∑ k ∈ centredBlock s, clearedProfileNumerator s ν t q k / clearedReferenceDenom s τ ν t q *
        profileOffsetPhase s q k d * profileOffsetDifference s q k j‖ ≤
      (2 * (4 + Real.exp 1) ^ 4 * 1024 * Real.exp 4 * (13 * (Real.exp 1 + 2))) * (1 + 600 * A) := by
  classical
  let L : ℝ := 2 * (4 + Real.exp 1) ^ 4 * 1024 * Real.exp 4 * (13 * (Real.exp 1 + 2))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let F (k : Site) := clearedProfileNumerator s ν t q k / clearedReferenceDenom s τ ν t q *
    profileOffsetPhase s q k d * profileOffsetDifference s q k j
  have h0 : (0 : Site) ∈ centredBlock s := by
    apply Fintype.mem_piFinset.mpr
    intro i
    simp only [Pi.zero_apply, Finset.mem_filter, Finset.mem_Icc, neg_nonpos,
      Int.natCast_nonneg, abs_zero, mul_zero, true_and]
    exact_mod_cast NeZero.pos s
  have hD' : (1 / 1024 : ℝ) ≤ ‖clearedReferenceDenom s τ ν t q‖ := hD.trans (re_le_norm _)
  have hsmall : (0 : ℝ) < 1 / 1024 := by norm_num
  have hDin : ‖clearedReferenceDenom s τ ν t q‖⁻¹ ≤ 1024 := by
    have hh := (inv_le_inv₀ (hsmall.trans_le hD') hsmall).mpr hD'
    norm_num at hh
    exact hh
  have hq1 (i : Fin 4) : ‖q i - (x i : ℂ)‖ ≤ 1 := (hq i).trans (by norm_num)
  have hB (k : Site) : ‖complexAliasSmoothing s q k‖ ≤ 2 := complexAlias_smoothing_norm_le hq k
  have hc : ‖F 0‖ ≤ L := by
    have hf := aliasWeight_norm_le hs hx hq h0
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero, max_eq_left zero_le_one, inv_one,
      Finset.prod_const_one, mul_one] at hf
    have hgrad := profileOffsetDifference_norm_le (s := s) hx hq1 0 j
    have hgrad' : ‖profileOffsetDifference s q 0 j‖ ≤ 13 * (Real.exp 1 + 2) := by
      cases j <;> simpa only [Pi.zero_apply, Int.cast_zero, abs_zero, max_eq_left zero_le_one, mul_one]
        using hgrad
    simp only [F, clearedProfileNumerator, ite_true, mul_one, div_eq_mul_inv, norm_mul, norm_inv]
    dsimp only [L]
    have hphase := profileOffsetPhase_norm_le hq1 0 d hd
    gcongr
    exact hB 0
  have hnc (k : Site) (hk : k ∈ (centredBlock s).erase 0) : ‖F k‖ ≤ L * 600 * profileAliasMajorant k := by
    have hk' := Finset.ne_of_mem_erase hk
    let P : ℝ := ∏ i, (max 1 |(k i : ℝ)|)⁻¹
    let W : ℝ := match j with | none => 1 | some i => max 1 |(k i : ℝ)|
    let S : ℝ := ∑ i, (k i : ℝ) ^ 2
    have hf : ‖complexAliasWeight s q k‖ ≤ (4 + Real.exp 1) ^ 4 * P :=
      aliasWeight_norm_le hs hx hq (Finset.mem_of_mem_erase hk)
    have hgrad : ‖profileOffsetDifference s q k j‖ ≤ 13 * (Real.exp 1 + 2) * W :=
      profileOffsetDifference_norm_le hx hq1 k j
    have hQ : S ≤ ‖complexAliasDenominator s ν t q k‖ :=
      (complexAliasDenominator_re_ge hx hq (centeredMem_bound (Finset.mem_of_mem_erase hk))
        hk' hν₀ ht₀ hν ht).trans (re_le_norm _)
    have hcQ := complexAliasDenominator_zero_norm_le (s := s) hx hq hν₀ ht₀ hν ht
    have hS : 0 < S := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hk'
      exact (sq_pos_of_ne_zero (show (k i : ℝ) ≠ 0 by exact_mod_cast hi)).trans_le
        (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
    have hQi := (inv_le_inv₀ (hS.trans_le hQ) hS).mpr hQ
    have hphase := profileOffsetPhase_norm_le hq1 k d hd
    have hmaj : P * W / S ≤ profileAliasMajorant k := profileAliasMajorant_ge hk' j
    calc
      ‖F k‖ ≤ 2 * ((4 + Real.exp 1) ^ 4 * P) * (600 * S⁻¹) * 1024 *
          Real.exp 4 * (13 * (Real.exp 1 + 2) * W) := by
        simp only [F, clearedProfileNumerator, ite_eq_right hk', div_eq_mul_inv, norm_mul, norm_inv]
        gcongr
        exact hB k
      _ = L * 600 * (P * W / S) := by dsimp only [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmaj (by positivity)
  have hsum : ∑ k ∈ (centredBlock s).erase 0, ‖F k‖ ≤ L * 600 * A := by
    calc
      _ ≤ ∑ k ∈ (centredBlock s).erase 0, L * 600 * profileAliasMajorant k :=
        Finset.sum_le_sum hnc
      _ = L * 600 * ∑ k ∈ (centredBlock s).erase 0, profileAliasMajorant k := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  change ‖∑ k ∈ centredBlock s, F k‖ ≤ L * (1 + 600 * A)
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_erase_add _ _ h0]
  have h := add_le_add hsum hc
  linarith only [h, show L * (1 + 600 * A) = L + L * 600 * A by ring]

/-- The folded profile is jointly holomorphic and uniformly bounded in a
fixed strip, for every offset in a block and each optional fine difference. -/
public theorem periodicRefProfile_differentiable_bounded :
    ∃ r > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (s : ℕ) [NeZero s], Odd s →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      ∀ ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (d : Site), (∀ i, |(d i : ℝ)| ≤ s) → ∀ (j : Option (Fin 4))
        (w : ℂ × ℂ × (Fin 4 → ℂ)),
        ‖w.1 - (ν₀ : ℂ)‖ < r → ‖w.2.1 - (t₀ : ℂ)‖ < r →
        (∀ i, |(w.2.2 i).im| < r) →
        DifferentiableAt ℂ (fun u : ℂ × ℂ × (Fin 4 → ℂ) =>
          periodicRefProfile s τ u.1 u.2.1 u.2.2 d j) w ∧
        ‖periodicRefProfile s τ w.1 w.2.1 w.2.2 d j‖ ≤ K := by
  obtain ⟨r, hr, hr₁, hlower⟩ := clearedReferenceDenom_uniform_re_ge
  obtain ⟨A, hA, hsum⟩ := profileAliasMajorant_sum_le
  refine ⟨r, hr, (2 * (4 + Real.exp 1) ^ 4 * 1024 * Real.exp 4 * (13 * (Real.exp 1 + 2))) *
    (1 + 600 * A), by positivity, ?_⟩
  intro s _ hs τ hτ ν₀ hν₀ t₀ ht₀ d hd j w hν ht hq
  obtain ⟨n, x, hx, hxq⟩ := centeredMomentum w.2.2
  let shift (u : Parameters) : Parameters := (u.1, u.2.1, fun i => u.2.2 i + (n i : ℂ) * (2 * Real.pi))
  have hsft : Differentiable ℂ shift := by unfold shift; fun_prop
  have hq' (i : Fin 4) : ‖(shift w).2.2 i - (x i : ℂ)‖ < r := (hxq i).trans_lt (hq i)
  let F (u : Parameters) := ∑ k ∈ centredBlock s,
    clearedProfileNumerator s u.1 u.2.1 u.2.2 k / clearedReferenceDenom s τ u.1 u.2.1 u.2.2 *
      profileOffsetPhase s u.2.2 k d * profileOffsetDifference s u.2.2 k j
  have hlocal (u : Parameters) (h1 : ‖u.1 - (ν₀ : ℂ)‖ ≤ r) (h2 : ‖u.2.1 - (t₀ : ℂ)‖ ≤ r)
      (h3 : ∀ i, ‖(shift u).2.2 i - (x i : ℂ)‖ ≤ r) :
      (∀ k ∈ (centredBlock s).erase 0, complexAliasDenominator s u.1 u.2.1 (shift u).2.2 k ≠ 0) ∧
        (1 / 1024 : ℝ) ≤ (clearedReferenceDenom s τ u.1 u.2.1 (shift u).2.2).re := by
    refine ⟨?_, hlower s hs τ hτ x hx (shift u).2.2 h3 ν₀ t₀ hν₀ ht₀ u.1 u.2.1 h1 h2⟩
    exact aliasDenom_ne (w := shift u) hx (fun i => (h3 i).trans hr₁) hν₀ ht₀
      (h1.trans hr₁) (h2.trans hr₁)
  have hneD (u : Parameters) (h : (1 / 1024 : ℝ) ≤
      (clearedReferenceDenom s τ u.1 u.2.1 u.2.2).re) : clearedReferenceDenom s τ u.1 u.2.1 u.2.2 ≠ 0 := by
    intro hz
    rw [hz, zero_re] at h
    norm_num at h
  have hlocalEq (u : Parameters) (h1 : ‖u.1 - (ν₀ : ℂ)‖ ≤ r) (h2 : ‖u.2.1 - (t₀ : ℂ)‖ ≤ r)
      (h3 : ∀ i, ‖(shift u).2.2 i - (x i : ℂ)‖ ≤ r) :
      periodicRefProfile s τ u.1 u.2.1 u.2.2 d j = F (shift u) := by
    obtain ⟨hne, hlo⟩ := hlocal u h1 h2 h3
    calc
      _ = periodicRefProfile s τ u.1 u.2.1 (shift u).2.2 d j :=
        (periodicRefProfile_translate s τ u.1 u.2.1 u.2.2 d j n).symm
      _ = F (shift u) := periodicRefProfile_eq_cleared hs τ u.1 u.2.1 (shift u).2.2 d j
        hne (hneD (shift u) hlo)
  have hwloc := hlocal w hν.le ht.le (fun i => (hq' i).le)
  constructor
  · have hdiff : DifferentiableAt ℂ F (shift w) :=
      clearedProfile_diffAt τ d j hwloc.1 (hneD (shift w) hwloc.2)
    apply (hdiff.comp w hsft.differentiableAt).congr_of_eventuallyEq
    have h1 : ∀ᶠ u in nhds w, ‖u.1 - (ν₀ : ℂ)‖ < r :=
      (continuous_fst.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const hν
    have h2 : ∀ᶠ u in nhds w, ‖u.2.1 - (t₀ : ℂ)‖ < r :=
      ((continuous_fst.comp continuous_snd).sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const ht
    have h3 : ∀ᶠ u in nhds w, ∀ i, ‖(shift u).2.2 i - (x i : ℂ)‖ < r := by
      rw [eventually_all]
      intro i
      have hh : Continuous fun u => ‖(shift u).2.2 i - (x i : ℂ)‖ :=
        (((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp hsft.continuous))).sub
          continuous_const).norm
      exact hh.continuousAt.eventually_lt continuousAt_const (hq' i)
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    exact hlocalEq u hu1.le hu2.le (fun i => (hu3 i).le)
  · rw [hlocalEq w hν.le ht.le (fun i => (hq' i).le)]
    exact clearedProfile_norm_le hs τ ν₀ t₀ hν₀ ht₀ w.1 w.2.1 (hν.le.trans hr₁) (ht.le.trans hr₁)
      hx (fun i => (hq' i).le.trans hr₁) hwloc.2 d hd j (hsum s)

end Phi44.Proofs
