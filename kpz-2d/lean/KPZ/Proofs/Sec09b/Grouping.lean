module

public import KPZ.Statements.Sec09b.Drop
public import KPZ.Statements.Sec09b.Local
public import KPZ.Statements.Sec09b.Partition
public import KPZ.Statements.Sec09b.Tilt
import KPZ.Proofs.Sec09b.Grouping.Compare
import KPZ.Proofs.Sec09b.Grouping.Energy
import KPZ.Proofs.Sec09b.Grouping.Height
import KPZ.Proofs.Sec09b.Grouping.Quantitative

/-!
# Lemma 9.24: grouping lowers the energy

The argument of Lemma 9.24 combines the within-group projection estimate
with the two translation estimates. Sum the pointwise bounds on the disk first, and
then integrate the correlation. Its integrability is included in Lemma 9.23.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Grouping

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

private noncomputable def displacement (μ : Measure (Ω × Path)) (u w : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ⨆ r ∈ Set.Icc u w, ENNReal.ofReal (‖p.2 r - p.2 u‖ ^ 2) ∂μ

omit [IsProbabilityMeasure P] in
private theorem endpoint_integral_le (μ : Measure (Ω × Path)) {u a b w : ℝ}
    (ha : a ∈ Set.Icc u w) (hb : b ∈ Set.Icc u w) (hw : u ≤ w)
    (hD : displacement μ u w ≠ ⊤) :
    Integrable (fun p => endpointDisp u a b w p.2 ^ 2) μ ∧
      (∫ p, endpointDisp u a b w p.2 ^ 2 ∂μ) ≤ (displacement μ u w).toReal := by
  have hm : Measurable (fun p : Ω × Path => endpointDisp u a b w p.2 ^ 2) :=
    ((measurable_endpointDisp u a b w).comp measurable_snd).pow_const 2
  have hle : (∫⁻ p : Ω × Path, ENNReal.ofReal (endpointDisp u a b w p.2 ^ 2) ∂μ) ≤
      displacement μ u w := by
    apply lintegral_mono
    intro p
    have h (r : ℝ) (hr : r ∈ Set.Icc u w) :
        ENNReal.ofReal (‖p.2 r - p.2 u‖ ^ 2) ≤
          ⨆ r ∈ Set.Icc u w, ENNReal.ofReal (‖p.2 r - p.2 u‖ ^ 2) :=
      le_iSup_of_le r (le_iSup_of_le hr le_rfl)
    dsimp only [endpointDisp]
    rcases max_cases ‖p.2 a - p.2 u‖ (max ‖p.2 b - p.2 u‖ ‖p.2 w - p.2 u‖) with h₁ | h₁
    · rw [h₁.1]
      exact h a ha
    · rw [h₁.1]
      rcases max_cases ‖p.2 b - p.2 u‖ ‖p.2 w - p.2 u‖ with h₂ | h₂
      · rw [h₂.1]
        exact h b hb
      · rw [h₂.1]
        exact h w ⟨hw, le_rfl⟩
  have hn : (0 : Ω × Path → ℝ) ≤ᵐ[μ] fun p => endpointDisp u a b w p.2 ^ 2 :=
    .of_forall fun _ => sq_nonneg _
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).1
    (hle.trans_lt hD.lt_top).ne
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hle
  have hh := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hD).2 hle
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] using hh

private theorem interior_budget {m J : ℕ} {s A M C D K H ρ : ℝ}
    (hs : 0 < s) (hH : 0 < H) (hJ : (J : ℝ) = (K * H) ^ 2)
    (hr : ρ ^ 2 = M ^ 2 * s * A) {Dj : Fin m → ℝ}
    (hDj : (∑ k, Dj k) ≤ m * (D * ((J : ℝ) * s) * (C * K * H * A))) :
    let L := H ^ 2 * s
    (∑ k : Fin m, ∑ _ : Fin J, (4 * (ρ ^ 2 / L) ^ 2 + 36 * (ρ / L) ^ 2 * Dj k)) ≤
      (4 * M ^ 4 / H ^ 4 + 36 * M ^ 2 * D * C * K ^ 3 / H) * (m * J : ℕ) * A ^ 2 := by
  intro L
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib]
  rw [← Finset.mul_sum Finset.univ Dj ((J : ℝ) * 36 * (ρ / L) ^ 2)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ m * ((J : ℝ) * (4 * (ρ ^ 2 / L) ^ 2)) +
        ((J : ℝ) * 36 * (ρ / L) ^ 2) * (m * (D * ((J : ℝ) * s) * (C * K * H * A))) := by
      have ha : (m : ℝ) * ((J : ℝ) * 4 * (ρ ^ 2 / L) ^ 2) =
          m * ((J : ℝ) * (4 * (ρ ^ 2 / L) ^ 2)) := by ring
      exact add_le_add ha.le (mul_le_mul_of_nonneg_left hDj (by positivity))
    _ = (4 * M ^ 4 / H ^ 4 + 36 * M ^ 2 * D * C * K ^ 3 / H) * (m * J : ℕ) * A ^ 2 := by
      rw [div_pow, div_pow, hr, Nat.cast_mul, hJ]
      dsimp only [L]
      field_simp [hs.ne', hH.ne']

private theorem boundary_budget {m J l K : ℕ} {A Q : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hlJ : l ≤ J) (hJ : (J : ℝ) = K ^ 2 * l)
    {fourth : ℕ → ℝ} (hfour0 : ∀ j, 0 ≤ fourth j)
    (hfour : (∑ j ∈ Finset.range (m * J), fourth j) ≤ (m * J : ℕ) * (Q * A ^ 4)) :
    (∑ k : Fin m, ∑ j : Fin J,
      (if interior J l j.1 then 0 else fourth (k.1 * J + j.1) / (K * A ^ 2) + K * A ^ 2)) ≤
      ((Q + 2) / K) * (m * J : ℕ) * A ^ 2 := by
  let c : ℝ := K * A ^ 2
  have hc : 0 < c := mul_pos (Nat.cast_pos.2 hK) (sq_pos_of_pos hA)
  have he (k : Fin m) (j : Fin J) :
      (if interior J l j.1 then 0 else fourth (k.1 * J + j.1) / c + c) ≤
        fourth (k.1 * J + j.1) / c + (if interior J l j.1 then (0 : ℝ) else 1) * c := by
    split_ifs
    · simpa only [zero_mul, add_zero] using div_nonneg (hfour0 _) hc.le
    · rw [one_mul]
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => he k j).trans ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  rw [← sum_partition]
  have hb : (∑ _ : Fin m, ∑ j : Fin J, if interior J l j.1 then (0 : ℝ) else 1) * c ≤
      m * (2 * l * c) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _ : Fin m, 2 * l * c :=
        Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (boundary_count J l hlJ) hc.le
      _ = _ := by simp
  calc
    _ ≤ (m * J : ℕ) * (Q * A ^ 4) / c + m * (2 * l * c) :=
      add_le_add (div_le_div_of_nonneg_right hfour hc.le) hb
    _ = ((Q + 2) / K) * (m * J : ℕ) * A ^ 2 := by
      rw [Nat.cast_mul, hJ]
      dsimp only [c]
      field_simp [hA.ne']

private theorem fourth_integrable {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal 4) P) :
    Integrable (fun ω => f ω ^ 4) P := by
  convert hf.integrable_norm_rpow' using 1
  funext ω
  rw [ENNReal.toReal_ofReal (by norm_num), show (4 : ℝ) = (4 : ℕ) from rfl, Real.rpow_natCast,
    Real.norm_eq_abs, (by decide : Even (4 : ℕ)).pow_abs]

private theorem boundary_member {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfour : MemLp f (ENNReal.ofReal 4) P) {c : ℝ} (hc : 0 < c)
    (he : (∫ ω, g ω ^ 2 ∂P) = ∫ ω, f ω ^ 2 ∂P) :
    (∫ ω, (f ω - g ω) ^ 2 ∂P) / 2 ≤ (∫ ω, f ω ^ 4 ∂P) / c + c := by
  refine (abrupt_sq_le hf hg he).trans ?_
  have hi : Integrable (fun ω => f ω ^ 4 / c + c) P :=
    ((fourth_integrable hfour).div_const _).add (integrable_const _)
  have hsq : Integrable (fun ω => f ω ^ 2) P :=
    (hf.integrable_mul hf).congr (.of_forall fun _ => (pow_two _).symm)
  have he' : (∫ ω, 2 * f ω ^ 2 ∂P) ≤ ∫ ω, f ω ^ 4 / c + c ∂P := by
    apply integral_mono (hsq.const_mul 2) hi
    intro ω
    change 2 * f ω ^ 2 ≤ f ω ^ 4 / c + c
    rw [← sub_le_iff_le_add, le_div_iff₀ hc]
    nlinarith only [sq_nonneg (f ω ^ 2 - c)]
  rw [integral_const_mul, integral_add ((fourth_integrable hfour).div_const _)
    (integrable_const _), integral_div, integral_const, probReal_univ, one_smul] at he'
  exact he'

private theorem interior_member {η : Mollifier} {d v t u a b w L ρ : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ht : 2 ≤ t) (hu : 0 ≤ u) (hL : 0 < L)
    (ha : L ≤ a - u) (hab : a ≤ b) (hb : L ≤ w - b) (hwt : w ≤ t)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {x : Plane} (hx : ‖x‖ ≤ ρ)
    (hDisp : displacement (heightSampledLaw η d v P ξ t) u w ≠ ⊤) :
    let F := fun ψ => twoEndedHeight η d v ψ 0 t 0 0
    let f := slabEffect P ξ a b (F ξ)
    let g := slabEffect P (abruptShift ξ a b x) a b (F (abruptShift ξ a b x))
    (∫ ω, (f ω - g ω) ^ 2 ∂P) / 2 ≤
      4 * (∫ ω, (f ω - P[f | noiseSigma ξ (retained u a b w ×ˢ Set.univ)] ω) ^ 2 ∂P) +
      (4 * (ρ ^ 2 / L) ^ 2 + 36 * (ρ / L) ^ 2 *
        (displacement (heightSampledLaw η d v P ξ t) u w).toReal) := by
  intro F f g
  let G := (Set.Icc a b).indicator fun _ => x
  have hG : Measurable G := measurable_const.indicator measurableSet_Icc
  have hua : u < a := by linarith
  have hbw : b < w := by linarith
  have hP := compare_translations (η := η) hd hv ht hξ.toIsWhiteNoise a b (retained u a b w)
    hG (gradual u a b w x).continuous.measurable (gradual_agrees hua hab hbw x).symm
  obtain ⟨hR, hRle⟩ := endpoint_integral_le (heightSampledLaw η d v P ξ t)
    ⟨hua.le, hab.trans hbw.le⟩ ⟨hua.le.trans hab, hbw.le⟩ (hua.le.trans (hab.trans hbw.le)) hDisp
  have hB := gradual_height_bound (η := η) hd hv ht hu hL ha hab hb hwt hξ x hR
  have hU : (∫ ω, (F ξ ω - F (translate (gradual u a b w x) ξ) ω) ^ 2 ∂P) ≤
      4 * (ρ ^ 2 / L) ^ 2 + 36 * (ρ / L) ^ 2 *
        (displacement (heightSampledLaw η d v P ξ t) u w).toReal := by
    refine hB.trans ?_
    have hρ := (norm_nonneg x).trans hx
    gcongr
  exact hP.trans (add_le_add le_rfl hU)

private theorem geometry {m J l : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Fin m) (j : Fin J) :
    let u := k * (J * s)
    let w := (k + 1) * (J * s)
    let a := start s J k j
    let b := a + s
    0 ≤ u ∧ a ≤ b ∧ w ≤ m * (J * s) ∧
      (interior J l j.1 → l * s ≤ a - u ∧ l * s ≤ w - b) := by
  intro u w a b
  have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hab : a ≤ b := by dsimp [b]; linarith
  have hw : w ≤ m * (J * s) := mul_le_mul_of_nonneg_right hk (by positivity)
  refine ⟨hu, hab, hw, ?_⟩
  intro hj
  have hleft : (l : ℝ) ≤ j.1 := by exact_mod_cast hj.1
  have hright : (j.1 : ℝ) + l + 1 ≤ J := by exact_mod_cast (Nat.succ_le_of_lt hj.2)
  have he : a = u + j * s := by
    dsimp [a, u, start]
    push_cast
    ring
  have hleft' := mul_le_mul_of_nonneg_right hleft hs
  have hright' := mul_le_mul_of_nonneg_right hright hs
  dsimp only [b, w]
  constructor <;> nlinarith only [he, hleft', hright']

private theorem sum_member_bounds {m J : ℕ} {E R : ℕ → ℝ}
    {I : Fin m → Fin J → ℝ} {U : Fin m → ℝ} {B : Fin m → Fin J → ℝ}
    (h : ∀ k j, E (k.1 * J + j.1) ≤
      4 * I k j + U k + B k j + R (k.1 * J + j.1)) :
    ∑ i ∈ Finset.range (m * J), E i ≤
      4 * (∑ k, ∑ j, I k j) + (∑ k : Fin m, ∑ _ : Fin J, U k) +
        (∑ k, ∑ j, B k j) + ∑ i ∈ Finset.range (m * J), R i := by
  rw [sum_partition E, sum_partition R]
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => h k j).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

private theorem pointwise_energy {η : Mollifier} {d v s A M C D Q δ ρ : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hs : 4 ≤ s) (hA : 0 < A) {m J K H l : ℕ}
    (hK : 0 < K) (hH : 0 < H) (hl : l = H ^ 2) (hlJ : l ≤ J)
    (hJ : (J : ℝ) = ((K : ℝ) * H) ^ 2) (ht : 2 ≤ m * (J * s))
    (hρ : ρ ^ 2 = M ^ 2 * s * A) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hδ₁ : (Q + 2) / K ≤ δ)
    (hδ₂ : 4 * M ^ 4 / (H : ℝ) ^ 4 + 36 * M ^ 2 * D * C * (K : ℝ) ^ 3 / H ≤ δ)
    (hDf : ∀ k : Fin m, displacement (heightSampledLaw η d v P ξ (m * (J * s)))
      (k * (J * s)) ((k + 1) * (J * s)) ≠ ⊤)
    (hDsum : (∑ k : Fin m, (displacement (heightSampledLaw η d v P ξ (m * (J * s)))
      (k * (J * s)) ((k + 1) * (J * s))).toReal) ≤
        m * (D * ((J : ℝ) * s) * (C * K * H * A))) :
    let F := fun ψ => twoEndedHeight η d v ψ 0 (m * (J * s)) 0 0
    let f := fun (j : ℕ) => slabEffect P ξ (j * s) ((j + 1) * s) (F ξ)
    let Tf := fun (j : ℕ) x => slabEffect P ξ
      (j * s) ((j + 1) * s) (F (abruptShift ξ (j * s) ((j + 1) * s) x))
    (∀ j < m * J, MemLp (f j) (ENNReal.ofReal 4) P) →
    (∑ j ∈ Finset.range (m * J), ∫ ω, f j ω ^ 4 ∂P) ≤ (m * J : ℕ) * (Q * A ^ 4) →
    ∀ x : Plane, ‖x‖ ≤ ρ →
      partitionEnergy P ξ (F ξ) s (m * J) ≤
        8 * (partitionEnergy P ξ (F ξ) s (m * J) - partitionEnergy P ξ (F ξ) (J * s) m) +
        2 * δ * (m * J : ℕ) * A ^ 2 +
        ∑ j ∈ Finset.range (m * J), ∫ ω, f j ω * Tf j x ω ∂P := by
  intro F f Tf hf4 hfour x hx
  let L : ℝ := l * s
  let Dj := fun k : Fin m => (displacement (heightSampledLaw η d v P ξ (m * (J * s)))
      (k * (J * s)) ((k + 1) * (J * s))).toReal
  let U := fun k => 4 * (ρ ^ 2 / L) ^ 2 + 36 * (ρ / L) ^ 2 * Dj k
  let I := fun (k : Fin m) (j : Fin J) => interaction P ξ s (F ξ) k j
  let c : ℝ := K * A ^ 2
  let fourth := fun j => ∫ ω, f j ω ^ 4 ∂P
  let error := fun (k : Fin m) (j : Fin J) => if interior J l j.1 then 0 else
    fourth (k.1 * J + j.1) / c + c
  have hs0 : 0 < s := by linarith
  have hL : 0 < L := by
    dsimp [L]
    rw [hl, Nat.cast_pow]
    positivity
  have hc : 0 < c := mul_pos (Nat.cast_pos.2 hK) (sq_pos_of_pos hA)
  have hU0 (k : Fin m) : 0 ≤ U k := by dsimp [U, Dj]; positivity
  have hI0 (k : Fin m) (j : Fin J) : 0 ≤ I k j := integral_nonneg fun _ => sq_nonneg _
  have member (k : Fin m) (j : Fin J) :
      (∫ ω, f (k.1 * J + j.1) ω ^ 2 ∂P) ≤
        4 * I k j + U k + error k j +
          ∫ ω, f (k.1 * J + j.1) ω * Tf (k.1 * J + j.1) x ω ∂P := by
    let i := k.1 * J + j.1
    let a := start s J k j
    let b := a + s
    let u : ℝ := k * (J * s)
    let w : ℝ := (k + 1) * (J * s)
    let g := (Set.Icc a b).indicator fun _ => x
    have hg : Measurable g := measurable_const.indicator measurableSet_Icc
    have ha : (i : ℝ) * s = a := rfl
    have hb : ((i : ℝ) + 1) * s = b := by rw [add_mul, one_mul, ha]
    have hf' : f i = slabEffect P ξ a b (F ξ) := by simp only [f, ha, hb]
    have ht' : Tf i x = slabEffect P (translate g ξ) a b (F (translate g ξ)) := by
      simp only [Tf, ha, hb]
      change slabEffect P ξ a b (F (translate g ξ)) = slabEffect P (translate g ξ) a b (F (translate g ξ))
      rw [slabEffect, integrateSlab, slabEffect, integrateSlab,
        offSlabSigma_translate hξ.toIsWhiteNoise hg]
    have hf2 : MemLp (f i) 2 P := hf' ▸ effect_memLp hd hv ht hξ.toIsWhiteNoise a b
    have ht2 : MemLp (Tf i x) 2 P := ht' ▸
      effect_memLp hd hv ht (translate_white hg hξ.toIsWhiteNoise) a b
    have hEq : (∫ ω, Tf i x ω ^ 2 ∂P) = ∫ ω, f i ω ^ 2 ∂P := by
      rw [hf', ht']
      exact (translate_effect_integrals hd hv ht hξ.toIsWhiteNoise hg a b Set.univ).1
    have hEnergy := energy_identity hf2 ht2 hEq
    change (∫ ω, f i ω ^ 2 ∂P) ≤ 4 * I k j + U k + error k j + ∫ ω, f i ω * Tf i x ω ∂P
    rw [hEnergy]
    refine add_le_add ?_ le_rfl
    by_cases hj : interior J l j.1
    · obtain ⟨hu, hab, hw, hmargin⟩ := geometry (l := l) hs0.le k j
      obtain ⟨hleft, hright⟩ := hmargin hj
      have hh := interior_member hd hv ht hu hL hleft hab hright hw hξ hx (hDf k)
      rw [hf', ht']
      simpa only [error, hj, ite_true, add_zero, I, interaction, U, Dj, F, a, b, g, abruptShift,
        translate] using hh
    · have hlt : i < m * J := by
        have h := (finProdFinEquiv (k, j)).isLt
        change j.1 + J * k.1 < m * J at h
        simpa only [mul_comm J, add_comm j.1] using h
      have hh := boundary_member hf2 ht2 (hf4 i hlt) hc hEq
      have hnon : 0 ≤ 4 * I k j + U k :=
        add_nonneg (mul_nonneg (by norm_num) (hI0 k j)) (hU0 k)
      simpa only [error, hj, ite_false, fourth] using hh.trans
        (le_add_of_nonneg_left hnon)
  have hsum := sum_member_bounds (I := I) (U := U) (B := error)
    (E := fun i => ∫ ω, f i ω ^ 2 ∂P) (R := fun i => ∫ ω, f i ω * Tf i x ω ∂P) member
  have hB := boundary_budget hA hK hlJ
    (by rw [hJ, hl, Nat.cast_pow]; ring : (J : ℝ) = K ^ 2 * l)
    (fun j => integral_nonneg (fun _ => by positivity) : ∀ j, 0 ≤ fourth j) hfour
  have hU := interior_budget hs0 (Nat.cast_pos.2 hH) hJ hρ hDsum
  have hU' : (∑ k : Fin m, ∑ _ : Fin J, U k) ≤ δ * (m * J : ℕ) * A ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ₂ (Nat.cast_nonneg _)) (sq_nonneg A))
    simpa only [U, L, hl, Nat.cast_pow] using hU
  have hB' : (∑ k : Fin m, ∑ j : Fin J, error k j) ≤ δ * (m * J : ℕ) * A ^ 2 :=
    hB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg _)) (sq_nonneg A))
  have hEG := interaction_sum_le (η := η) hd hv hs0.le hξ m J ht
  change partitionEnergy P ξ (F ξ) s (m * J) ≤ _ at hsum
  change (∑ k : Fin m, ∑ j : Fin J, I k j) ≤ _ at hEG
  linarith only [hsum, hU', hB', hEG]

end KPZ.Grouping

namespace KPZ

open Grouping

/-- Lemma 9.24, from the decorrelation, displacement and interval effect estimates. -/
public theorem groupingLowersEnergy_of (h1 : AbruptTranslationDecorrelates.Stmt)
    (h2 : PartitionDisplacement.Stmt) (h3 : IntervalEffectBound.Stmt) :
    GroupingLowersEnergy.Stmt := by
  intro η C₀ hC₀ ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, s₀, hM, hDec⟩ := h1 η C₀ hC₀ δ hδ
  obtain ⟨D₀, _, _, hDisp⟩ := h2 η C₀ hC₀
  obtain ⟨C₁, Cp, hEffect⟩ := h3 η C₀ hC₀
  let D := max D₀ 0
  let C := max C₁ 0
  let Q := Cp 4
  have hD₀ : D₀ ≤ D := le_max_left _ _
  have hD : 0 ≤ D := le_max_right _ _
  have hC₁ : C₁ ≤ C := le_max_left _ _
  have hC : 0 ≤ C := le_max_right _ _
  obtain ⟨K, H, hK₂, hH₁, hδ₁, hδ₂⟩ := choose_group_size (M := M) (C := C) (D := D) (Q := Q) hδ
  let J := (K * H) ^ 2
  let l := H ^ 2
  have hK : 0 < K := by omega
  have hH : 0 < H := by omega
  have hJ : (J : ℝ) = ((K : ℝ) * H) ^ 2 := by simp [J]
  have hKH : 2 ≤ K * H := hK₂.trans (Nat.le_mul_of_pos_right _ hH)
  have hJ₂ : 2 ≤ J := hKH.trans (by dsimp only [J]; nlinarith)
  have hJ₀ : 0 < J := by omega
  have hlJ : l ≤ J := by
    dsimp only [l, J]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hK) 2
  refine ⟨max s₀ 4, J, hJ₂, ?_⟩
  intro Ω _ P _ ξ hξ d v hwin s hs n hdiv
  have hs₀ : s₀ ≤ s := (le_max_left _ _).trans hs
  have hs₄ : 4 ≤ s := (le_max_right _ _).trans hs
  have hspos : 0 < s := by linarith
  by_cases hn : n = 0
  · subst n
    simp [partitionEnergy]
  obtain ⟨m, hm⟩ := hdiv
  have hn_eq : n = m * J := hm.trans (Nat.mul_comm J m)
  subst n
  rw [Nat.mul_comm J m]
  have hmpos : 1 ≤ m := by
    by_contra ht
    have h : m = 0 := by omega
    exact hn (by simp [h])
  have hnpos : 1 ≤ m * J := Nat.mul_pos hmpos hJ₀
  have hdivision : m * J / J = m := Nat.mul_div_cancel m hJ₀
  have ht_eq : ((m * J : ℕ) : ℝ) * s = m * (J * s) := by push_cast; ring
  have hsJ : s ≤ J * s := by
    have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast hJ₀
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ₁ hspos.le
  have hsJ₄ : 4 ≤ J * s := hs₄.trans hsJ
  have ht : 2 ≤ m * (J * s) := by
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    have h := mul_le_mul_of_nonneg_right hm₁ (by linarith : 0 ≤ J * s)
    linarith
  let A := twoEndedGrowthSize η d v P ξ s
  have hA : 0 < A := by dsimp [A, twoEndedGrowthSize]; positivity
  let AJ := twoEndedGrowthSize η d v P ξ (J * s)
  have hAJ₀ : 0 ≤ AJ := by dsimp [AJ, twoEndedGrowthSize]; positivity
  let ρ := M * growthRadius η d v P ξ s
  have hρpos : 0 < ρ := mul_pos hM (Real.sqrt_pos.2 (mul_pos hspos hA))
  have hρ : ρ ^ 2 = M ^ 2 * s * A := by
    change (M * Real.sqrt (s * A)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hspos.le hA.le), mul_assoc]
  have hAG := (hEffect Ω P ξ hξ d v hwin).2 s (J * s) (by linarith) hsJ
  have hAG' : AJ ≤ C * K * H * A := by
    change AJ ≤ C₁ * ((J * s) / s) ^ (1 / 2 : ℝ) * A at hAG
    rw [mul_div_cancel_right₀ _ hspos.ne', ← Real.sqrt_eq_rpow, hJ,
      Real.sqrt_sq (by positivity)] at hAG
    calc
      _ ≤ C₁ * ((K : ℝ) * H) * A := hAG
      _ ≤ C * ((K : ℝ) * H) * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (by positivity)) hA.le
      _ = _ := by ring
  let μ := heightSampledLaw η d v P ξ (m * (J * s))
  let dE : Fin m → ℝ≥0∞ := fun k => displacement μ (k * (J * s)) ((k + 1) * (J * s))
  have hDisp' := (hDisp Ω P ξ hξ d v hwin (J * s) hsJ₄ m hmpos).1
  change (∑ k ∈ Finset.range m, displacement μ (k * (J * s)) ((k + 1) * (J * s))) ≤
    ENNReal.ofReal (m * (D₀ * (J * s) * AJ)) at hDisp'
  rw [Finset.sum_range] at hDisp'
  have hDisp'' : (∑ k, dE k) ≤ ENNReal.ofReal (m * (D * (J * s) * AJ)) := by
    refine hDisp'.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have hDf (k : Fin m) : dE k ≠ ⊤ :=
    (ENNReal.lt_top_of_sum_ne_top (hDisp''.trans_lt ENNReal.ofReal_lt_top).ne
      (Finset.mem_univ k)).ne
  have hDsum : (∑ k, (dE k).toReal) ≤ m * (D * (J * s) * (C * K * H * A)) := by
    have h := (ENNReal.toReal_le_toReal (hDisp''.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).2 hDisp''
    rw [ENNReal.toReal_sum (fun k _ => hDf k), ENNReal.toReal_ofReal (by positivity)] at h
    exact h.trans (by gcongr)
  let F := fun (ψ : NoiseSpace ⊤ → Ω → ℝ) => twoEndedHeight η d v ψ 0 (m * (J * s)) 0 0
  let f := fun (j : ℕ) => slabEffect P ξ (j * s) ((j + 1) * s) (F ξ)
  let Tf := fun (j : ℕ) (x : Plane) => slabEffect P ξ
      (j * s) ((j + 1) * s) (F (abruptShift ξ (j * s) ((j + 1) * s) x))
  let corr := fun (j : ℕ) (x : Plane) => ∫ ω, f j ω * Tf j x ω ∂P
  obtain ⟨hf4, hfour⟩ := ((hEffect Ω P ξ hξ d v hwin).1 s hs₄ (m * J) hnpos).1 4 (by norm_num)
  simp only [ht_eq] at hf4 hfour
  have hfour' : (∑ j ∈ Finset.range (m * J), ∫ ω, f j ω ^ 4 ∂P) ≤ (m * J : ℕ) * (Q * A ^ 4) := by
    simpa only [show (4 : ℝ) = (4 : ℕ) from rfl, Real.rpow_natCast, f, F, A, Q,
      (by decide : Even (4 : ℕ)).pow_abs] using hfour
  let W := Metric.closedBall (0 : Plane) ρ
  obtain ⟨hci, hcorr⟩ := hDec Ω P ξ hξ d v hwin s hs₀ (m * J) hnpos
  simp only [ht_eq] at hci hcorr
  let totalCorr : Plane → ℝ := fun x => ∑ j ∈ Finset.range (m * J), corr j x
  have hint (j : ℕ) (hj : j ∈ Finset.range (m * J)) : IntegrableOn (corr j) W :=
    by simpa only [corr, f, Tf, F, W, ρ] using hci j (Finset.mem_range.1 hj)
  have htotal : IntegrableOn totalCorr W := integrable_finsetSum _ hint
  have hcorr' : (Real.pi * ρ ^ 2)⁻¹ * (∫ x in W, totalCorr x) ≤ δ * (m * J : ℕ) * A ^ 2 := by
    have h : (∫ x in W, totalCorr x) = ∑ j ∈ Finset.range (m * J), ∫ x in W, corr j x :=
      integral_finsetSum _ hint
    rw [h, Finset.mul_sum]
    apply (le_abs_self _).trans
    simpa only [corr, f, Tf, F, W, ρ, A] using hcorr
  have hpt (x : Plane) (hx : x ∈ W) :
      partitionEnergy P ξ (F ξ) s (m * J) ≤
        (8 * (partitionEnergy P ξ (F ξ) s (m * J) - partitionEnergy P ξ (F ξ) (J * s) m) +
          2 * δ * (m * J : ℕ) * A ^ 2) + totalCorr x := by
    have hrx : ‖x‖ ≤ ρ := by simpa only [W, Metric.mem_closedBall, dist_zero_right] using hx
    exact pointwise_energy hwin.d_pos hwin.v_pos.le hs₄ hA hK hH rfl hlJ hJ ht hρ hξ
      hδ₁ hδ₂ hDf hDsum hf4 hfour' x hrx
  have hb := disk_average hρpos totalCorr htotal hcorr' hpt
  dsimp only
  rw [ht_eq, hdivision]
  dsimp only [δ] at hb
  linarith only [hb]

end KPZ
