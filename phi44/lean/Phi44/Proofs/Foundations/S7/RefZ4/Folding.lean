module

public import Phi44.Defs.S7.ReferenceZ4
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Change of variables through the aliases

An odd block side tiles the momentum box with its centered alias boxes.
Integer shifts of the fine momenta do not change a periodic integrand.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Phi44.Proofs

private def cellCorner {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ) (j : Fin 4 → Fin n) : Fin 4 → ℝ :=
  fun k => c k + h * (j k : ℕ)

private def cellUpper {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ) (j : Fin 4 → Fin n) : Fin 4 → ℝ :=
  fun k => c k + h * ((j k : ℕ) + 1)

private def halfOpenCell {n : ℕ} (c : Fin 4 → ℝ) (h : ℝ)
    (j : Fin 4 → Fin n) : Set (Fin 4 → ℝ) :=
  univ.pi fun k => Ico (cellCorner c h j k) (cellUpper c h j k)

private theorem halfOpenCell_subset_cube {n : ℕ} {c : Fin 4 → ℝ} {h : ℝ} (hh : 0 < h)
    (j : Fin 4 → Fin n) :
    halfOpenCell c h j ⊆ univ.pi (fun k => Ico (c k) (c k + h * n)) := by
  intro u hu
  rw [halfOpenCell, mem_univ_pi] at hu
  rw [mem_univ_pi]
  intro k
  have hj : ((j k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (j k).isLt
  have hl : c k ≤ cellCorner c h j k := by
    dsimp [cellCorner]
    exact le_add_of_nonneg_right (by positivity)
  have hr : cellUpper c h j k ≤ c k + h * n :=
    add_le_add_right (mul_le_mul_of_nonneg_left hj hh.le) (c k)
  exact ⟨hl.trans (hu k).1, (hu k).2.trans_le hr⟩

private theorem iUnion_halfOpenCell {n : ℕ} (c : Fin 4 → ℝ) {h : ℝ} (hh : 0 < h) :
    (⋃ j : Fin 4 → Fin n, halfOpenCell c h j) =
      univ.pi (fun k => Ico (c k) (c k + h * n)) := by
  apply Subset.antisymm
  · exact iUnion_subset (halfOpenCell_subset_cube hh)
  · intro u hu
    rw [mem_univ_pi] at hu
    let x := fun k => (u k - c k) / h
    have hx (k) : 0 ≤ x k := div_nonneg (sub_nonneg.mpr (hu k).1) hh.le
    have hxn (k) : x k < n := by
      apply (div_lt_iff₀ hh).mpr
      rw [mul_comm]
      exact sub_lt_iff_lt_add'.mpr (hu k).2
    let j (k : Fin 4) : Fin n := ⟨⌊x k⌋₊, (Nat.floor_lt (hx k)).mpr (hxn k)⟩
    refine mem_iUnion.mpr ⟨j, mem_univ_pi.mpr fun k => ⟨?_, ?_⟩⟩
    · have hleft := (le_div_iff₀ hh).mp (Nat.floor_le (hx k))
      rw [mul_comm] at hleft
      exact le_sub_iff_add_le'.mp hleft
    · have hright := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x k))
      rw [mul_comm] at hright
      exact sub_lt_iff_lt_add'.mp hright

private theorem pairwiseDisjoint_halfOpenCell {n : ℕ} (c : Fin 4 → ℝ) {h : ℝ} (hh : 0 < h) :
    Pairwise (fun i j : Fin 4 → Fin n => Disjoint (halfOpenCell c h i) (halfOpenCell c h j)) := by
  intro i j hij
  refine disjoint_left.mpr fun u hui huj => hij (funext fun k => ?_)
  rw [halfOpenCell, mem_univ_pi] at hui huj
  apply Fin.ext
  apply le_antisymm
  · by_contra! hji
    have hj : ((j k : ℕ) : ℝ) + 1 ≤ (i k : ℕ) := by exact_mod_cast hji
    have hji' : cellUpper c h j k ≤ cellCorner c h i k :=
      add_le_add_right (mul_le_mul_of_nonneg_left hj hh.le) (c k)
    exact ((huj k).2.trans_le (hji'.trans (hui k).1)).false
  · by_contra! hij'
    have hi : ((i k : ℕ) : ℝ) + 1 ≤ (j k : ℕ) := by exact_mod_cast hij'
    have hij'' : cellUpper c h i k ≤ cellCorner c h j k :=
      add_le_add_right (mul_le_mul_of_nonneg_left hi hh.le) (c k)
    exact ((hui k).2.trans_le (hij''.trans (huj k).1)).false

private theorem ae_half_open_box :
    (univ.pi (fun _ : Fin 4 => Ico (-Real.pi) Real.pi)) =ᵐ[volume] momentumBox := by
  unfold momentumBox
  exact Measure.pi_Ico_ae_eq_pi_Icc

private noncomputable def centeredMomentum (s r : ℕ) (q : Fin 4 → ℝ)
    (j : Fin 4 → Fin s) : Fin 4 → ℝ :=
  fun i => (q i + 2 * Real.pi * ((j i : ℕ) - (r : ℝ))) / s

private theorem centered_alias_sum {E : Type*} [AddCommMonoid E] {s r : ℕ} [NeZero s]
    (hs : s = 2 * r + 1) (F : (Fin 4 → ℝ) → E)
    (hper : ∀ p : Fin 4 → ℝ, ∀ v : Fin 4 → ℤ, F (fun i => p i + 2 * Real.pi * (v i : ℝ)) = F p)
    (q : Fin 4 → ℝ) :
    ∑ j : Fin 4 → Fin s, F (centeredMomentum s r q j) =
      ∑ k : Fin 4 → Fin s, F (aliasMomentum s q k) := by
  let R : Fin s := ⟨r, by omega⟩
  let e : (Fin 4 → Fin s) ≃ (Fin 4 → Fin s) := Equiv.addRight (fun _ => -R)
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have h (i : Fin 4) :
      ∃ v : ℤ, (j i : ℕ) - (r : ℤ) = ((e j i : ℕ) : ℤ) + (s : ℤ) * v := by
    have hmod : (e j i : ℕ) = if r ≤ (j i : ℕ) then (j i : ℕ) - r else (j i : ℕ) + s - r := by
      change ((j i + (-R) : Fin s) : ℕ) = _
      rw [← sub_eq_add_neg, Fin.val_sub]
      have hR : (R : ℕ) = r := rfl
      rw [hR]
      have hj := (j i).isLt
      split_ifs with h
      · have he : s - r + (j i : ℕ) = s + ((j i : ℕ) - r) := by omega
        rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    by_cases h : r ≤ (j i : ℕ)
    · exact ⟨0, by rw [hmod, ite_eq_left h]; omega⟩
    · exact ⟨-1, by rw [hmod, ite_eq_right h]; simp; omega⟩
  choose v hv using h
  have he : centeredMomentum s r q j = fun i => aliasMomentum s q (e j) i + 2 * Real.pi * (v i : ℝ) := by
    funext i
    have hcast : ((j i : ℕ) : ℝ) - r = ((e j i : ℕ) : ℝ) + (s : ℝ) * (v i : ℝ) := by
      exact_mod_cast hv i
    rw [centeredMomentum, aliasMomentum, hcast]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s)]
    ring
  rw [he, hper]

/-- Integrating a periodic function over all the aliases changes the integral
by the Jacobian of the dilation of momentum in four dimensions. -/
public theorem referenceChain_integral_foldAliases {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : ℕ} [NeZero s] (hs : Odd s)
    (F : (Fin 4 → ℝ) → E) (hF : IntegrableOn F momentumBox)
    (hper : ∀ p : Fin 4 → ℝ, ∀ v : Fin 4 → ℤ, F (fun i => p i + 2 * Real.pi * (v i : ℝ)) = F p) :
    (∫ q in momentumBox, ∑ k : Fin 4 → Fin s, F (aliasMomentum s q k)) =
      (s : ℝ) ^ 4 • ∫ p in momentumBox, F p := by
  obtain ⟨r, hr⟩ := hs
  have hr' : s = 2 * r + 1 := by omega
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  let box : Set (Fin 4 → ℝ) := univ.pi (fun _ => Ico (-Real.pi) Real.pi)
  let lo : Fin 4 → ℝ := fun _ => -Real.pi
  let h := 2 * Real.pi / s
  have hh : 0 < h := div_pos (by positivity [Real.pi_pos]) hs₀
  have hbox : (⋃ j : Fin 4 → Fin s, halfOpenCell lo h j) = box := by
    rw [iUnion_halfOpenCell lo hh]
    have h' : h * s = 2 * Real.pi := div_mul_cancel₀ _ hs₀.ne'
    unfold box lo
    simp only [h', show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hsub (j : Fin 4 → Fin s) : halfOpenCell lo h j ⊆ box := by
    rw [← hbox]
    exact subset_iUnion _ j
  have hsℝ : (s : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr'
  have hjac (j : Fin 4 → Fin s) :
      ∃ e : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ),
        (∀ q, e q = centeredMomentum s r q j) ∧
        e ⁻¹' halfOpenCell lo h j = box ∧
        Measure.map e volume = ENNReal.ofReal ((s : ℝ) ^ 4) • volume := by
    let shift : Fin 4 → ℝ := fun i => 2 * Real.pi * ((j i : ℕ) - (r : ℝ))
    let trans : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) := (Homeomorph.addRight shift).toMeasurableEquiv
    let dil : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) :=
      (Homeomorph.smul (Units.mk0 (s : ℝ)⁻¹ (inv_ne_zero hs₀.ne'))).toMeasurableEquiv
    let e := trans.trans dil
    have he (q : Fin 4 → ℝ) : e q = centeredMomentum s r q j := by
      funext i
      change (s : ℝ)⁻¹ * (q i + shift i) = _
      simp only [shift, centeredMomentum, inv_mul_eq_div]
    refine ⟨e, he, ?_, ?_⟩
    · ext q
      simp only [mem_preimage, he, halfOpenCell, mem_univ_pi, box, mem_Ico, centeredMomentum,
        cellCorner, cellUpper, lo, h]
      have hlow (i : Fin 4) :
          (-Real.pi + 2 * Real.pi / (s : ℝ) * (j i : ℕ)) * s =
            -Real.pi + 2 * Real.pi * ((j i : ℕ) - (r : ℝ)) := by
        calc
          _ = -Real.pi * (s : ℝ) + 2 * Real.pi * (j i : ℕ) := by
            field_simp [hs₀.ne']
          _ = _ := by rw [hsℝ]; ring
      have hhigh (i : Fin 4) :
          (-Real.pi + 2 * Real.pi / (s : ℝ) * ((j i : ℕ) + 1)) * s =
            Real.pi + 2 * Real.pi * ((j i : ℕ) - (r : ℝ)) := by
        calc
          _ = -Real.pi * (s : ℝ) + 2 * Real.pi * ((j i : ℕ) + 1) := by
            field_simp [hs₀.ne']
          _ = _ := by rw [hsℝ]; ring
      simp only [le_div_iff₀ hs₀, div_lt_iff₀ hs₀, hlow, hhigh, add_le_add_iff_right,
        add_lt_add_iff_right]
    · have htrans : Measure.map trans volume = volume :=
        (measurePreserving_add_right volume shift).map_eq
      change Measure.map (dil ∘ trans) volume = _
      rw [← Measure.map_map dil.measurable trans.measurable, htrans]
      change Measure.map (fun x : Fin 4 → ℝ => (s : ℝ)⁻¹ • x) volume = _
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hs₀.ne')]
      simp [abs_of_pos hs₀]
  have hint (j : Fin 4 → Fin s) : IntegrableOn F (halfOpenCell lo h j) :=
    hF.mono_set ((hsub j).trans fun _ hp i hi => ⟨(hp i hi).1, (hp i hi).2.le⟩)
  have hc (j : Fin 4 → Fin s) : IntegrableOn (fun q => F (centeredMomentum s r q j)) box := by
    obtain ⟨e, he, hpre, hmap⟩ := hjac j
    rw [← hpre]
    simp_rw [← he]
    exact (integrableOn_map_equiv e).mp (by
      rw [hmap, IntegrableOn, Measure.restrict_smul]
      exact (hint j).smul_measure ENNReal.ofReal_ne_top)
  have hcell (j : Fin 4 → Fin s) :
      (∫ q in box, F (centeredMomentum s r q j)) =
        (s : ℝ) ^ 4 • ∫ p in halfOpenCell lo h j, F p := by
    obtain ⟨e, he, hpre, hmap⟩ := hjac j
    rw [← hpre]
    simp_rw [← he]
    rw [← setIntegral_map_equiv e, hmap, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity)]
  have heq : box =ᵐ[volume] momentumBox := ae_half_open_box
  rw [← setIntegral_congr_set heq, ← setIntegral_congr_set (f := F) heq]
  simp_rw [← centered_alias_sum hr' F hper]
  rw [integral_finsetSum _ (fun j _ => hc j)]
  simp_rw [hcell, ← Finset.smul_sum]
  congr 1
  rw [← hbox]
  exact (integral_iUnion_fintype (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (pairwiseDisjoint_halfOpenCell lo hh) hint).symm

end Phi44.Proofs
