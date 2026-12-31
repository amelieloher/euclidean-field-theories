module

public import SigmaModel.Proofs.Euclid.Recursion.RootBound

/-!
# Estimate of the integrated edged root terms
P2:L2625–2641. The one edgeless term is subtracted exactly; all remaining
ordered terms inject into the nonnegative root majorant.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m d : ℕ}

private theorem last_erase_eq_map :
    (univ : Finset (Fin (m+1))).erase (Fin.last m) = univ.map Fin.castSuccEmb := by
  ext i
  simp [Fin.exists_castSucc_eq, Fin.castSuccEmb_apply]

omit [Fintype κ] [DecidableEq κ] in
private theorem bare_label_perm (label : Fin (m+1) → κ) :
    (label (Fin.last m) :: (univ.map Fin.castSuccEmb).toList.map label).Perm
      (List.ofFn label) := by
  have h : (Fin.last m :: (univ.map Fin.castSuccEmb).toList).Perm
      (List.ofFn (fun i : Fin (m+1) => i)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · rw [← last_erase_eq_map]
      simp [nodup_toList]
    · exact List.nodup_ofFn.mpr Function.injective_id
    · ext i
      rw [← last_erase_eq_map]
      simp [List.mem_ofFn, em]
  simpa only [List.map_cons, List.map_ofFn, Function.comp_def] using h.map label

omit [Fintype κ] [DecidableEq κ] in
private theorem decorated_sum_bound (label : Fin (m+1) → κ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hA : ∀ D C, 0 ≤ A D C) :
    (∑ a ∈ univ.erase (bareDecoration m (EuclidCoord ι d)),
      rootWeight label K A (decorationData Fin.castSuccEmb a.1.1 a.1.2)) ≤
      euclidRootMajorant d label K A := by
  classical
  let I := ValidDecoration m (EuclidCoord ι d)
  let D := DecoratedData (univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m+1))) (EuclidCoord ι d)
  let f (a : I) : D := decorationData Fin.castSuccEmb a.1.1 a.1.2
  let g (a : D) := if a.2.1.parts.Nonempty then rootWeight label K A a else 0
  let s : Finset I := univ.erase (bareDecoration m (EuclidCoord ι d))
  have hf : Function.Injective f := decoration_injective Fin.castSuccEmb
  have hpos (a : D) : 0 ≤ g a := by
    unfold g
    split_ifs
    · exact rootWeight_nonnegative label K A hK hA a
    · exact le_rfl
  have hnonempty (a : I) (ha : a ∈ s) : (f a).2.1.parts.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    exact (mem_erase.mp ha).1 (bare_unique Fin.castSuccEmb a h)
  change (∑ a ∈ s, rootWeight label K A (f a)) ≤ _
  calc
    _ = ∑ a ∈ s, g (f a) := sum_congr rfl (fun a ha => by
      unfold g
      rw [ite_eq_left (hnonempty a ha)])
    _ = ∑ a ∈ s.image f, g a := (sum_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ ∑ a : D, g a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hpos a
    _ = _ := by
      rw [root_majorant_sum]
      change (∑ a : DecoratedData (univ.map Fin.castSuccEmb) (EuclidCoord ι d),
        if a.2.1.parts.Nonempty then rootWeight label K A a else 0) = _
      rw [← last_erase_eq_map]

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (θ : κ → ℝ)
variable (label : Fin (m+1) → κ) (A : List κ → List ι → ℝ)
variable (P : Ω → (κ → ℝ) → EuclidCoords ι d) (K : ι → ι → ℝ)

theorem integrated_root (U : Set (κ → ℝ)) (hW : EuclidParamTest U W) (hθ : θ ∈ U)
    (hs : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) (P z) θ)
    (hK : ∀ x y, 0 ≤ K x y) (hA : ∀ D C, 0 ≤ A D C)
    (hjet : ∀ (D : List κ) (C : List (EuclidCoord ι d)),
      1 ≤ D.length + C.length → D.length + C.length ≤ m+1 →
      MemLp (fun z => euclidJet W D C θ (P z θ)) (↑(2 * ((m+1 : ℕ) : ℝ≥0))) ν ∧
      euclidLp ν (2 * ((m+1 : ℕ) : ℝ≥0)) (fun z => euclidJet W D C θ (P z θ)) ≤
        A D (C.map Prod.fst))
    (hchild : ∀ E : Finset (Fin (m+1)), E.card ≤ m → E.Nonempty →
      ∀ c : EuclidCoord ι d,
      MemLp (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ)
        (↑(responseP m E)) ν ∧
      euclidLp ν (responseP m E)
        (fun z => euclidParamPartial (fun u => P z u c) (E.toList.map label) θ) ≤
        euclidResponseMajorant d label K A m E c.1) :
    |(∫ z, euclidParamPartial (fun u => euclidJet W [label (Fin.last m)] [] u (P z u))
      (List.ofFn (fun i : Fin m => label i.castSucc)) θ ∂ν) -
      (∫ z, euclidJet W (List.ofFn label) [] θ (P z θ) ∂ν)| ≤
      euclidRootMajorant d label K A := by
  classical
  let e : Fin m ↪ Fin (m+1) := Fin.castSuccEmb
  let J := univ.map e
  have hJ : J.card = m := by simp [J]
  let I := ValidDecoration m (EuclidCoord ι d)
  let f (a : I) (z : Ω) := rootTerm W (P z) θ (label (Fin.last m)) label
    (decorationData e a.1.1 a.1.2)
  let S : Finset I := univ.erase (bareDecoration m (EuclidCoord ι d))
  let F := fun z : Ω => euclidParamPartial
    (fun u => euclidJet W [label (Fin.last m)] [] u (P z u))
    (List.ofFn (fun i : Fin m => label i.castSucc)) θ
  let G := fun z : Ω => euclidJet W (List.ofFn label) [] θ (P z θ)
  have hf (a : I) : MemLp (f a) 1 ν ∧
      euclidLp ν 1 (f a) ≤ rootWeight label K A (decorationData e a.1.1 a.1.2) :=
    root_term_bound W θ label A P K J hJ.le _ hjet
      (fun E hE hn c => hchild E ((card_le_card hE).trans hJ.le) hn c)
  have hbare (z : Ω) : f (bareDecoration m (EuclidCoord ι d)) z = G z := by
    rw [show f (bareDecoration m (EuclidCoord ι d)) z = _ from
      bare_term e label (P z) θ W (label (Fin.last m))]
    change euclidJet W (label (Fin.last m) :: (univ.map Fin.castSuccEmb).toList.map label)
      [] θ (P z θ) = _
    unfold G euclidJet
    exact mixed_perm hW hθ _ (((bare_label_perm label).map Sum.inl).append_right [])
  have hF (z : Ω) : F z = (∑ a ∈ S, f a z) + G z := by
    have h := root_chain e label (P z) θ hW hθ (hs z) (label (Fin.last m))
    change F z = ∑ a : I, f a z at h
    rw [← sum_erase_add _ _ (mem_univ (bareDecoration m (EuclidCoord ι d))), hbare] at h
    exact h
  have hGi : Integrable G ν := (hf (bareDecoration m (EuclidCoord ι d))).1.integrable le_rfl
    |>.congr (Filter.Eventually.of_forall hbare)
  have hSi : Integrable (fun z => ∑ a ∈ S, f a z) ν :=
    integrable_finsetSum _ fun a _ => (hf a).1.integrable le_rfl
  change |(∫ z, F z ∂ν) - (∫ z, G z ∂ν)| ≤ _
  simp_rw [hF]
  rw [integral_add hSi hGi, add_sub_cancel_right]
  have h := moment_sum (μ := ν) S 1 f
    (fun a => rootWeight label K A (decorationData e a.1.1 a.1.2)) le_rfl
    (fun a _ => by simpa only [ENNReal.coe_one] using hf a)
  have hnorm : (∫ z, |∑ a ∈ S, f a z| ∂ν) =
      euclidLp ν 1 (fun z => ∑ a ∈ S, f a z) := by
    rw [euclidLp, ENNReal.coe_one, toReal_eLpNorm, lpNorm_one_eq_integral_norm
      hSi.aestronglyMeasurable]
    rfl
  exact abs_integral_le_integral_abs.trans (hnorm.le.trans
    (h.2.trans (decorated_sum_bound label K A hK hA)))

end

end SigmaModel.EuclidRecursion
