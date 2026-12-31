module

public import SigmaModel.Statements.Excess.Bands
public import SigmaModel.Proofs.Excess.Bands.Bridge
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation
public import SigmaModel.Proofs.Bg.Oper.Reflection.Swap

/-! Projections of two retained intervals and their product law, L7320–L7340. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CountBands

open ExcessHilbertSchmidt

noncomputable section

/-- A probability measure close to an independent law has joint-versus-marginal
TV at most three times that distance after separate measurable readouts. -/
theorem projected_independence {X Y A B : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (ρ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {f : X → A} {g : Y → B} (hf : Measurable f) (hg : Measurable g) :
    Bg.tv (μ.map (Prod.map f g))
      ((μ.map (f ∘ Prod.fst)).prod (μ.map (g ∘ Prod.snd))) ≤
        3 * Bg.tv μ (ρ.prod ν) := by
  let F := Prod.map f g
  let μA := μ.map (f ∘ Prod.fst)
  let μB := μ.map (g ∘ Prod.snd)
  let ρA := ρ.map f
  let νB := ν.map g
  have : IsProbabilityMeasure μA := Measure.isProbabilityMeasure_map_iff
    (hf.comp measurable_fst).aemeasurable |>.2 inferInstance
  have : IsProbabilityMeasure μB := Measure.isProbabilityMeasure_map_iff
    (hg.comp measurable_snd).aemeasurable |>.2 inferInstance
  have : IsProbabilityMeasure ρA := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2
    inferInstance
  have : IsProbabilityMeasure νB := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2
    inferInstance
  have hA : (ρ.prod ν).map (f ∘ Prod.fst) = ρA := by
    rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hB : (ρ.prod ν).map (g ∘ Prod.snd) = νB := by
    rw [← Measure.map_map hg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hprod : (ρ.prod ν).map F = ρA.prod νB := (Measure.map_prod_map _ _ hf hg).symm
  have h₁ := Bg.TotalVariation.map μ (ρ.prod ν) (hf.comp measurable_fst)
  have h₂ := Bg.TotalVariation.map μ (ρ.prod ν) (hg.comp measurable_snd)
  rw [hA] at h₁
  rw [hB] at h₂
  have h₃ := Bg.TotalVariation.map μ (ρ.prod ν) (hf.prodMap hg)
  rw [hprod] at h₃
  change Bg.tv (μ.map F) (μA.prod μB) ≤ _
  calc
    _ ≤ Bg.tv (μ.map F) (ρA.prod νB) + Bg.tv (ρA.prod νB) (μA.prod μB) :=
      Bg.TotalVariation.triangle _ _ _
    _ ≤ Bg.tv μ (ρ.prod ν) + (Bg.tv μA ρA + Bg.tv μB νB) := by
      refine add_le_add h₃ ?_
      rw [Bg.TotalVariation.symm]
      exact Bg.TotalVariation.prod _ _ _ _
    _ ≤ Bg.tv μ (ρ.prod ν) + (Bg.tv μ (ρ.prod ν) + Bg.tv μ (ρ.prod ν)) :=
      add_le_add le_rfl (add_le_add h₁ h₂)
    _ = _ := by ring

private theorem tv_le_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Bg.tv μ ν ≤ 1 := by
  exact (Bg.TotalVariation.proof X X ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩
    ⟨μ, inferInstance⟩ ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩).1

theorem countBandTV_le_one {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (S T : Finset (Site R R)) : countBandTV (n := n) β S T ≤ 1 := by
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let f (q : Config (Site R R) n) (x : S) := q x
  let g (q : Config (Site R R) n) (x : T) := q x
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map (fun q => (f q, g q))) :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMk hg).aemeasurable).2 inferInstance
  exact tv_le_one _ _

theorem countBandTV_empty {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (S T : Finset (Site R R)) (h : S = ∅ ∨ T = ∅) :
    countBandTV (n := n) β S T = 0 := by
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let f (q : Config (Site R R) n) (x : S) := q x
  let g (q : Config (Site R R) n) (x : T) := q x
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  change Bg.tv (μ.map (fun q => (f q, g q))) ((μ.map f).prod (μ.map g)) = 0
  rcases h with h | h
  · let x : Config S n := fun i => False.elim (by simpa [h] using i.property)
    have he : f = fun _ => x := by
      funext q i
      exact False.elim (by simpa [h] using i.property)
    rw [he, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod,
      Measure.map_map (show Measurable (Prod.mk x : Config T n → _) from
        measurable_const.prodMk measurable_id) hg]
    exact Bg.TotalVariation.self _
  · let y : Config T n := fun i => False.elim (by simpa [h] using i.property)
    have he : g = fun _ => y := by
      funext q i
      exact False.elim (by simpa [h] using i.property)
    rw [he, Measure.map_const, measure_univ, one_smul, Measure.prod_dirac,
      Measure.map_map (show Measurable (fun z : Config S n => (z, y)) from
        measurable_id.prodMk measurable_const) hf]
    exact Bg.TotalVariation.self _

@[expose] def rowCoord {R : ℕ} (first : Bool) (x : Site R R) : ZMod R :=
  if first then x.1 else x.2

private def colCoord {R : ℕ} (first : Bool) (x : Site R R) : ZMod R :=
  if first then x.2 else x.1

private def recenter {n R : ℕ} (first : Bool) (o : ZMod R)
    (q : Config (Site R R) n) (x : Site R R) : Sph n :=
  if first then q (o + x.1, x.2) else q (x.2, o + x.1)

private theorem measurePreserving_recenter {n R : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (first : Bool) (o : ZMod R) :
    MeasurePreserving (recenter (n := n) first o) (torusLaw β R R n) (torusLaw β R R n) := by
  have ht := MobRadialBounds.torusLaw_translate (t := R) (w := R) (n := n) hn β (o, 0)
  cases first
  · have hs := Bg.TorusLawSwap.proof R R n β hn
    have h := ht.comp hs
    convert h using 1
    funext q x
    simp [recenter, Function.comp_def, Equiv.addLeft, Prod.add_def]
  · convert ht using 1
    funext q x
    simp [recenter, Equiv.addLeft, Prod.add_def]

private theorem recenter_coord {n R : ℕ} (first : Bool) (o : ZMod R)
    (q : Config (Site R R) n) (x : Site R R) (i : ZMod R)
    (h : rowCoord first x = o + i) :
    recenter first o q (i, colCoord first x) = q x := by
  cases first <;> simp only [recenter, rowCoord, colCoord, Bool.false_eq_true,
    ite_false, ite_true] at h ⊢ <;> rw [← h]

/-- Project the laws of two complete row intervals to arbitrary subsets of their sites. -/
theorem band_projection {n : ℕ} (hn : 0 < n) (β : ℝ) (a d b k : ℕ)
    [NeZero (a + d + 1 + b + k)] (first : Bool) (o : ZMod (a + d + 1 + b + k))
    (S T : Finset (Site (a + d + 1 + b + k) (a + d + 1 + b + k)))
    (hS : ∀ x ∈ S, ∃ i : ℕ, i ≤ a ∧ rowCoord first x = o + (i : ZMod _))
    (hT : ∀ x ∈ T, ∃ i : ℕ, i ≤ b ∧ rowCoord first x = o + ((a + d + 1 + i : ℕ) : ZMod _))
    (ρ : Measure (Fin (a + 1) → Row n (a + d + 1 + b + k)))
    (ν : Measure (Fin (b + 1) → Row n (a + d + 1 + b + k)))
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    countBandTV (n := n) β S T ≤ 3 * Bg.tv
      (Measure.map (bandRows a b d ∘ countStripRestrict (a := a + d + 1 + b) (b := k))
        (torusLaw β (a + d + 1 + b + k) (a + d + 1 + b + k) n)) (ρ.prod ν) := by
  classical
  let R := a + d + 1 + b + k
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let H := bandRows a b d ∘ countStripRestrict (n := n) (a := a + d + 1 + b) (b := k) (w := R)
  have hH : Measurable H := (measurable_bandRows a b d).comp
    (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)
  have : IsProbabilityMeasure (μ.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  let f (u : Fin (a + 1) → Row n R) (x : S) :=
    u ⟨(hS x x.property).choose, by have := (hS x x.property).choose_spec.1; omega⟩
      ⟨(colCoord first x.val).val, ZMod.val_lt _⟩
  let g (v : Fin (b + 1) → Row n R) (x : T) :=
    v ⟨(hT x x.property).choose, by have := (hT x x.property).choose_spec.1; omega⟩
      ⟨(colCoord first x.val).val, ZMod.val_lt _⟩
  have hf : Measurable f := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hg : Measurable g := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  let E := recenter (n := n) first o
  have hE := measurePreserving_recenter hn β first o
  have hreadS (q : Config (Site R R) n) (x : S) : f (H (E q)).1 x = q x := by
    simp only [f, H, Function.comp_apply, bandRows_apply, countStripRestrict]
    rw [ZMod.natCast_zmod_val]
    exact recenter_coord first o q x _ (hS x x.property).choose_spec.2
  have hreadT (q : Config (Site R R) n) (x : T) : g (H (E q)).2 x = q x := by
    simp only [g, H, Function.comp_apply, bandRows_apply, countStripRestrict]
    rw [ZMod.natCast_zmod_val]
    exact recenter_coord first o q x _ (hT x x.property).choose_spec.2
  have hmap {V : Type} [MeasurableSpace V] {F : _ → V} (hF : Measurable F) :
      (μ.map H).map F = μ.map (F ∘ H ∘ E) := by
    calc
      _ = ((μ.map E).map H).map F := by rw [show μ.map E = μ from hE.map_eq]
      _ = _ := by rw [Measure.map_map hH hE.measurable,
        Measure.map_map hF (hH.comp hE.measurable)]
  have hjoint : (μ.map H).map (Prod.map f g) =
      μ.map (fun q => ((fun x : S => q x), (fun x : T => q x))) := by
    rw [hmap (hf.prodMap hg)]
    congr 1
    funext q
    exact Prod.ext (funext (hreadS q)) (funext (hreadT q))
  have hleft : (μ.map H).map (f ∘ Prod.fst) = μ.map (fun q (x : S) => q x) := by
    rw [hmap (hf.comp measurable_fst)]
    congr 1
    funext q x
    exact hreadS q x
  have hright : (μ.map H).map (g ∘ Prod.snd) = μ.map (fun q (x : T) => q x) := by
    rw [hmap (hg.comp measurable_snd)]
    congr 1
    funext q x
    exact hreadT q x
  have h := projected_independence (μ.map H) ρ ν hf hg
  rw [hjoint, hleft, hright] at h
  exact h

end

end SigmaModel.CountBands

