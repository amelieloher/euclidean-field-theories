module

public import SigmaModel.Proofs.Bg.Laws.Tower.Resampling
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-!
# CondTower and TorusDisintegration
On resampling a subregion, the other bonds contribute an exterior factor
(L203–L209, L239–L241, L4753, L4814, L5816–L5825).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Bg

private theorem mem_bonds {t w : ℕ} {Q : Finset (Site t w)} {i : Fin 2} {x : Site t w} :
    x ∈ bondsMeeting Q i ↔ x ∈ Q ∨ x + step t w i ∈ Q := by
  simp only [bondsMeeting, Finset.mem_union, Finset.mem_image, sub_eq_iff_eq_add]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hy
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, rfl⟩

private noncomputable def remainder {n t w : ℕ} (β : ℝ)
    (Q R : Finset (Site t w)) (η : Config (Site t w) n) : ℝ :=
  ∑ i : Fin 2, ∑ x ∈ bondsMeeting R i \ bondsMeeting Q i, bondEnergy β η x i

private theorem energy_split {n t w : ℕ} (β : ℝ) {Q R : Finset (Site t w)}
    (hQR : Q ⊆ R) (q : Config Q n) (η : Config (Site t w) n) :
    energyOn β R (glue Q q η) = remainder β Q R η + energyOn β Q (glue Q q η) := by
  unfold energyOn remainder
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : bondsMeeting Q i ⊆ bondsMeeting R i := fun x hx =>
    mem_bonds.mpr ((mem_bonds.mp hx).imp (@hQR x) (@hQR (x + step t w i)))
  rw [← Finset.sum_sdiff hs]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have ho := (Finset.mem_sdiff.mp hx).2
  rw [bondEnergy, bondEnergy, glue_of_notMem _ _ (fun h => ho (mem_bonds.mpr (Or.inl h))),
    glue_of_notMem _ _ (fun h => ho (mem_bonds.mpr (Or.inr h)))]

private def insideIndex {t w : ℕ} {Q R : Finset (Site t w)} (hQR : Q ⊆ R) :
    Q ≃ {x : R // ¬ ((x : Site t w) ∉ Q)} where
  toFun x := ⟨⟨x, hQR x.property⟩, not_not_intro x.property⟩
  invFun x := ⟨x.1, not_not.mp x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private noncomputable def splitConfig {t w : ℕ} (n : ℕ) {Q R : Finset (Site t w)}
    (hQR : Q ⊆ R) :
    Config {x : R // (x : Site t w) ∉ Q} n × Config Q n ≃ᵐ Config R n :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (insideIndex hQR))).trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : R => Sph n)
        (fun x : R => (x : Site t w) ∉ Q)).symm

private theorem splitConfig_measure {n t w : ℕ} {Q R : Finset (Site t w)}
    (hQR : Q ⊆ R) :
    MeasurePreserving (splitConfig n hQR)
      ((productUnif {x : R // (x : Site t w) ∉ Q} n).prod (productUnif Q n))
      (productUnif R n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  unfold productUnif
  exact (MeasurePreserving.symm _
    (measurePreserving_piEquivPiSubtypeProd (fun _ : R => sphUnif n)
      (fun x : R => (x : Site t w) ∉ Q))).comp
        ((MeasurePreserving.id _).prod
          (measurePreserving_piCongrLeft (fun _ => sphUnif n) (insideIndex hQR)))

private theorem splitConfig_in {n t w : ℕ} {Q R : Finset (Site t w)}
    (hQR : Q ⊆ R) (p : Config {x : R // (x : Site t w) ∉ Q} n × Config Q n)
    (x : Q) :
    splitConfig n hQR p ⟨x, hQR x.property⟩ = p.2 x := by
  change (if h : (x : Site t w) ∉ Q then p.1 ⟨⟨x, hQR x.property⟩, h⟩ else
    MeasurableEquiv.piCongrLeft (fun _ => Sph n) (insideIndex hQR) p.2
      ⟨⟨x, hQR x.property⟩, h⟩) = _
  rw [dite_eq_right (not_not_intro x.property)]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n) (insideIndex hQR) p.2 x

private theorem splitConfig_out {n t w : ℕ} {Q R : Finset (Site t w)}
    (hQR : Q ⊆ R) (p : Config {x : R // (x : Site t w) ∉ Q} n × Config Q n)
    (x : R) (hx : (x : Site t w) ∉ Q) :
    splitConfig n hQR p x = p.1 ⟨x, hx⟩ := by
  change (if h : (x : Site t w) ∉ Q then p.1 ⟨x, h⟩ else
    MeasurableEquiv.piCongrLeft (fun _ => Sph n) (insideIndex hQR) p.2 ⟨x, h⟩) = _
  rw [dite_eq_left hx]

private theorem glue_splitConfig {n t w : ℕ} {Q R : Finset (Site t w)}
    (hQR : Q ⊆ R) (η : Config (Site t w) n)
    (a : Config {x : R // (x : Site t w) ∉ Q} n) (b c : Config Q n) :
    glue Q c (glue R (splitConfig n hQR (a, b)) η) =
      glue R (splitConfig n hQR (a, c)) η := by
  funext x
  by_cases hx : x ∈ Q
  · rw [glue_of_mem _ _ hx, glue_of_mem _ _ (hQR hx), splitConfig_in hQR (a, c) ⟨x, hx⟩]
  · rw [glue_of_notMem _ _ hx]
    by_cases hR : x ∈ R
    · simp only [glue_of_mem _ _ hR, splitConfig_out hQR _ ⟨x, hR⟩ hx]
    · simp only [glue_of_notMem _ _ hR]

private theorem tower_first {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    {Q R : Finset (Site t w)} (hQR : Q ⊆ R) (η : Config (Site t w) n) :
    (condUpdate β R η).bind (condUpdate β Q) = condUpdate β R η := by
  classical
  have := isProbabilityMeasure_sphUnif hn
  let A := Config {x : R // (x : Site t w) ∉ Q} n
  let P := productUnif {x : R // (x : Site t w) ∉ Q} n
  let N := productUnif Q n
  let fill (p : A × Config Q n) := glue R (splitConfig n hQR p) η
  let base (a : A) := fill (a, Q.restrict η)
  have hfill : Measurable fill :=
    (continuous_glue R η).measurable.comp (splitConfig n hQR).measurable
  have hbase : Measurable base := hfill.comp (measurable_id.prodMk measurable_const)
  have hglue (a : A) (b : Config Q n) : glue Q b (base a) = fill (a, b) :=
    glue_splitConfig hQR η a (Q.restrict η) b
  let f (p : A × Config Q n) := ENNReal.ofReal (Real.exp (-energyOn β Q (fill p)))
  let g (a : A) := ENNReal.ofReal (Real.exp (-remainder β Q R (base a)))
  have hf : Measurable f :=
    (((continuous_energyOn β Q).measurable.comp hfill).neg.exp).ennreal_ofReal
  have hrem : Continuous (remainder (n := n) β Q R) := by
    unfold remainder bondEnergy
    fun_prop
  have hg : Measurable g := ((hrem.measurable.comp hbase).neg.exp).ennreal_ofReal
  obtain ⟨κ, hκ, hκe⟩ := CondLawKernel.proof n t w hn β Q
  have hext : Measurable (exterior Q : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)
  let K : Kernel A (Config Q n) := κ.comap (exterior Q ∘ base) (hext.comp hbase)
  have hK (a : A) : K a = normalize (N.withDensity fun b => f (a, b)) := by
    change κ (exterior Q (base a)) = _
    rw [hκe, condLaw]
    simp only [N, f, hglue]
  obtain ⟨U, hU, hUe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hUfill (a : A) (b : Config Q n) :
      U (fill (a, b)) = (K a).map (fun b' => fill (a, b')) := by
    have hr (c : Config Q n) : glue Q c (fill (a, b)) = fill (a, c) :=
      glue_splitConfig hQR η a b c
    rw [hUe, condUpdate, hK, condLaw]
    simp only [hr, N, f]
  have hweight (p : A × Config Q n) :
      g p.1 * f p = ENNReal.ofReal (Real.exp (-energyOn β R (fill p))) := by
    rw [show fill p = glue Q p.2 (base p.1) from (hglue _ _).symm, energy_split β hQR]
    dsimp only [g, f]
    rw [hglue, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hm : normalize (((P.prod N).withDensity (fun p => g p.1 * f p)).map fill) =
      condUpdate β R η := by
    let e := splitConfig n hQR
    let F (q : Config R n) := ENNReal.ofReal (Real.exp (-energyOn β R (glue R q η)))
    have hw : Measurable F :=
      (Real.continuous_exp.comp
        ((continuous_energyOn β R).comp (continuous_glue R η)).neg).measurable.ennreal_ofReal
    rw [show fill = (fun q => glue R q η) ∘ e from rfl,
      show (fun p => g p.1 * f p) = F ∘ e from funext hweight,
      ← Measure.map_map (continuous_glue R η).measurable e.measurable]
    have hmap := LawTower.map_withDensity_comp (splitConfig_measure (n := n) hQR) hw
    change ((P.prod N).withDensity (F ∘ e)).map e = _ at hmap
    rw [hmap, ← LawTower.normalize_map _ (continuous_glue R η).measurable]
    rfl
  have : IsProbabilityMeasure P := by dsimp [P, productUnif]; infer_instance
  have : IsProbabilityMeasure N := by dsimp [N, productUnif]; infer_instance
  have hi := LawTower.resample_density P N hf hg hfill K hK U hUfill
  dsimp only at hi
  rw [hm] at hi
  have hU' : (U : _ → Measure _) = condUpdate β Q := funext hUe
  rwa [← hU']

private theorem tower_second {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    {Q R : Finset (Site t w)} (hQR : Q ⊆ R) (η : Config (Site t w) n) :
    (condUpdate β Q η).bind (condUpdate β R) = condUpdate β R η := by
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β R
  have hK : (fun p => K p) = condUpdate β R := funext hKe
  have hg (q : Config Q n) (r : Config R n) : glue R r (glue Q q η) = glue R r η := by
    funext x
    by_cases hx : x ∈ R
    · simp [glue, hx]
    · have hy : x ∉ Q := fun h => hx (hQR h)
      simp [glue, hx, hy]
  have hc (q : Config Q n) : condUpdate β R (glue Q q η) = condUpdate β R η := by
    simp only [condUpdate, condLaw, hg]
  ext s hs
  rw [← hK, Measure.bind_apply hs K.aemeasurable, condUpdate,
    lintegral_map (K.measurable_coe hs) (continuous_glue Q η).measurable]
  have := isProbabilityMeasure_condLaw hn β Q η
  simp only [hKe, hc, lintegral_const, measure_univ, mul_one]

theorem CondTower.proof : CondTower.Stmt := by
  intro n t w hn β Q R hQR η
  exact ⟨tower_first hn β hQR η, tower_second hn β hQR η⟩

private theorem update_univ {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (η : Config (Site t w) n) :
    condUpdate β Finset.univ η = torusLaw β t w n := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let e := Equiv.subtypeUnivEquiv (fun x : Site t w => Finset.mem_univ x)
  let E := MeasurableEquiv.piCongrLeft (fun _ => Sph n) e
  have hE : MeasurePreserving E (productUnif (Finset.univ : Finset (Site t w)) n)
      (productUnif (Site t w) n) := measurePreserving_piCongrLeft (fun _ => sphUnif n) e
  have he : (fun q => glue Finset.univ q η) = ⇑E := by
    funext q x
    rw [glue_of_mem _ _ (Finset.mem_univ x)]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
      e q ⟨x, Finset.mem_univ x⟩).symm
  let F (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hw : Measurable F := by
    have hc : Continuous (torusEnergy (n := n) (t := t) (w := w) β) := continuous_energyOn β _
    exact (Real.continuous_exp.comp hc.neg).measurable.ennreal_ofReal
  unfold condUpdate condLaw torusLaw
  have hfun : (fun q => ENNReal.ofReal (Real.exp (-energyOn β Finset.univ
      (glue Finset.univ q η)))) = F ∘ E := by
    rw [← he]
    rfl
  rw [hfun, he, LawTower.normalize_map _ hE.measurable]
  exact congrArg normalize (LawTower.map_withDensity_comp hE hw)

theorem TorusDisintegration.proof : TorusDisintegration.Stmt := by
  intro n hn β t w _ _
  have hP := isProbabilityMeasure_torusLaw hn β t w
  obtain ⟨η⟩ := nonempty_of_isProbabilityMeasure (torusLaw β t w n)
  refine ⟨hP, fun Q => ?_⟩
  rw [← update_univ β η]
  exact tower_first hn β (Finset.subset_univ Q) η

end SigmaModel.Bg


