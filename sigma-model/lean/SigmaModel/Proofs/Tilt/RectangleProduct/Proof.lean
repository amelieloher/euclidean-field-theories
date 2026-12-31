module

public import SigmaModel.Statements.Tilt.Rectangles
public import SigmaModel.Proofs.Tilt.RectangleProduct.Mixed
public import SigmaModel.Proofs.Tilt.RectangleProduct.Laws
public import SigmaModel.Proofs.Prob.Prescribed.Kernel
public import SigmaModel.Proofs.Prob.Prescribed.Tower
public import SigmaModel.Proofs.Entropy.Exterior.EntropyExteriorRatio
public import SigmaModel.Proofs.Entropy.Exterior.EntropyExteriorProductRatio

/-!
# Proof of TiltRectangleProduct (P2:L5314–5324, L5342–5351)

The one-rectangle comparison uses the tower property of the prescribed laws: the marginal of the
full law on a rectangle is a mixture of its conditional laws over all exteriors. The product
comparison applies the product-ratio estimate to the joint density on the free rectangles. Both
oscillation bounds are block mixed differences of the energy.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

namespace TiltRectangleProduct

/-- The extension of a block assignment by an outer configuration, evaluated at a site. -/
private theorem extend_val_apply {ι Y : Type*} [DecidableEq ι] (S : Finset ι) (a : S → Y)
    (y : ι → Y) (i : ι) :
    Function.extend Subtype.val a y i = if h : i ∈ S then a ⟨i, h⟩ else y i := by
  split_ifs with h
  · exact Subtype.val_injective.extend_apply a y ⟨i, h⟩
  · exact Function.extend_apply' _ _ _ (by rintro ⟨p, rfl⟩; exact h p.2)

/-- A normalized density, written with its real normalizing integral. -/
private theorem normalize_withDensity_ofReal {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [NeZero μ] (f : Y → ℝ) (hf : Measurable f) (hpos : ∀ y, 0 < f y)
    (hi : Integrable f μ) (hZ : 0 < ∫ y, f y ∂μ) :
    normalize (μ.withDensity fun y => ENNReal.ofReal (f y)) =
      μ.withDensity (fun x => ENNReal.ofReal (f x / ∫ y, f y ∂μ)) := by
  have hmass : (μ.withDensity fun y => ENNReal.ofReal (f y)) Set.univ =
      ENNReal.ofReal (∫ y, f y ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y => (hpos y).le)]
  rw [normalize, hmass, ← withDensity_smul _ hf.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]

/-- The mixed difference between a block and a disjoint set carrying the change of exterior. -/
private theorem exterior_mixed_le {ι Y : Type*} [DecidableEq ι] (U : (ι → Y) → ℝ)
    (k : ι → ι → ℝ)
    (h : ∀ (q : ι → Y) (x y : ι) (v w : Y), x ≠ y →
      |U (Function.update (Function.update q x v) y w) -
        U (Function.update q x v) - U (Function.update q y w) + U q| ≤ k x y)
    (S T : Finset ι) (hST : Disjoint S T) (x x' : S → Y) (y y' : ι → Y)
    (hy : ∀ i, i ∉ S → i ∉ T → y' i = y i) :
    |(U (Function.extend Subtype.val x y) - U (Function.extend Subtype.val x y')) -
      (U (Function.extend Subtype.val x' y) - U (Function.extend Subtype.val x' y'))| ≤
        ∑ a ∈ S, ∑ b ∈ T, k a b := by
  have hm := abs_block_mixed_difference_le (X := fun _ : ι => Y) U k h S T hST
    (Function.extend Subtype.val x' y') (Function.extend Subtype.val x y') y
  have h1 : S.piecewise (Function.extend Subtype.val x y')
      (Function.extend Subtype.val x' y') = Function.extend Subtype.val x y' := by
    funext i
    by_cases hi : i ∈ S <;> simp [extend_val_apply, hi]
  have h2 : T.piecewise y (Function.extend Subtype.val x' y') =
      Function.extend Subtype.val x' y := by
    funext i
    by_cases hi : i ∈ S
    · have hT : i ∉ T := Finset.disjoint_left.mp hST hi
      simp [extend_val_apply, hi, hT]
    · by_cases hT : i ∈ T
      · simp [hi, hT]
      · simp [hi, hT, hy i hi hT]
  have h3 : S.piecewise (Function.extend Subtype.val x y')
      (Function.extend Subtype.val x' y) = Function.extend Subtype.val x y := by
    funext i
    by_cases hi : i ∈ S <;> simp [extend_val_apply, hi]
  rw [h2, h3, h1] at hm
  refine le_of_eq_of_le (congrArg abs ?_) hm
  ring

end TiltRectangleProduct

open TiltRectangleProduct in
theorem TiltRectangleProduct.proof : TiltRectangleProduct.Stmt := by
  classical
  intro R _ _ X I _ _ _ base _ U C c M hC _ hU hM hmix E hE w fixed W weight μ cond π joint
    cost err
  set B : Finset (Site R R) := Finset.univ.biUnion E with hB
  set y₀ : Site R R → X := probPatch W w fixed with hy₀
  have hweight : Measurable weight := hU.neg.exp.ennreal_ofReal
  have hlo : 0 < ENNReal.ofReal (Real.exp (-M)) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hhi : ENNReal.ofReal (Real.exp M) < ∞ := ENNReal.ofReal_lt_top
  have hbound (q : Site R R → X) : ENNReal.ofReal (Real.exp (-M)) ≤ weight q ∧
      weight q ≤ ENNReal.ofReal (Real.exp M) := by
    have h := abs_le.mp (hM q)
    exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)),
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))⟩
  have hint {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
      (f : Y → Site R R → X) (hf : Measurable f) :
      Integrable (fun y => Real.exp (-U (f y))) ν := by
    refine Integrable.of_bound (hU.comp hf).neg.exp.aestronglyMeasurable (Real.exp M)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hM (f y))).1])
  have hcost (i : I) (A : Finset (Site R R)) : 0 ≤ cost i A :=
    mul_nonneg hC.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      (Real.exp_pos _).le)
  have hcost_eq (i : I) (A : Finset (Site R R)) :
      ∑ a ∈ E i, ∑ b ∈ A, C * Real.exp (-c * siteDist a b) = cost i A := by
    simp only [cost, Finset.mul_sum]
  have hmixed (i : I) (T : Finset (Site R R)) (hT : Disjoint (E i) T)
      (x x' : E i → X) (y y' : Site R R → X) (hy : ∀ s, s ∉ E i → s ∉ T → y' s = y s) :
      |(U (Function.extend Subtype.val x y) - U (Function.extend Subtype.val x y')) -
        (U (Function.extend Subtype.val x' y) - U (Function.extend Subtype.val x' y'))| ≤
          cost i T :=
    (hcost_eq i T) ▸ exterior_mixed_le U (fun a b => C * Real.exp (-c * siteDist a b))
      hmix (E i) T hT x x' y y' hy
  have hμ : IsProbabilityMeasure μ := by
    have h := Prescribed.withDensity_mass_regular (Measure.pi fun _ : Site R R => base)
      weight _ _ hlo hhi hbound
    exact isProbabilityMeasure_normalize h.1 h.2
  -- the one-block laws
  have hlaw (i : I) (y : Site R R → X) :
      (probPrescribedLaw (fun _ : Site R R => base) weight (Finset.univ \ E i) y).map
          (fun (q : Site R R → X) (x : E i) => q x) =
        normalize ((Measure.pi fun _ : E i => base).withDensity
          (fun a => weight (Function.extend Subtype.val a y))) :=
    probPrescribedLaw_map_block base weight hweight (Subtype.val : E i → Site R R)
      Subtype.val_injective _ (fun s => by simp) y
  refine ⟨fun i => ?_, ?_⟩
  · have hr : Measurable (fun (q : Site R R → X) (x : E i) => q x) :=
      measurable_pi_iff.mpr fun x => measurable_pi_apply _
    obtain ⟨K, hK, hKe⟩ := ProbPrescribedKernel.proof (Site R R) (fun _ => X)
      (fun _ => base) weight _ _ hlo hhi hweight hbound
    have := hK (Finset.univ \ E i)
    have htower := ProbPrescribedTower.proof (Site R R) (fun _ => X) (fun _ => base)
      weight _ _ hlo hhi hweight hbound ∅ (Finset.univ \ E i) (Finset.empty_subset _) w
      (K (Finset.univ \ E i)) (hKe _)
    have hempty : probPrescribedLaw (fun _ : Site R R => base) weight ∅ w = μ := by
      have hid : probPatch (∅ : Finset (Site R R)) w = id := by
        funext y s
        simp [probPatch]
      simp only [probPrescribedLaw, hid, id_eq, Measure.map_id, μ]
    rw [hempty] at htower
    let κ : Kernel (Site R R → X) (E i → X) :=
      (K (Finset.univ \ E i)).map (fun (q : Site R R → X) (x : E i) => q x)
    have hκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hr
    have hκe (y : Site R R → X) : κ y = normalize ((Measure.pi fun _ : E i => base).withDensity
        (fun a => weight (Function.extend Subtype.val a y))) := by
      rw [show κ y = (K (Finset.univ \ E i) y).map (fun (q : Site R R → X) (x : E i) => q x)
        from Kernel.map_apply _ hr y, hKe, hlaw]
    have hπ : π i = κ y₀ := by
      rw [hκe]
      exact hlaw i y₀
    have hmix_law : κ ∘ₘ μ = μ.map (fun (q : Site R R → X) (x : E i) => q x) := by
      rw [show κ ∘ₘ μ = (K (Finset.univ \ E i) ∘ₘ μ).map
        (fun (q : Site R R → X) (x : E i) => q x) from (Measure.map_comp _ _ hr).symm]
      exact congrArg _ htower
    have hext : Measurable (fun p : (Site R R → X) × (E i → X) =>
        Function.extend Subtype.val p.2 p.1) := by
      refine measurable_pi_iff.mpr fun s => ?_
      simp only [extend_val_apply]
      by_cases hs : s ∈ E i
      · simp only [dite_eq_left hs]
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [dite_eq_right hs]
        exact (measurable_pi_apply _).comp measurable_fst
    have hratio := EntropyExteriorRatio.proof (Site R R → X) (E i → X)
      (Measure.pi fun _ : E i => base)
      (fun p => U (Function.extend Subtype.val p.2 p.1)) κ (hU.comp hext)
      (fun y => hint _ _ (hext.comp (measurable_const.prodMk measurable_id)))
      (fun y => by
        have hm : Measurable (fun a : E i → X => Function.extend Subtype.val a y) :=
          hext.comp (measurable_const.prodMk measurable_id)
        have hi := hint (Measure.pi fun _ : E i => base) _ hm
        rw [hκe]
        exact normalize_withDensity_ofReal _ _ (hU.comp hm).neg.exp (fun _ => Real.exp_pos _)
          hi (integral_exp_pos hi))
      y₀ (cost i (Finset.univ \ E i)) (hcost _ _) μ
      (fun y' x x' => hmixed i _ Finset.disjoint_sdiff x x' y₀ y'
        (fun s hs hs' => absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩) hs'))
    rw [hmix_law, ← hπ] at hratio
    exact ⟨hπ ▸ hκ.isProbabilityMeasure y₀, hratio⟩
  -- the product comparison
  · let ρ : (Σ i, E i) → Site R R := fun p => p.2.1
    have hρ : Function.Injective ρ := by
      rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ (h : a = b)
      subst h
      obtain rfl : i = j := by
        by_contra hij
        exact Finset.disjoint_left.mp (hE i j hij) ha hb
      rfl
    let glue : (∀ i, E i → X) → Site R R → X :=
      fun z => Function.extend ρ (fun p => z p.1 p.2) w
    have hglue_mem (z : ∀ i, E i → X) (i : I) (s : Site R R) (hs : s ∈ E i) :
        glue z s = z i ⟨s, hs⟩ :=
      hρ.extend_apply (fun p => z p.1 p.2) w ⟨i, s, hs⟩
    have hglue_not (z : ∀ i, E i → X) (s : Site R R) (hs : s ∉ B) : glue z s = w s := by
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨⟨i, a, ha⟩, rfl⟩
      exact hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)
    have hmemB (s : Site R R) (hs : s ∈ B) : ∃ i, s ∈ E i := by
      simpa [hB] using hs
    have hglue_meas : Measurable glue := by
      refine measurable_pi_iff.mpr fun s => ?_
      by_cases hs : s ∈ B
      · obtain ⟨i, hi⟩ := hmemB s hs
        simp only [hglue_mem _ i s hi]
        exact (measurable_pi_apply _).comp (measurable_pi_apply i)
      · simp only [hglue_not _ s hs]
        exact measurable_const
    have hglue_update (z : ∀ i, E i → X) (i : I) (x : E i → X) :
        glue (Function.update z i x) = Function.extend Subtype.val x (glue z) := by
      funext s
      rw [extend_val_apply]
      split_ifs with hs
      · rw [hglue_mem _ i s hs, Function.update_self]
      · by_cases hsB : s ∈ B
        · obtain ⟨j, hj⟩ := hmemB s hsB
          have hji : j ≠ i := fun h => hs (h ▸ hj)
          rw [hglue_mem _ j s hj, hglue_mem _ j s hj, Function.update_of_ne hji]
        · rw [hglue_not _ s hsB, hglue_not _ s hsB]
    let anchor : ∀ i, E i → X := fun _ x => fixed x.1
    have hanchor : glue anchor = y₀ := by
      funext s
      by_cases hs : s ∈ B
      · obtain ⟨i, hi⟩ := hmemB s hs
        have hsW : s ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hs
        rw [hglue_mem _ i s hi]
        simp [y₀, probPatch, hsW, anchor]
      · have hsW : s ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩
        rw [hglue_not _ s hs]
        simp [y₀, probPatch, hsW]
    have hjoint : joint = normalize ((Measure.pi fun i => Measure.pi fun _ : E i => base).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-U (glue z))))) := by
      have hr : Measurable (fun (q : Site R R → X) (p : Σ i, E i) => q (ρ p)) :=
        measurable_pi_iff.mpr fun p => measurable_pi_apply _
      have hcurry := measurePreserving_pi_sigma_curry (I := I) (κ := fun i => E i) base
      have hfull : cond.map (fun (q : Site R R → X) (p : Σ i, E i) => q (ρ p)) =
          normalize ((Measure.pi fun _ : Σ i, E i => base).withDensity
            (fun a => weight (Function.extend ρ a w))) := by
        refine probPrescribedLaw_map_block base weight hweight ρ hρ W (fun s => ?_) w
        simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact not_congr ⟨fun ⟨i, hi⟩ => ⟨⟨i, s, hi⟩, rfl⟩,
          fun ⟨p, hp⟩ => ⟨p.1, hp ▸ p.2.2⟩⟩
      have hcomp : joint = (cond.map (fun (q : Site R R → X) (p : Σ i, E i) => q (ρ p))).map
          (fun a (i : I) (x : E i) => a ⟨i, x⟩) :=
        (Measure.map_map hcurry.measurable hr).symm
      rw [hcomp, hfull, Bg.LawTower.normalize_map _ hcurry.measurable]
      exact congrArg normalize (Bg.LawTower.map_withDensity_comp hcurry
        (F := fun z => weight (glue z)) (hweight.comp hglue_meas))
    have hπ : π = fun i => normalize ((Measure.pi fun _ : E i => base).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-U (glue (Function.update anchor i x)))))) := by
      funext i
      simp only [hglue_update, hanchor]
      exact hlaw i y₀
    have hprod := EntropyExteriorProductRatio.proof I (fun i => E i → X)
      (fun i => Measure.pi fun _ : E i => base) (fun z => U (glue z)) anchor
      (fun i => cost i (B \ E i)) (hU.comp hglue_meas) (fun i => hcost _ _)
      (hint _ _ hglue_meas)
      (fun i => hint _ _ (hglue_meas.comp (measurable_update anchor)))
      (fun i z x x' => by
        simp only [hglue_update, hanchor]
        have hm := hmixed i (B \ E i) Finset.disjoint_sdiff x x' (glue z) y₀ (fun s hs hsT => by
          have hsB : s ∉ B := fun h => hsT (Finset.mem_sdiff.mpr ⟨h, hs⟩)
          rw [← hanchor, hglue_not _ s hsB, hglue_not _ s hsB])
        refine le_of_eq_of_le (congrArg abs ?_) hm
        ring)
    rw [hjoint, hπ]
    exact hprod

end SigmaModel
