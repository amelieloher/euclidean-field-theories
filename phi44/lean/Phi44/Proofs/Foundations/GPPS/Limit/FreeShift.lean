module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeComparison
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Translation of free boxes and free-state monomials -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

@[expose] public def translateSites (U : Finset Site) (a : Site) : Finset Site :=
  U.map (Equiv.addRight a).toEmbedding

public theorem mem_translateSites {U : Finset Site} {a x : Site} :
    x + a ∈ translateSites U a ↔ x ∈ U := by
  simp [translateSites]

private noncomputable def siteTranslateEquiv (U : Finset Site) (a : Site) :
    U ≃ translateSites U a :=
  { toFun := fun x => ⟨x.val + a, mem_translateSites.mpr x.property⟩
    invFun := fun y => ⟨y.val - a, (mem_translateSites (a := a)).mp (by simpa only [sub_add_cancel] using y.property)⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val a)
    right_inv := fun y => Subtype.ext (sub_add_cancel y.val a) }

private theorem gluing_translates (U : Finset Site) (a : Site) (z : translateSites U a → ℝ) :
    shiftField a (glue (translateSites U a) z 0) = glue U (z ∘ siteTranslateEquiv U a) 0 := by
  funext x
  by_cases hx : x ∈ U
  · simp only [shiftField, glue, dite_eq_left hx, dite_eq_left (mem_translateSites.mpr hx)]
    rfl
  · simp only [shiftField, glue, dite_eq_right hx, dite_eq_right (mt mem_translateSites.mp hx),
      Pi.zero_apply]

private theorem energy_translates (g lam : ℝ) (U : Finset Site) (a : Site) (φ : Field) :
    dataLocalEnergy g (freeBondData lam (fun _ _ => 1)) (translateSites U a) φ =
      dataLocalEnergy g (freeBondData lam (fun _ _ => 1)) U (shiftField a φ) := by
  unfold dataLocalEnergy
  conv_lhs => rw [show translateSites U a = U.map (Equiv.addRight a).toEmbedding from rfl, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  have h₁ (x : Site) (k : Fin 4) :
      bondEnergy (freeBondData lam (fun _ _ => 1)) φ (x + a) k =
        bondEnergy (freeBondData lam (fun _ _ => 1)) (shiftField a φ) x k := by
    simp only [bondEnergy, shiftField, freeBondData, add_right_comm x a (unitVec k)]
  simp only [show ((Equiv.addRight a).toEmbedding) x = x + a from rfl]
  rw [← show translateSites U a = U.map (Equiv.addRight a).toEmbedding from rfl]
  simp only [add_sub_right_comm, mem_translateSites, h₁]
  rfl

/-- Joint coordinate translation takes the zero-exterior Gibbs law on
the translated region to the zero-exterior Gibbs law on the original one. -/
public theorem free_specification_translates (g lam : ℝ) (U : Finset Site) (a : Site) :
    (specification g lam 0 (translateSites U a) 0).map (shiftField a) =
      specification g lam 0 U 0 := by
  let D := freeBondData lam (fun _ _ => 1)
  have hd : D = SiteData.uniform lam 0 := rfl
  rw [← dataSpecification_uniform, ← dataSpecification_uniform, ← hd]
  let e := siteTranslateEquiv U a
  let T := MeasurableEquiv.piCongrLeft (fun _ : U => ℝ) e.symm
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : U => ℝ) e.symm
  have hcomp (z : translateSites U a → ℝ) : T z = z ∘ e := by
    funext x
    simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hw (z : translateSites U a → ℝ) :
      dataWeight g D (translateSites U a) 0 z = dataWeight g D U 0 (T z) := by
    unfold dataWeight
    rw [energy_translates, gluing_translates, hcomp]
  have hshift : Measurable (shiftField a) := by unfold shiftField; fun_prop
  suffices H : ∀ f : Field → ℝ≥0∞, Measurable f →
      (∫⁻ φ, f φ ∂(dataSpecification g D (translateSites U a) 0).map (shiftField a)) =
        ∫⁻ φ, f φ ∂dataSpecification g D U 0 by
    refine Measure.ext fun s hs => ?_
    simpa [lintegral_indicator hs] using H (s.indicator fun _ => 1)
      (measurable_const.indicator hs)
  intro f hf
  rw [lintegral_map hf hshift]
  change (∫⁻ φ, (f ∘ shiftField a) φ ∂dataSpecification g D (translateSites U a) 0) = _
  rw [data_zero_lintegral g lam _ (fun _ _ => 1) (hf.comp hshift),
    data_zero_lintegral g lam _ (fun _ _ => 1) hf]
  have hw' (z : translateSites U a → ℝ) :
      dataWeight g (freeBondData lam (fun _ _ => 1)) (translateSites U a) 0 z =
      dataWeight g (freeBondData lam (fun _ _ => 1)) U 0 (T z) := hw z
  simp only [Function.comp_apply, hw', gluing_translates]
  simp only [← show ∀ z, T z = z ∘ siteTranslateEquiv U a from hcomp]
  congr 1
  · exact congrArg Inv.inv (hT.lintegral_comp_emb T.measurableEmbedding _)
  · exact hT.lintegral_comp_emb T.measurableEmbedding (fun z => dataWeight g D U 0 z * f (glue U z 0))

private theorem free_monomial_shift_le (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {n : ℕ} (xs : Fin n → Site) (a : Site) :
    (∫ φ, ∏ i, φ (xs i) ∂freeState g lam) ≤
      ∫ φ, ∏ i, φ (xs i + a) ∂freeState g lam := by
  let L (ys : Fin n → Site) (r : ℕ) := ∫ φ, ∏ i, φ (ys i) ∂boxGibbs g lam r
  let m (ys : Fin n → Site) := ∫ φ, ∏ i, φ (ys i) ∂freeState g lam
  have hlim (ys : Fin n → Site) : Tendsto (L ys) atTop (𝓝 (m ys)) := by
    have H := free_monomial_weakening_limit hm hf hg lam ys ∅ (fun _ => 0)
    simpa only [weakeningLog, Finset.sum_empty, neg_zero, Real.exp_zero, mul_one] using H.2.2
  let ys (i : Fin n) := xs i + a
  apply le_of_tendsto (hlim xs)
  filter_upwards [eventually_all.mpr fun i => eventually_mem_box (xs i)] with r hr
  have hT : ∀ᶠ t in atTop, translateSites (box r) a ⊆ box t :=
    (eventually_all_finset _).mpr fun x _ => eventually_mem_box x
  have hmap := free_specification_translates g lam (box r) a
  have hshift : Measurable (shiftField a) := by unfold shiftField; fun_prop
  have hmeas : Measurable (fun φ : Field => ∏ i, φ (xs i)) := by fun_prop
  have hident : L xs r = ∫ φ, ∏ i, φ (ys i) ∂specification g lam 0 (translateSites (box r) a) 0 := by
    unfold L boxGibbs
    rw [← hmap, integral_map hshift.aemeasurable hmeas.aestronglyMeasurable]
    rfl
  apply ge_of_tendsto (hlim ys)
  filter_upwards [hT] with t ht
  rw [hident]
  have hb (x : Site) (k : Fin 4) : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have H := free_bond_monomial_mono_volume hm hGG hg lam ht (fun _ _ => 1) hb ys
    (fun i => mem_translateSites.mpr (hr i))
  rwa [show freeBondData lam (fun _ _ => 1) = SiteData.uniform lam 0 from rfl,
    dataSpecification_uniform, dataSpecification_uniform] at H

/-- The moment of any finite spin monomial is invariant under translation
in the free Gibbs state. Volume monotonicity compares each translated
box with any larger box, and the opposite translation reverses the bound. -/
public theorem free_monomial_shift (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {n : ℕ} (xs : Fin n → Site) (a : Site) :
    (∫ φ, ∏ i, φ (xs i + a) ∂freeState g lam) =
      ∫ φ, ∏ i, φ (xs i) ∂freeState g lam := by
  apply le_antisymm _ (free_monomial_shift_le hm hGG hf hg lam xs a)
  simpa only [add_neg_cancel_right] using
    free_monomial_shift_le hm hGG hf hg lam (fun i => xs i + a) (-a)

end Phi44.Proofs.GPPSLimit
