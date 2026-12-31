module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeTilt
public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Cutting the boundary of a box with weakened bond couplings -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit

private theorem cut_glue_in (U : Finset Site) (ζ : U → ℝ) {x : Site} (hx : x ∈ U) :
    glue U ζ 0 x = ζ ⟨x, hx⟩ := by
  simp only [glue, dite_eq_left hx]

private theorem cut_glue_out (U : Finset Site) (ζ : U → ℝ) {x : Site} (hx : x ∉ U) :
    glue U ζ 0 x = 0 := by
  simp only [glue, dite_eq_right hx, Pi.zero_apply]

private theorem cut_directional_squares (U : Finset Site) (φ : Field)
    (hφ : ∀ x ∉ U, φ x = 0) (v : Site) :
    (∑ x ∈ U, (φ (x + v) ^ 2 / 2 + if x - v ∈ U then 0 else φ x ^ 2 / 2)) =
      ∑ x ∈ U, φ x ^ 2 / 2 := by
  classical
  have ht : (∑ x ∈ U, φ (x + v) ^ 2 / 2) =
      ∑ x ∈ U, if x - v ∈ U then φ x ^ 2 / 2 else 0 := by
    calc
      _ = ∑ x ∈ U, if x + v ∈ U then φ (x + v) ^ 2 / 2 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x + v ∈ U
        · rw [ite_eq_left hx]
        · simp only [ite_eq_right hx, hφ _ hx, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
      _ = _ := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_nbij' (· + v) (· - v) ?_ ?_ ?_ ?_ fun _ _ => rfl
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.2, by simpa only [add_sub_cancel_right] using hx.1⟩
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.2, by simpa only [sub_add_cancel] using hx.1⟩
        · intro x _
          exact add_sub_cancel_right x v
        · intro x _
          exact sub_add_cancel x v
  rw [Finset.sum_add_distrib, ht, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp

private theorem cut_directional_energy (D : SiteData Site) (U : Finset Site) (φ : Field)
    (hφ : ∀ x ∉ U, φ x = 0) (k : Fin 4) :
    (∑ x ∈ U, (bondEnergy D φ x k +
      if x - unitVec k ∈ U then 0 else bondEnergy D φ (x - unitVec k) k)) =
    ∑ x ∈ U, (φ x ^ 2 - D.bond x k * φ x * φ (x + unitVec k)) := by
  classical
  calc
    _ = ∑ x ∈ U, ((φ x ^ 2 / 2 - D.bond x k * φ x * φ (x + unitVec k)) +
        (φ (x + unitVec k) ^ 2 / 2 + if x - unitVec k ∈ U then 0 else φ x ^ 2 / 2)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold bondEnergy
      by_cases hx : x - unitVec k ∈ U
      · simp only [ite_eq_left hx]
        ring
      · simp only [ite_eq_right hx, sub_add_cancel, hφ _ hx]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, cut_directional_squares U φ hφ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring

private theorem cut_energy_zero_exterior (g lam : ℝ) (bond : Site → Fin 4 → ℝ)
    (U : Finset Site) (φ : Field) (hφ : ∀ x ∉ U, φ x = 0) :
    dataLocalEnergy g ⟨fun _ => lam, fun _ => 0, bond⟩ U φ =
      ∑ x ∈ U, ((lam / 2 + 4) * φ x ^ 2 + g / 4 * φ x ^ 4 -
        ∑ k, bond x k * φ x * φ (x + unitVec k)) := by
  classical
  let D : SiteData Site := ⟨fun _ => lam, fun _ => 0, bond⟩
  have hb : (∑ x ∈ U, ∑ k, (bondEnergy D φ x k +
      if x - unitVec k ∈ U then 0 else bondEnergy D φ (x - unitVec k) k)) =
      ∑ x ∈ U, ∑ k, (φ x ^ 2 - D.bond x k * φ x * φ (x + unitVec k)) := by
    rw [Finset.sum_comm]
    simp_rw [cut_directional_energy D U φ hφ]
    rw [Finset.sum_comm]
  change dataLocalEnergy g D U φ = _
  unfold dataLocalEnergy
  dsimp only [D]
  simp only [zero_mul, sub_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Cutting the bonds that join a region to its complement. -/
@[expose] public noncomputable def cutBoundaryBonds (U : Finset Site) (b : Site → Fin 4 → ℝ)
    (x : Site) (k : Fin 4) : ℝ := by
  classical
  exact if (x ∈ U ↔ x + unitVec k ∈ U) then b x k else 0

private theorem cut_boundary_energy (g lam : ℝ) (c : Site → Fin 4 → ℝ) {U V : Finset Site} (hd : Disjoint U V)
    (a : U → ℝ) (b : V → ℝ) :
    dataLocalEnergy g (freeBondData lam (cutBoundaryBonds U c)) (U ∪ V)
        (glue (U ∪ V) (Equiv.piFinsetUnion (fun _ => ℝ) hd (a, b)) 0) =
      dataLocalEnergy g (freeBondData lam c) U (glue U a 0) +
      dataLocalEnergy g (freeBondData lam c) V (glue V b 0) := by
  classical
  let ζ := Equiv.piFinsetUnion (fun _ => ℝ) hd (a, b)
  let φ := glue (U ∪ V) ζ 0
  let φU := glue U a 0
  let φV := glue V b 0
  have hU {x} (hx : x ∈ U) : φ x = φU x := by
    dsimp only [φ, φU, ζ]
    rw [cut_glue_in _ _ (Finset.mem_union_left V hx), cut_glue_in _ _ hx]
    exact Equiv.piFinsetUnion_left _ hd hx _
  have hV {x} (hx : x ∈ V) : φ x = φV x := by
    dsimp only [φ, φV, ζ]
    rw [cut_glue_in _ _ (Finset.mem_union_right U hx), cut_glue_in _ _ hx]
    exact Equiv.piFinsetUnion_right _ hd hx _
  change dataLocalEnergy g (freeBondData lam (cutBoundaryBonds U c)) (U ∪ V) φ =
    dataLocalEnergy g (freeBondData lam c) U φU +
      dataLocalEnergy g (freeBondData lam c) V φV
  have hout : ∀ x ∉ U ∪ V, φ x = 0 := fun _ => cut_glue_out _ ζ
  have houtU : ∀ x ∉ U, φU x = 0 := fun _ => cut_glue_out _ a
  have houtV : ∀ x ∉ V, φV x = 0 := fun _ => cut_glue_out _ b
  rw [freeBondData, cut_energy_zero_exterior _ _ _ _ _ hout,
    freeBondData, cut_energy_zero_exterior _ _ _ _ _ houtU,
    cut_energy_zero_exterior _ _ _ _ _ houtV, Finset.sum_union hd]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [hU hx]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hy : x + unitVec k ∈ U
    · simp only [cutBoundaryBonds, iff_of_true hx hy, ite_true, hU hy]
    · simp only [cutBoundaryBonds, show ¬ (x ∈ U ↔ x + unitVec k ∈ U) from fun he => hy (he.mp hx),
        ite_false, houtU _ hy, zero_mul, mul_zero]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxu : x ∉ U := fun h => Finset.disjoint_left.mp hd h hx
    rw [hV hx]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hyv : x + unitVec k ∈ V
    · have hyu : x + unitVec k ∉ U := fun h => Finset.disjoint_left.mp hd h hyv
      simp only [cutBoundaryBonds, iff_of_false hxu hyu, ite_true, hV hyv]
    · rw [houtV _ hyv, mul_zero]
      by_cases hyu : x + unitVec k ∈ U
      · simp only [cutBoundaryBonds, show ¬ (x ∈ U ↔ x + unitVec k ∈ U) from fun he => hxu (he.mpr hyu),
          ite_false, zero_mul]
      · simp only [cutBoundaryBonds, iff_of_false hxu hyu, ite_true,
          hout _ (Finset.notMem_union.mpr ⟨hyu, hyv⟩), mul_zero]

private theorem boxData_probability (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (U : Finset Site) (b : Site → Fin 4 → ℝ)
    (hb : ∀ x k, b x k ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (dataSpecification g (freeBondData lam b) U 0) := by
  obtain ⟨_, hbox, _, _, _⟩ := hm g hg {(lam, (0 : ℝ))} isCompact_singleton
  exact (hbox _ ⟨fun _ => Set.mem_singleton _, hb⟩ _ ∅ (Finset.empty_subset _) 0 0
    (by intro; simp)).1

private theorem boxData_normalizer (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (U : Finset Site) (b : Site → Fin 4 → ℝ)
    (hb : ∀ x k, b x k ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ z, dataWeight g (freeBondData lam b) U 0 z) ≠ 0 ∧
      (∫⁻ z, dataWeight g (freeBondData lam b) U 0 z) ≠ ⊤ := by
  let : IsProbabilityMeasure (dataSpecification g (freeBondData lam b) U 0) :=
    boxData_probability hm hg lam U b hb
  have hh := data_zero_lintegral g lam U b (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [lintegral_const, measure_univ, mul_one] at hh
  exact ⟨fun h => by simp [h] at hh, fun h => by simp [h] at hh⟩

/-- The restriction to the first component after cutting the cross bonds. -/
public theorem cut_boundary_marginal (hm : GibbsMoments.Stmt) {g : ℝ} (hg : 0 < g)
    (lam : ℝ) (c : Site → Fin 4 → ℝ) (hc : ∀ x k, c x k ∈ Set.Icc (0 : ℝ) 1)
    {U V : Finset Site} (hd : Disjoint U V) :
    (dataSpecification g (freeBondData lam (cutBoundaryBonds U c)) (U ∪ V) 0).map
      (fun φ => glue U (restrictTo U φ) 0) =
      dataSpecification g (freeBondData lam c) U 0 := by
  classical
  let e := MeasurableEquiv.piFinsetUnion (fun _ : Site => ℝ) hd
  have he := volume_preserving_piFinsetUnion (fun _ : Site => ℝ) hd
  let w := dataWeight g (freeBondData lam (cutBoundaryBonds U c)) (U ∪ V) 0
  let u := dataWeight g (freeBondData lam c) U 0
  let v := dataWeight g (freeBondData lam c) V 0
  let Zu := ∫⁻ a, u a
  let Zv := ∫⁻ b, v b
  have hw (z : (U → ℝ) × (V → ℝ)) : w (e z) = u z.1 * v z.2 := by
    obtain ⟨a, b⟩ := z
    dsimp only [w, u, v, dataWeight]
    change ENNReal.ofReal (Real.exp (-dataLocalEnergy g (freeBondData lam (cutBoundaryBonds U c)) (U ∪ V)
      (glue (U ∪ V) (Equiv.piFinsetUnion (fun _ => ℝ) hd (a, b)) 0))) = _
    rw [cut_boundary_energy g lam c hd, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hevol : (volume : Measure ((U → ℝ) × (V → ℝ))) = volume.prod volume := Measure.volume_eq_prod _ _
  have hZ : (∫⁻ ζ, w ζ) = Zu * Zv := by
    rw [← he.lintegral_comp_emb e.measurableEmbedding w]
    change (∫⁻ z, w (e z)) = Zu * Zv
    simp_rw [hw]
    rw [hevol, lintegral_prod_mul (measurable_dataWeight_zero _ _ _ _).aemeasurable
      (measurable_dataWeight_zero _ _ _ _).aemeasurable]
  have hcoord (z : (U → ℝ) × (V → ℝ)) :
      restrictTo U (glue (U ∪ V) (e z) 0) = z.1 := by
    obtain ⟨a, b⟩ := z
    funext x
    change glue (U ∪ V) (e (a, b)) 0 x = a x
    rw [cut_glue_in _ _ (Finset.mem_union_left V x.2)]
    change Equiv.piFinsetUnion (fun _ => ℝ) hd (a, b) _ = a x
    exact Equiv.piFinsetUnion_left _ hd x.2 _
  have hmap : Measurable (fun φ => glue U (restrictTo U φ) 0) :=
    (measurable_glue U 0).comp U.continuous_restrict.measurable
  apply Measure.ext_of_lintegral
  intro f hf
  have hleft := data_zero_lintegral g lam (U ∪ V) (cutBoundaryBonds U c) (hf.comp hmap)
  simp only [Function.comp_apply] at hleft
  rw [lintegral_map hf hmap, hleft, data_zero_lintegral g lam U c hf]
  change (∫⁻ ζ, w ζ)⁻¹ *
      (∫⁻ ζ, w ζ * f (glue U (restrictTo U (glue (U ∪ V) ζ 0)) 0)) =
    Zu⁻¹ * ∫⁻ a, u a * f (glue U a 0)
  rw [hZ, ← he.lintegral_comp_emb e.measurableEmbedding
    (fun ζ => w ζ * f (glue U (restrictTo U (glue (U ∪ V) ζ 0)) 0))]
  change (Zu * Zv)⁻¹ * (∫⁻ z, w (e z) * f (glue U (restrictTo U (glue (U ∪ V) (e z) 0)) 0)) = _
  simp_rw [hw, hcoord]
  have hp (z : (U → ℝ) × (V → ℝ)) :
      u z.1 * v z.2 * f (glue U z.1 0) = (u z.1 * f (glue U z.1 0)) * v z.2 := by ac_rfl
  simp_rw [hp]
  have ha : Measurable (fun a => u a * f (glue U a 0)) :=
    (measurable_dataWeight_zero _ _ _ _).mul (hf.comp (measurable_glue U 0))
  have hb : Measurable v := measurable_dataWeight_zero _ _ _ _
  rw [hevol, lintegral_prod_mul ha.aemeasurable hb.aemeasurable]
  have hu := boxData_normalizer hm hg lam U c hc
  have hv := boxData_normalizer hm hg lam V c hc
  change (Zu * Zv)⁻¹ * ((∫⁻ a, u a * f (glue U a 0)) * Zv) = _
  rw [ENNReal.mul_inv (Or.inl hu.1) (Or.inr hv.1)]
  calc
    _ = (Zu⁻¹ * (∫⁻ a, u a * f (glue U a 0))) * (Zv⁻¹ * Zv) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hv.1 hv.2, mul_one]

/-- The zero-exterior density in a region only depends on the couplings
whose two endpoints belong to that region. -/
public theorem free_bond_data_congr (g lam : ℝ) (U : Finset Site)
    {b b' : Site → Fin 4 → ℝ}
    (h : ∀ x ∈ U, ∀ k, x + unitVec k ∈ U → b x k = b' x k) :
    dataSpecification g (freeBondData lam b) U 0 = dataSpecification g (freeBondData lam b') U 0 := by
  classical
  have hw : dataWeight g (freeBondData lam b) U 0 = dataWeight g (freeBondData lam b') U 0 := by
    funext z
    unfold dataWeight
    let φ := glue U z 0
    have hφ : ∀ x ∉ U, φ x = 0 := fun _ hx => cut_glue_out U z hx
    change ENNReal.ofReal (Real.exp (-dataLocalEnergy g (freeBondData lam b) U φ)) =
      ENNReal.ofReal (Real.exp (-dataLocalEnergy g (freeBondData lam b') U φ))
    rw [freeBondData, freeBondData, cut_energy_zero_exterior _ _ _ _ _ hφ,
      cut_energy_zero_exterior _ _ _ _ _ hφ]
    congr 3
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases h' : x + unitVec k ∈ U
    · rw [h x hx k h']
    · rw [hφ _ h', mul_zero, mul_zero]
  unfold dataSpecification
  rw [hw]

/-- At fixed nonnegative couplings a monomial supported in a smaller
zero-exterior box has a smaller mean. This applies also to a coupling
table with local bonds weakened. -/
public theorem free_bond_monomial_mono_volume (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    {U T : Finset Site} (hUT : U ⊆ T) (b : Site → Fin 4 → ℝ)
    (hb : ∀ x k, b x k ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (xs : Fin n → Site)
    (hxs : ∀ i, xs i ∈ U) :
    (∫ φ, ∏ i, φ (xs i) ∂dataSpecification g (freeBondData lam b) U 0) ≤
      ∫ φ, ∏ i, φ (xs i) ∂dataSpecification g (freeBondData lam b) T 0 := by
  classical
  rw [← Finset.union_sdiff_of_subset hUT]
  let f (φ : Field) := ∏ i, φ (xs i)
  have hf : Continuous f := continuous_finsetProd _ fun i _ => continuous_apply (xs i)
  have hf' : Measurable (fun φ => glue U (restrictTo U φ) 0) :=
    (measurable_glue U 0).comp U.continuous_restrict.measurable
  have hcomp (φ : Field) : f (glue U (restrictTo U φ) 0) = f φ :=
    Finset.prod_congr rfl fun i _ => cut_glue_in _ _ (hxs i)
  change (∫ φ, f φ ∂dataSpecification g (freeBondData lam b) U 0) ≤ _
  rw [← cut_boundary_marginal hm hg lam b hb (Finset.disjoint_sdiff : Disjoint U (T \ U)),
    integral_map hf'.aemeasurable hf.aestronglyMeasurable]
  simp_rw [hcomp]
  refine ((hGG g hg).2 (U ∪ (T \ U)) (freeBondData lam (cutBoundaryBonds U b))
    (freeBondData lam b) n xs (fun _ => le_rfl) (fun x k => ?_)).2.1
    (fun _ => rfl) (fun _ => le_rfl) fun x k => ?_
  · change 0 ≤ cutBoundaryBonds U b x k
    unfold cutBoundaryBonds
    split
    · exact (hb x k).1
    · exact le_rfl
  · change cutBoundaryBonds U b x k ≤ b x k
    unfold cutBoundaryBonds
    split
    · exact le_rfl
    · exact (hb x k).1

/-- The finite-volume comparison used in the proof of GPPS Proposition
2.10. A weakening outside the smaller region leaves its mean unchanged
and places the weakened larger-volume mean between the two original
box means. -/
public theorem free_bond_monomial_sandwich (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    {U T : Finset Site} (hUT : U ⊆ T) (b b' : Site → Fin 4 → ℝ)
    (hb : ∀ x k, b' x k ∈ Set.Icc (0 : ℝ) 1)
    (hweak : ∀ x k, b' x k ≤ b x k)
    (hinterior : ∀ x ∈ U, ∀ k, x + unitVec k ∈ U → b x k = b' x k)
    {n : ℕ} (xs : Fin n → Site) (hxs : ∀ i, xs i ∈ U) :
    (∫ φ, ∏ i, φ (xs i) ∂dataSpecification g (freeBondData lam b) U 0) ≤
      (∫ φ, ∏ i, φ (xs i) ∂dataSpecification g (freeBondData lam b') T 0) ∧
    (∫ φ, ∏ i, φ (xs i) ∂dataSpecification g (freeBondData lam b') T 0) ≤
      ∫ φ, ∏ i, φ (xs i) ∂dataSpecification g (freeBondData lam b) T 0 := by
  constructor
  · rw [free_bond_data_congr g lam U hinterior]
    exact free_bond_monomial_mono_volume hm hGG hg lam hUT b' hb xs hxs
  · exact ((hGG g hg).2 T (freeBondData lam b') (freeBondData lam b) n xs
      (fun _ => le_rfl) (fun x k => (hb x k).1)).2.1 (fun _ => rfl) (fun _ => le_rfl) hweak

end Phi44.Proofs.GPPSLimit
