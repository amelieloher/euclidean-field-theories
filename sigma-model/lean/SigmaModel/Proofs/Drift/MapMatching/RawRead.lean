module

public import SigmaModel.Proofs.Drift.MapMatching.RawFold
import all SigmaModel.Proofs.Drift.Ward.Energy
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Drift.FiniteSide.Polynomial
import SigmaModel.Proofs.Drift.FiniteSide.PolyCoefficients
import all SigmaModel.Proofs.Drift.FiniteSide.SquareWeights

/-!
# Reading the chart energy from its local patterns, L2181–L2192

Near zero the smooth vertex Gram agrees with the common spin chart.
The projected label patterns give exactly the unmasked polynomial terms.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapMatching

noncomputable section

variable {X : Type} [AddCommGroup X] [Fintype X]

private theorem vertexEnergy_anchor {d : ℕ} {R J : Type} [Fintype J] [DecidableEq J]
    (P : Periods X) (a : R → ℝ) (ha : Summable (fun r => |a r|))
    (η : R → J → Lattice) (f : (J → Amb d) → ℝ) (u : X → Amb d) :
    vertexFamilyEnergy P a η f u =
      ∑ o : X, ∑' r, a r * f (fun j => u (o + P.proj (η r j))) := by
  rw [vertexFamilyEnergy_eq P a ha]
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum]
  intro o _
  let b (l : J → X) := f (fun j => u (l j))
  let C := ∑ l : J → X, |b l|
  refine (ha.mul_right C).of_norm_bounded fun r => ?_
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact Finset.single_le_sum (f := fun l => |b l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (fun j => o + P.proj (η r j)))

omit [Fintype X] in
private theorem fold_conv_relative (P : Periods X) (κ : Lattice → ℝ) (x y : X) :
    foldKernel P.lift P.proj (convKer κ) x y = ∑' z : {z : Lattice // P.proj z = y-x}, κ z := by
  let e : {z : Lattice // P.proj z = y-x} ≃ {z : Lattice // P.proj z = y} :=
    { toFun := fun z => ⟨z.val + P.lift x, by rw [map_add, z.property, P.proj_lift]; abel⟩
      invFun := fun z => ⟨z.val - P.lift x, by rw [map_sub, z.property, P.proj_lift]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun z => Subtype.ext (sub_add_cancel _ _) }
  unfold foldKernel
  rw [← e.tsum_eq]
  exact tsum_congr fun z => by simp [e, convKer]

theorem finiteRawKinetic_eq {d : ℕ} (P : Periods X) (κ : Lattice → ℝ)
    (hκ : Summable (fun z => |κ z|)) (u : X → Amb d) :
    finiteRawKinetic P κ u =
      (∑ x, ∑ y, foldKernel P.lift P.proj (convKer κ) x y * vertexGram (u x) (u y))/2 := by
  rw [finiteRawKinetic, vertexEnergy_anchor P κ hκ]
  simp only [kineticVertex, kineticLabels, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
    add_zero, ← mul_div_assoc, tsum_div_const, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [DriftFiniteSide.tsum_group_by P.proj κ hκ (fun z => vertexGram (u x) (u (x+z)))]
  calc
    _ = ∑ y : X, foldKernel P.lift P.proj (convKer κ) x (x+y) *
        vertexGram (u x) (u (x+y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [fold_conv_relative, add_sub_cancel_left]
    _ = _ := Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

omit [AddCommGroup X] [Fintype X] in
private theorem gram_chart_near {d : ℕ} {u : X → Amb d} (hu : ∀ x, ‖u x‖^2 ≤ 1/4)
    (x y : X) : vertexGram (u x) (u y) =
      inner ℝ (driftChartSpin (u x) : Amb (d+1)) (driftChartSpin (u y) : Amb (d+1)) := by
  have h x := show ‖u x‖ < 1 by nlinarith [hu x,norm_nonneg (u x)]
  rw [DriftWard.chartSpin_val (h x), DriftWard.chartSpin_val (h y)]
  exact vertexGram_chart _ _ (hu x) (hu y)

omit [AddCommGroup X] [Fintype X] in
private theorem tangent_chart_near {d : ℕ} {u : X → Amb d} (hu : ∀ x, ‖u x‖^2 ≤ 1/4)
    (x y z : X) :
    vertexTang (u x) (u y) (u z) =
      DriftWard.localGram (fun b c => inner ℝ (driftChartSpin (u b) : Amb (d+1))
        (driftChartSpin (u c) : Amb (d+1))) x y z := by
  simp only [vertexTang, DriftWard.localGram, gram_chart_near hu]

omit [Fintype X] in
private theorem poly_read_label (P : Periods X) (o : X) (g : Bool × Bool × Bool)
    {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) (i : Fin m) :
    DriftWard.projectedLabels P o g r i =
      (o + P.proj (polyLabels g r (some (i,false))),
        o + P.proj (polyLabels g r (some (i,true)))) := by
  have hp : toLattice (toPlane (P.lift o)) = P.lift o := by
    ext i
    fin_cases i <;> rfl
  simp only [DriftWard.projectedLabels, polyLabels, LocSiteSums.toLattice_add, hp, map_add,
    P.proj_lift]

omit [Fintype X] in
private theorem compensation_read_label (P : Periods X) (o : X) (i : Fin 2) :
    P.proj (toLattice (toPlane (P.lift o) + step 0 0 i)) =
      o + P.proj (compensationLabels (some (i,false))) ∧
    P.proj (toLattice (toPlane (P.lift o) - step 0 0 i)) =
      o + P.proj (compensationLabels (some (i,true))) := by
  have hp : toLattice (toPlane (P.lift o)) = P.lift o := by
    ext i
    fin_cases i <;> rfl
  constructor
  · simp [LocSiteSums.toLattice_add, LocSiteSums.toLattice_step, hp, P.proj_lift,
      compensationLabels]
  · rw [sub_eq_add_neg, LocSiteSums.toLattice_add, hp, map_add, P.proj_lift]
    rw [DriftFiniteSide.toLattice_neg, LocSiteSums.toLattice_step]
    rfl

omit [Fintype X] in
private theorem polyTerm_chart_read {d k : ℕ} (P : Periods X)
    (u : X → Amb d) (hu : ∀ x, ‖u x‖^2 ≤ 1/4) (o : X)
    (r : Fin k → Site 0 0 × Site 0 0) :
    polyTermOn Finset.univ r (toPlane (P.lift o)) (P.extend (fun x => driftChartSpin (u x))) =
      (∑ g : Bool × Bool × Bool, polyVertex (fun j => u (o + P.proj (polyLabels g r j)))) / 8 -
      (if k = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0) *
        compensatingVertex (fun j => u (o + P.proj (compensationLabels j))) := by
  have h8 : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  rw [DriftWard.polyTerm_gram]
  simp only [Finset.card_univ,h8, Nat.cast_ofNat, polyVertex, DriftWard.affineCorrection,
    DriftWard.unitGram, compensatingVertex, polyLabels, compensationLabels, map_zero, add_zero]
  simp_rw [poly_read_label P o _ r, tangent_chart_near hu]
  have he (i : Fin 2) := compensation_read_label P o i
  simp_rw [(he _).1, (he _).2]
  rw [Finset.sum_add_distrib]
  rfl

private theorem pattern_value_summable {d : ℕ} {R J : Type} [Fintype J] [DecidableEq J]
    (P : Periods X) (a : R → ℝ) (ha : Summable (fun r => |a r|)) (η : R → J → Lattice)
    (f : (J → Amb d) → ℝ) (o : X) (u : X → Amb d) :
    Summable (fun r => a r * f (fun j => u (o + P.proj (η r j)))) := by
  let b (l : J → X) := f (fun j => u (l j))
  let C := ∑ l : J → X, |b l|
  refine (ha.mul_right C).of_norm_bounded fun r => ?_
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact Finset.single_le_sum (f := fun l => |b l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (fun j => o + P.proj (η r j)))

theorem finiteRawPolynomialFamily_eq {d : ℕ} (P : Periods X)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {p : ℕ × ℕ} (hp : p ∈ polyOrders) (u : X → Amb d) (hu : ∀ x, ‖u x‖^2 ≤ 1/4) :
    finiteRawPolynomialFamily P a p u =
      ∑ o, ∑' r, a p.1 p.2 r *
        polyTermOn Finset.univ r (toPlane (P.lift o))
          (P.extend (fun x => driftChartSpin (u x))) := by
  obtain ⟨habs,hsub⟩ := DriftFiniteSide.poly_coef_summable ha p hp
  have he (g : Bool × Bool × Bool) := vertexEnergy_anchor P (a p.1 p.2) habs
    (polyLabels g) polyVertex u
  have hc := vertexEnergy_anchor P (fun _ : Unit => affineSubtractionCoeff a p)
    Summable.of_finite (fun _ => compensationLabels) compensatingVertex u
  unfold finiteRawPolynomialFamily finiteRawPoly finiteRawCompensation
  simp only [he, hc, tsum_fintype, Fintype.sum_unique]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  let f (g : Bool × Bool × Bool) (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    a p.1 p.2 r * polyVertex (fun j => u (o + P.proj (polyLabels g r j)))
  let A (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    a p.1 p.2 r * (if p.2 = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0)
  let c := compensatingVertex (fun j => u (o + P.proj (compensationLabels j)))
  have hf (g : Bool × Bool × Bool) : Summable (f g) :=
    pattern_value_summable P _ habs (polyLabels g) polyVertex o u
  have hA : Summable A := by
    simpa only [A, DriftFiniteSide.affineSubtraction] using hsub.of_abs
  simp only [polyTerm_chart_read P u hu o, mul_sub, ← mul_div_assoc, Finset.mul_sum, ← mul_assoc]
  rw [← Finset.mul_sum]
  change (1/8 : ℝ) * (∑ g, ∑' r, f g r) - (∑' r, A r) * c =
    ∑' r, ((∑ g, f g r) / 8 - A r * c)
  rw [Summable.tsum_sub ((summable_sum fun g _ => hf g).div_const _) (hA.mul_right c),
    tsum_div_const, Summable.tsum_finsetSum (fun g _ => hf g), tsum_mul_right]
  ring

theorem finiteRawEnergy_read {d : ℕ} (P : Periods X)
    {κ : Lattice → ℝ} (hκ : Summable (fun z => |κ z|))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K) (t : ℝ) :
    (fun u : X → Amb d =>
      driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (u x)) t) =ᶠ[𝓝 0]
      fun u => ∑ j : Fin 3, t ^ j.val * finiteRawEnergyCoeff P κ a j u := by
  have hsmall (x : X) : ∀ᶠ u : X → Amb d in 𝓝 0, ‖u x‖^2 ≤ 1/4 := by
    have hc : Continuous (fun u : X → Amb d => ‖u x‖^2) :=
      (continuous_apply x).norm.pow 2
    exact (hc.continuousAt.eventually_lt continuousAt_const (by norm_num)).mono fun _ h => h.le
  filter_upwards [Filter.eventually_all.mpr hsmall] with u hu
  have hK := finiteRawKinetic_eq P κ hκ u
  simp_rw [gram_chart_near hu] at hK
  have hP := fun p hp => finiteRawPolynomialFamily_eq P ha (p := p) hp u hu
  unfold driftFormalEnergy finiteRawEnergyCoeff
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, one_mul, pow_one, hK, polyOrders]
  norm_num [Finset.filter_insert, Finset.filter_singleton]
  rw [hP (1,1) (by decide), hP (1,2) (by decide), hP (2,1) (by decide),
    hP (2,2) (by decide), hP (2,3) (by decide)]
  ring

end
end SigmaModel.DriftMapMatching
