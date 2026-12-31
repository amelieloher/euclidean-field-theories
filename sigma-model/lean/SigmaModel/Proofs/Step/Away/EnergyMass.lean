module

public import SigmaModel.Proofs.Step.Exact.EnergyRows
public import SigmaModel.Proofs.Obs.EdgeMap.Gradient
public import SigmaModel.Proofs.Step.RestoreExponent.EnergyStar
public import SigmaModel.Proofs.Step.Nominal.EnergyRows

/-! The normalized affine energy mass of EnergyTerms (L2068–L2074).
The form's second moment fixes the trace of the squared first moments of its energy rows. -/

public section

namespace SigmaModel.Away

open Classical FormalContraction ExactMatch ObsFold

/-- The first moment of a difference of a translated row with finite first moment. -/
theorem shifted_difference_moment {f : Lattice → ℝ}
    (hf : Summable f) (hm : ∀ μ, Summable (fun y => f y * (y μ : ℝ)))
    (x : Lattice) (μ : Fin 2) :
    Summable (fun y => (f (y-x) - f y) * (y μ : ℝ)) ∧
      moment (fun y => f (y-x) - f y) μ = (x μ : ℝ) * ∑' y, f y := by
  let e : Lattice ≃ Lattice := Equiv.addRight x
  have he (y : Lattice) : f (e y - x) * (e y μ : ℝ) =
      f y * (y μ : ℝ) + f y * (x μ : ℝ) := by
    simp [e, Int.cast_add, mul_add]
  have hs : Summable (fun y => f (y-x) * (y μ : ℝ)) := by
    apply e.summable_iff.mp
    exact ((hm μ).add (hf.mul_right _)).congr fun y => (he y).symm
  have hsum : ∑' y, f (y-x) * (y μ : ℝ) =
      (∑' y, f y * (y μ : ℝ)) + (∑' y, f y) * (x μ : ℝ) := by
    rw [← e.tsum_eq]
    simp only [he, (hm μ).tsum_add (hf.mul_right _), tsum_mul_right]
  constructor
  · simpa only [sub_mul] using hs.sub (hm μ)
  · unfold moment
    simp only [sub_mul]
    rw [hs.tsum_sub (hm μ), hsum]
    ring

private theorem root_row_summable {ε : EdgeCoef} {c B : ℝ} (hc : 0 < c)
    (hE : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) c
      (edgeKer ε) B B) (i j : Fin 2) :
    RowSummable (latticeWeight 0) (fun y => ε y i j) := by
  let E := (1 + 6/c)^3
  have hs := (hE.1 (0,i)).1.comp_injective (i := fun y : Lattice => (y,j))
    (fun _ _ h => congrArg Prod.fst h)
  have hsum : Summable (fun y : Lattice => Real.exp (c * euclNorm y) * |ε y i j|) := by
    simpa [Function.comp_def, edgeKer, ObsTorus.euclNorm_neg] using hs
  apply (hsum.mul_left E).of_nonneg_of_le (fun y => by
    exact mul_nonneg (abs_nonneg _) (latticeWeight_pos 0 y).le)
  intro y
  have hw := polyWeight_exp_le hc (by linarith : (0 : ℝ) ≤ c / 2) (toPlane y)
  change latticeWeight 0 y ≤ E * Real.exp (c * euclNorm y) at hw
  calc
    _ ≤ |ε y i j| * (E * Real.exp (c * euclNorm y)) :=
      mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = _ := by ring

/-- The affine moment of the root-gradient row is its root's mass in the given direction. -/
theorem root_gradient_moment {ε : EdgeCoef} {c B : ℝ} (hc : 0 < c)
    (hE : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c
      (edgeKer ε) B B) (i μ : Fin 2) :
    moment (kerMul (edgeKer ε) (gradKer unitStep) (0,i)) μ =
      ∑' y, ε y i μ := by
  have hw j := root_row_summable hc hE i j
  let f (j : Fin 2) (y : Lattice) := ε (y-unitStep j) i j - ε y i j
  have he j := shifted_difference_moment
    (row_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) (hw j)).of_abs
    (fun ν => (moment_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) (hw j) ν).of_abs)
    (unitStep j) μ
  have hfun : kerMul (edgeKer ε) (gradKer unitStep) (0,i) = fun y => ∑ j, f j y := by
    funext y
    simp [ObsEdgeMap.kerMul_grad_right, edgeKer, f]
  rw [hfun]
  unfold moment
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun j _ => (he j).1)]
  change (∑ j : Fin 2, moment (f j) μ) = _
  have hm (j : Fin 2) : moment (f j) μ =
      (unitStep j μ : ℝ) * ∑' y, ε y i j := (he j).2
  simp_rw [hm]
  rw [Finset.sum_eq_single μ]
  · simp [unitStep]
  · intro j _ hj
    simp [unitStep, Ne.symm hj]
  · simp

private theorem grad_moment (i μ : Fin 2) :
    moment (gradKer unitStep (0,i)) μ = if i = μ then 1 else 0 := by
  unfold moment
  let g (y : Lattice) := (if y = unitStep i then (1 : ℝ) else 0) * (y μ : ℝ)
  let h (y : Lattice) := (if y = 0 then (1 : ℝ) else 0) * (y μ : ℝ)
  have hg : Summable g := summable_of_ne_finset_zero (s := {unitStep i})
    fun y hy => by simp [g, Finset.notMem_singleton.mp hy]
  have hh : Summable h := summable_of_ne_finset_zero (s := {0})
    fun y hy => by simp [h, Finset.notMem_singleton.mp hy]
  have he (y : Lattice) : gradKer unitStep (0,i) y * (y μ : ℝ) = g y - h y := by
    simp [gradKer, g, h, sub_mul]
  simp_rw [he]
  rw [hg.tsum_sub hh, tsum_eq_single (unitStep i) (f := g), tsum_eq_single 0 (f := h)]
  · simp [g, h, unitStep, Pi.single_apply, eq_comm]
  · intro y hy
    simp [h, hy]
  · intro y hy
    simp [g, hy]

/-- The trace normalization for the mass of the two directional coefficients of the root. -/
theorem root_mass_normalized {F : FormClass} {c₀ c B : ℝ} {ε : EdgeCoef} {κ : Lattice → ℝ}
    (hc₀ : 0 ≤ c₀) (hc : 0 < c) (hB : 0 ≤ B) (hκ : IsForm F κ)
    (hR : ε.IsRoot κ c₀ c B)
    (hE : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c
      (edgeKer ε) B B) :
    (1/2 : ℝ) * ∑ i : Fin 2, (c₀ + ∑ μ : Fin 2, (∑' y, ε y i μ)^2) = 1 := by
  have hab : AbsBound (edgeKer ε) :=
    AbsBound.of_weighted hc.le (fun _ _ => Real.sqrt_nonneg _) hE
  have htrace := row_trace_normalized hc₀ hκ hR hab
    (fun i j => row_weighted hc hB hE (i,(0,j)))
  have hgrad (j μ : Fin 2) :
      moment (rowKer unitStep c₀ (edgeKer ε) (0,(0,j))) μ =
        √c₀ * (if j = μ then 1 else 0) := by
    change (∑' y, (√c₀ * gradKer unitStep (0,j) y) * (y μ : ℝ)) = _
    simp only [mul_assoc, tsum_mul_left]
    rw [← moment, grad_moment]
  have hroot (j μ : Fin 2) :
      moment (rowKer unitStep c₀ (edgeKer ε) (1,(0,j))) μ =
        ∑' y, ε y j μ := by
    exact root_gradient_moment hc hE j μ
  change (1/2 : ℝ) * (∑ p : Fin 2 × Fin 2,
      ((moment (rowKer unitStep c₀ (edgeKer ε) (p.1,(0,p.2))) 0)^2 +
      (moment (rowKer unitStep c₀ (edgeKer ε) (p.1,(0,p.2))) 1)^2)) = 1 at htrace
  rw [Fintype.sum_prod_type, Fin.sum_univ_two] at htrace
  norm_num [hgrad, hroot, Fin.sum_univ_two, Real.sq_sqrt hc₀] at htrace ⊢
  linarith

/-- An absolutely summable row of tagged values has squared mass equal to the
sum over pairs with matching tags. -/
theorem tagged_square_sum {I J : Type*} [Fintype J]
    (a : I × J → ℝ) (ha : Summable fun f => |a f|) :
    (∑' p : (I × J) × (I × J), a p.1 * a p.2 * (if p.1.2 = p.2.2 then 1 else 0)) =
      ∑ j : J, (∑' x : I, a (x,j))^2 := by
  classical
  let f (j : J) (p : I × I) := a (p.1,j) * a (p.2,j)
  let e : (J × J) × (I × I) ≃ (I × J) × (I × J) :=
    ⟨fun p => ((p.2.1,p.1.1),(p.2.2,p.1.2)),
      fun p => ((p.1.2,p.2.2),(p.1.1,p.2.1)), fun _ => rfl, fun _ => rfl⟩
  let g (p : (I × J) × (I × J)) :=
    a p.1 * a p.2 * (if p.1.2 = p.2.2 then 1 else 0)
  have hg : Summable g := by
    apply (ha.mul_of_nonneg ha (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded
    intro p
    by_cases h : p.1.2 = p.2.2 <;> simp [g, h, Real.norm_eq_abs]
    positivity
  rw [show (fun p : (I × J) × (I × J) =>
    a p.1 * a p.2 * (if p.1.2 = p.2.2 then 1 else 0)) = g from rfl,
    ← e.tsum_eq]
  change (∑' p, (g ∘ e) p) = _
  rw [(e.summable_iff.mpr hg).tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · have hj : Summable fun x : I => |a (x,j)| :=
      ha.comp_injective (i := fun x => (x,j)) (fun _ _ h => congrArg Prod.fst h)
    have hs : Summable (f j) := by
      apply (hj.mul_of_nonneg hj (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded
      intro p
      simp [f, Real.norm_eq_abs]
    change (∑' p, f j p * (if j = j then 1 else 0)) = _
    simp only [ite_true, mul_one]
    rw [hs.tsum_prod]
    simp [f, tsum_mul_left, tsum_mul_right, pow_two]
  · intro k _ hk
    simp [g, e, Ne.symm hk]
  · simp

/-- The affine coefficient sum for the energy at a fixed origin is absolutely convergent
and equals half the trace of the coarse edge mass plus the local chord contribution. -/
theorem affine_energy_mass {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    {ε : EdgeCoef} {c B c₀ : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hE : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c
      (edgeKer ε) B B)
    (hgeom : ∀ e f : EdgeOf Lattice,
      R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2 = edgeKer ε e f)
    (hc₀ : R.geom.c₀ = c₀) (Y : Lattice) :
    let A (l : Nominal.EnergyLabel) :=
      Nominal.energyCoeff R Y l * (if l.2.1.2 = l.2.2.2 then 1 else 0)
    Summable (fun l => |A l|) ∧
      (∑' l, A l) = (1/2 : ℝ) * ∑ i : Fin 2, (c₀ + ∑ μ : Fin 2, (∑' y, ε y i μ)^2) := by
  classical
  let A (l : Nominal.EnergyLabel) :=
    Nominal.energyCoeff R Y l * (if l.2.1.2 = l.2.2.2 then 1 else 0)
  have hrows (e : EdgeOf Lattice) (S : Finset (EdgeOf Lattice)) :
      ∑ f ∈ S, Real.exp (c * euclNorm (e.1-f.1)) *
        |R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2| ≤ B := by
    simp only [hgeom]
    exact ((hE.1 e).1.sum_le_tsum S (fun f _ => by positivity)).trans (hE.1 e).2
  have hA : Summable (fun l => |A l|) := by
    apply (Nominal.energy_mass_bound R hc.le hB hrows Y).1.of_nonneg_of_le
      (fun _ => abs_nonneg _)
    intro l
    unfold A Nominal.energyMass
    split
    · simp only [mul_one]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
    · simp only [mul_zero, abs_zero]
      positivity
  refine ⟨hA, ?_⟩
  have hrow (e : EdgeOf Lattice) : Summable (fun f => |edgeKer ε e f|) :=
    (hE.1 e).1.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun f => le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg hc.le (Real.sqrt_nonneg _))))
  have hslice (e : EdgeOf Lattice) :
      (∑' p : EdgeOf Lattice × EdgeOf Lattice, A (e,p)) =
        coarseEndWeight Periods.plane e Y *
          ((c₀ + ∑ μ : Fin 2, (∑' y, ε y e.2 μ)^2)/2) := by
    let d (p : EdgeOf Lattice × EdgeOf Lattice) :=
      if p = (e,e) then c₀ else 0
    let k (p : EdgeOf Lattice × EdgeOf Lattice) :=
      edgeKer ε e p.1 * edgeKer ε e p.2 * (if p.1.2 = p.2.2 then 1 else 0)
    have hd : HasSum d c₀ := hasSum_ite_eq _ _
    have hk : Summable k := by
      apply ((hrow e).mul_of_nonneg (hrow e) (fun _ => abs_nonneg _)
        (fun _ => abs_nonneg _)).of_norm_bounded
      intro p
      by_cases h : p.1.2 = p.2.2 <;> simp [k, h, Real.norm_eq_abs]
      positivity
    have he (p : EdgeOf Lattice × EdgeOf Lattice) :
        A (e,p) = coarseEndWeight Periods.plane e Y / 2 * (d p + k p) := by
      unfold A Nominal.energyCoeff d k
      simp only [hgeom, hc₀]
      have heq : p = (e,e) ↔ p.1 = e ∧ p.2 = e := Prod.ext_iff
      by_cases hp : p.1 = e ∧ p.2 = e
      · have h := heq.mpr hp
        subst p
        simp
      · have hn : p ≠ (e,e) := fun h => hp (heq.mp h)
        rw [ite_eq_right hp, ite_eq_right hn, zero_add, zero_add]
        ring
    rw [tsum_congr he, tsum_mul_left, hd.summable.tsum_add hk, hd.tsum_eq]
    have hks : (∑' p, k p) = ∑ μ : Fin 2, (∑' x : Lattice, edgeKer ε e (x,μ))^2 :=
      by
        convert tagged_square_sum (edgeKer ε e) (hrow e) using 1
        congr 1
        funext p
        by_cases h : p.1.2 = p.2.2 <;> simp [k, h]
    rw [hks]
    have hshift (μ : Fin 2) :
        (∑' x : Lattice, edgeKer ε e (x,μ)) = ∑' x : Lattice, ε x e.2 μ := by
      rw [← (Equiv.addRight e.1).tsum_eq]
      simp [edgeKer]
    simp_rw [hshift]
    ring
  rw [hA.of_abs.tsum_prod]
  simp_rw [hslice]
  rw [tsum_eq_sum (s := R.star Y)]
  · rw [RestoreExponentProof.star_weight_sum R Y]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    dsimp
    ring
  · intro e he
    have hw : ¬ (e.1 = Y ∨ Periods.plane.tip e = Y) :=
      fun h => he ((ChangeBoundsProof.star_mem R Y e).mpr h)
    simp [coarseEndWeight, not_or.mp hw]

end SigmaModel.Away
