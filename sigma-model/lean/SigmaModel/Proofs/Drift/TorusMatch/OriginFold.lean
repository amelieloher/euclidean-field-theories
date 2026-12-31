module

public import SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Exp.Failure.Geometry
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-!
# Weighted origin sums on the quotient, L1924 and L2231–L2238

The site weights pick the finite block of the origin. Each endpoint or
corner in the other origin weights is a translate of such a site sum.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient
open scoped Matrix

private theorem block_sum {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (g : StepGrid) (hg : g.IsLawful) (T : Periods G) (U : Periods H)
    (hTU : T.IsCoarse g U) (Y : H) (f : G → ℝ) :
    (∑' x, (if T.blockOf g U x = Y then (1 : ℝ) else 0) * f x) =
      ∑ k : g.block, f (T.siteOf g U Y k) := by
  let e := ObsEnergy.blockSiteEquiv hg hTU
  let F (p : H × g.block) := (if p.1 = Y then (1 : ℝ) else 0) * f (e p)
  have he (p : H × g.block) : T.blockOf g U (e p) = p.1 := by
    have heq : e p = T.siteOf g U p.1 p.2 := ObsEnergy.blockSiteEquiv_apply hg hTU p
    rw [heq]
    exact ExpFailure.blockOf_siteOf hg hTU p.1 p.2.property
  have hs : Summable F := by
    apply summable_of_ne_finset_zero
      (s := {Y} ×ˢ (Finset.univ : Finset g.block))
    intro p hp
    have h : p.1 ≠ Y := by
      intro h
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, Finset.mem_univ _⟩)
    simp [F,h]
  rw [← e.tsum_eq _]
  simp only [he]
  change (∑' p, F p) = _
  rw [hs.tsum_prod, tsum_eq_single Y]
  · simp [F, e, ObsEnergy.blockSiteEquiv_apply]
  · intro Z hz
    simp [F, hz]

/-- A weighted site sum on the coarse quotient equals its plane counterpart
with the periodic test function, at every lift of the origin. -/
theorem site_sum_fold {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (g : StepGrid) (hg : g.IsLawful) (T : Periods G) (U : Periods H)
    (hTU : T.IsCoarse g U) (Y : Lattice) (f : G → ℝ) :
    (∑' x, (if T.blockOf g U x = U.proj Y then (1 : ℝ) else 0) * f x) =
      ∑' x, (if g.index x = Y then (1 : ℝ) else 0) * f (T.proj x) := by
  rw [block_sum g hg T U hTU]
  change _ = ∑' x, (if Periods.plane.blockOf g Periods.plane x = Y then
    (1 : ℝ) else 0) * f (T.proj x)
  have hs := block_sum g hg Periods.plane Periods.plane (FormalContraction.plane_coarse g)
    Y (fun x => f (T.proj x))
  refine Eq.trans ?_ (hs.symm.trans ?_)
  swap
  · apply tsum_congr
    intro x
    by_cases hx : Periods.plane.blockOf g Periods.plane x = Y <;> simp [hx]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have hb := ObsTorus.base_project hTU Y
  unfold Periods.siteOf at hb ⊢
  simp only [add_zero] at hb
  change T.proj (g.mat *ᵥ U.lift (U.proj Y) + k.val) =
    T.proj (g.mat *ᵥ Y + k.val)
  rw [map_add, map_add, hb]

private theorem weighted_summable {G : Type} {a : G → ℝ}
    (ha : {x | a x ≠ 0}.Finite) (f : G → ℝ) :
    Summable (fun x => a x * f x) := by
  apply summable_of_ne_finset_zero (s := ha.toFinset)
  intro x hx
  have h : a x = 0 := by
    by_contra hn
    exact hx ((Set.Finite.mem_toFinset ha).mpr hn)
  rw [h, zero_mul]

private theorem shifted_weight {G : Type} [AddCommGroup G] (a f : G → ℝ) (z : G) :
    (∑' x, a (x+z) * f x) = ∑' x, a x * f (x-z) := by
  rw [← (Equiv.addRight (-z)).tsum_eq (fun x => a (x+z) * f x)]
  apply tsum_congr
  intro x
  simp [sub_eq_add_neg, add_assoc]

private theorem shifted_summable {G : Type} [AddCommGroup G] {a : G → ℝ}
    (ha : {x | a x ≠ 0}.Finite) (f : G → ℝ) (z : G) :
    Summable (fun x => a (x+z) * f x) := by
  have h := weighted_summable ha (fun x => f (x-z))
  have he := (Equiv.addRight z).summable_iff.mpr h
  change Summable (fun x => a (x+z) * f (x+z-z)) at he
  simpa only [add_sub_cancel_right] using he

private theorem shifted_fold {G : Type} [AddCommGroup G]
    (T : Periods G) (a : G → ℝ) (b : Lattice → ℝ)
    (hf : ∀ f : G → ℝ, (∑' x, a x * f x) = ∑' x, b x * f (T.proj x))
    (z : Lattice) (f : G → ℝ) :
    (∑' x, a (x + T.proj z) * f x) = ∑' x, b (x+z) * f (T.proj x) := by
  rw [shifted_weight, shifted_weight, hf]
  simp only [map_sub]

private theorem row_tsum {G : Type} (f : RowOf G → ℝ)
    (h : ∀ (i j : Fin 2), Summable (fun x => |f (i,x,j)|)) :
    (∑' r, f r) = ∑ i : Fin 2, ∑ j : Fin 2, ∑' x, f (i,x,j) := by
  let e : (Fin 2 × Fin 2) × G ≃ RowOf G :=
    ⟨fun p => (p.1.1,p.2,p.1.2), fun r => ((r.1,r.2.2),r.2.1),
      fun _ => rfl, fun _ => rfl⟩
  have hs : Summable (fun q : (Fin 2 × Fin 2) × G => |f (e q)|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun ij => h ij.1 ij.2, Summable.of_finite⟩
  rw [← e.tsum_eq, hs.of_abs.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  rfl

private theorem weighted_endpoint_summable {G : Type} [AddCommGroup G]
    {a : G → ℝ} (ha : {x | a x ≠ 0}.Finite) (f : G → ℝ) (z : G) :
    Summable (fun x => |((a x + a (x+z))/2) * f x|) := by
  have hz : {x | a (x+z) ≠ 0}.Finite := ha.preimage (Equiv.addRight z).injective.injOn
  let S := ha.toFinset ∪ hz.toFinset
  apply summable_of_ne_finset_zero (s := S)
  intro x hx
  have h1 : a x = 0 := by
    by_contra hn
    exact hx (Finset.mem_union_left _ ((Set.Finite.mem_toFinset ha).mpr hn))
  have h2 : a (x+z) = 0 := by
    by_contra hn
    exact hx (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hz).mpr hn))
  simp [h1,h2]

/-- Endpoint weights commute with periodization when the site weights do. -/
theorem endpoint_sum_fold {G : Type} [AddCommGroup G] (T : Periods G)
    (a : G → ℝ) (b : Lattice → ℝ)
    (ha : {x | a x ≠ 0}.Finite) (hb : {x | b x ≠ 0}.Finite)
    (hf : ∀ f : G → ℝ, (∑' x, a x * f x) = ∑' x, b x * f (T.proj x))
    (f : RowOf G → ℝ) :
    (∑' r : RowOf G, ((a r.2.1 + a (r.2.1 + T.step r.2.2))/2) * f r) =
      ∑' r : RowOf Lattice, ((b r.2.1 + b (r.2.1 + unitStep r.2.2))/2) *
        f (r.1,T.proj r.2.1,r.2.2) := by
  let A (r : RowOf G) := ((a r.2.1 + a (r.2.1 + T.step r.2.2))/2) * f r
  let B (r : RowOf Lattice) := ((b r.2.1 + b (r.2.1 + unitStep r.2.2))/2) *
    f (r.1,T.proj r.2.1,r.2.2)
  have hA (i j : Fin 2) : Summable (fun x => |A (i,x,j)|) :=
    weighted_endpoint_summable ha (fun x => f (i,x,j)) (T.step j)
  have hB (i j : Fin 2) : Summable (fun x => |B (i,x,j)|) :=
    weighted_endpoint_summable hb (fun x => f (i,T.proj x,j)) (unitStep j)
  change (∑' r, A r) = ∑' r, B r
  rw [row_tsum A hA, row_tsum B hB]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let F := fun x : G => f (i,x,j)
  let H := fun x : Lattice => F (T.proj x)
  have he (G : Type) [AddCommGroup G] (a f : G → ℝ) (z : G) (x : G) :
      ((a x + a (x+z))/2) * f x = (a x*f x + a (x+z)*f x)/2 := by ring
  change (∑' x, ((a x + a (x+T.step j))/2) * F x) =
    ∑' x, ((b x + b (x+unitStep j))/2) * H x
  simp only [he, tsum_div_const]
  rw [(weighted_summable ha F).tsum_add (shifted_summable ha F _),
    (weighted_summable hb H).tsum_add (shifted_summable hb H _)]
  rw [hf F, show T.step j = T.proj (unitStep j) from rfl, shifted_fold T a b hf]

private theorem delta_sum {G : Type} (y : G) (f : G → ℝ) :
    (∑' x, (if x = y then (1 : ℝ) else 0) * f x) = f y := by
  rw [tsum_eq_single y]
  · simp
  · intro x hx
    simp [hx]

private theorem delta_finite {G : Type} (y : G) :
    {x : G | (if x = y then (1 : ℝ) else 0) ≠ 0}.Finite := by
  apply (Set.finite_singleton y).subset
  intro x hx
  by_contra hn
  exact hx (by simp [show x ≠ y from hn])

private theorem corner_sum {G : Type} [AddCommGroup G] (T : Periods G)
    (y : G) (f : G → ℝ) :
    (∑' x, cornerWeight T x y * f x) =
      (f y + f (y-T.step 0) + f (y-T.step 1) + f (y-(T.step 0+T.step 1)))/4 := by
  let a := fun x : G => if x = y then (1 : ℝ) else 0
  have hA : {x | a x ≠ 0}.Finite := delta_finite y
  have hs₀ := weighted_summable hA f
  have hs₁ := shifted_summable hA f (T.step 0)
  have hs₂ := shifted_summable hA f (T.step 1)
  have hs₃ := shifted_summable hA f (T.step 0+T.step 1)
  have he (x : G) : cornerWeight T x y * f x =
      (a x*f x + a (x+T.step 0)*f x + a (x+T.step 1)*f x +
        a (x+(T.step 0+T.step 1))*f x) / 4 := by
    unfold cornerWeight a
    rw [← add_assoc x (T.step 0) (T.step 1)]
    ring
  simp only [he, tsum_div_const]
  rw [((hs₀.add hs₁).add hs₂).tsum_add hs₃,
    (hs₀.add hs₁).tsum_add hs₂, hs₀.tsum_add hs₁]
  rw [shifted_weight a f (T.step 0), shifted_weight a f (T.step 1),
    shifted_weight a f (T.step 0+T.step 1)]
  simp only [a, delta_sum]

/-- The four plaquette corners are retained with their multiplicity. -/
theorem corner_sum_fold {G : Type} [AddCommGroup G] (T : Periods G)
    (Y : Lattice) (f : G → ℝ) :
    (∑' x, cornerWeight T x (T.proj Y) * f x) =
      ∑' x, cornerWeight Periods.plane x Y * f (T.proj x) := by
  rw [corner_sum, corner_sum]
  simp only [map_sub, map_add]
  rfl

end SigmaModel.DriftTorusMatch
