module

public import SigmaModel.Proofs.Step.InitialHalf.Transport
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# InitialDensityHalf: covariance of the plane weights

Translations and square symmetries preserve the neighbourhoods, the
chords and the midpoint witness tests (L1093, L1096).
-/

public section

namespace SigmaModel.InitialHalf

open ObsLoads Bg.Polymer
open scoped Classical

noncomputable local instance covarianceDecEq : DecidableEq Lattice := Classical.decEq _

local notation "T" => Periods.plane

private theorem plane_dist (x y : Lattice) : Periods.plane.graphDist x y = stepNorm (y - x) := by
  obtain ⟨z, hz, hn⟩ := graphDist_witness T x y
  change z = y - x at hz
  rw [← hn, hz]

private def endpoints (v : Lattice → Lattice) (E : EdgeOf Lattice → EdgeOf Lattice) : Prop :=
  ∀ e, ((E e).1 = v e.1 ∧ Periods.plane.tip (E e) = v (Periods.plane.tip e)) ∨
       ((E e).1 = v (Periods.plane.tip e) ∧ Periods.plane.tip (E e) = v e.1)

private def midpoint (e : EdgeOf Lattice) : Lattice := e.1 + Periods.plane.tip e

private theorem mid_eq (e f : EdgeOf Lattice) :
    midDist e.2 f.2 (f.1 - e.1) = (stepNorm (midpoint e - midpoint f) : ℝ) / 2 := by
  rw [midDist_formula]
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply]
  have h (i : Fin 2) : ((midpoint e i - midpoint f i : ℤ) : ℝ) =
      2 * (-((f.1 i - e.1 i : ℤ) : ℝ) +
      ((if e.2 = i then 1 else 0) - if f.2 = i then 1 else 0) / 2) := by
    obtain ⟨x, μ⟩ := e
    obtain ⟨y, ν⟩ := f
    fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
      norm_num [midpoint, Periods.tip, Periods.step, Periods.plane, unitStep] <;> ring
  rw [h 0, h 1, abs_mul, abs_mul]
  norm_num
  ring

private theorem midpoint_map {v E} (h : endpoints v E) (e : EdgeOf Lattice) :
    midpoint (E e) = v e.1 + v (Periods.plane.tip e) := by
  rcases h e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [midpoint, h₁, h₂]
  · simp only [midpoint, h₁, h₂, add_comm]

private theorem ball_map (v : Lattice ≃ Lattice)
    (h : ∀ x y, Periods.plane.graphDist (v x) (v y) = Periods.plane.graphDist x y)
    (x : Lattice) (r : ℕ) :
    (ball T r x).image v = ball T r (v x) := by
  ext y
  rw [← v.apply_symm_apply y, mem_ball]
  constructor
  · intro hy
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
    have he' := v.injective he
    rw [← he', h]
    exact (mem_ball T).mp hz
  · intro hy
    exact Finset.mem_image.mpr ⟨v.symm y, (mem_ball T).mpr (by rwa [h] at hy), rfl⟩

private theorem neighbourhood_map (v : Lattice ≃ Lattice) (E : EdgeOf Lattice ≃ EdgeOf Lattice)
    (he : endpoints v E)
    (hd : ∀ x y, Periods.plane.graphDist (v x) (v y) = Periods.plane.graphDist x y)
    (r : ℕ) (e : EdgeOf Lattice) :
    (neighbourhood T r e).image v = neighbourhood T r (E e) := by
  simp only [neighbourhood, Finset.image_union, ball_map v hd]
  rcases he e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, Finset.union_comm]

private theorem support_map (v : Lattice ≃ Lattice) (E : EdgeOf Lattice ≃ EdgeOf Lattice)
    (he : endpoints v E)
    (hd : ∀ x y, Periods.plane.graphDist (v x) (v y) = Periods.plane.graphDist x y)
    (M : ℕ) (J : Finset (EdgeOf Lattice)) :
    (support T M J).image v = support T M (J.image E) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e, he', hxe⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨E e, Finset.mem_image.mpr ⟨e, he', rfl⟩, ?_⟩
    rw [← neighbourhood_map v E he hd]
    exact Finset.mem_image.mpr ⟨x, hxe, rfl⟩
  · intro hy
    obtain ⟨e, he', hye⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨e', he'', rfl⟩ := Finset.mem_image.mp he'
    rw [← neighbourhood_map v E he hd] at hye
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hye
    exact Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨e', he'', hx⟩, rfl⟩

private theorem inside_map (v : Lattice ≃ Lattice) (E : EdgeOf Lattice ≃ EdgeOf Lattice)
    (he : endpoints v E) (P : Finset Lattice) :
    insideEdges T (P.image v) = (insideEdges T P).image E := by
  ext e
  obtain ⟨f, rfl⟩ := E.surjective e
  have hmem (x : Lattice) : v x ∈ P.image v ↔ x ∈ P := by
    simp [Finset.mem_image, v.injective.eq_iff]
  have h : E f ∈ (insideEdges T P).image E ↔ f ∈ insideEdges T P := by
    simp [Finset.mem_image, E.injective.eq_iff]
  rw [h, mem_insideEdges, mem_insideEdges]
  rcases he f with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂, hmem, hmem]
  · rw [h₁, h₂, hmem, hmem, and_comm]

private theorem label_map (v : Lattice ≃ Lattice) (E : EdgeOf Lattice ≃ EdgeOf Lattice)
    (he : endpoints v E)
    (hd : ∀ x y, Periods.plane.graphDist (v x) (v y) = Periods.plane.graphDist x y)
    (M : ℕ) (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) :
    label T M P J ↔ label T M (P.image v) (J.image E) := by
  unfold label
  rw [← support_map v E he hd]
  have heq : P.image v = (support T M J).image v ↔ P = support T M J :=
    (Finset.image_injective v.injective).eq_iff
  rw [heq]
  apply and_congr_right'
  apply connected_transport E J _ _ E.injective.injOn
  intro a ha b hb
  rw [← neighbourhood_map v E he hd, ← neighbourhood_map v E he hd]
  exact disjoint_image_iff v v.injective.injOn
    (P := neighbourhood T (M - 1) a ∪ neighbourhood T (M - 1) b)
    Finset.subset_union_left Finset.subset_union_right

private theorem hit_plane {n : ℕ} (R u : ℝ) (q : Config Lattice n) (e f : EdgeOf Lattice) :
    hit T R u q e f ↔
      u * Real.exp ((stepNorm (midpoint e - midpoint f) : ℝ) / 2 / R) <
        ‖Periods.plane.diff q f‖ := by
  unfold hit
  constructor
  · rintro ⟨z, hz, hh⟩
    change z = f.1 - e.1 at hz
    rw [hz, mid_eq] at hh
    exact hh
  · intro h
    exact ⟨f.1 - e.1, rfl, by rwa [mid_eq]⟩

private theorem weight_map {n : ℕ} (S : StepGeometry) (M : ℕ) (u β : ℝ)
    (v : Lattice ≃ Lattice) (E : EdgeOf Lattice ≃ EdgeOf Lattice)
    (he : endpoints v E)
    (hd : ∀ x y, Periods.plane.graphDist (v x) (v y) = Periods.plane.graphDist x y)
    (hm : ∀ e f, stepNorm (midpoint (E e) - midpoint (E f)) =
      stepNorm (midpoint e - midpoint f)) (P : Finset Lattice) (J : Finset (EdgeOf Lattice))
    (q : Config Lattice n) :
    weight T S M u β (P.image v) (J.image E) q =
      weight T S M u β P J (fun x => q (v x)) := by
  have hdiff (e : EdgeOf Lattice) :
      ‖Periods.plane.diff (fun x => q (v x)) e‖ = ‖Periods.plane.diff q (E e)‖ := by
    unfold Periods.diff
    rcases he e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, norm_sub_rev]
  refine transport_weight T T S M u β v E P J _ q
    (label_map v E he hd M P J) E.injective.injOn (inside_map v E he P)
    (fun e _ => hdiff e) ?_
  intro e he' f hf'
  rw [hit_plane, hit_plane, hm, hdiff]

theorem weight_translate {n : ℕ} (S : StepGeometry) (M : ℕ) (u β : ℝ)
    (a : Lattice) (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) (q : Config Lattice n) :
    weight T S M u β (P.image (· + a)) (J.image fun e => (e.1 + a, e.2)) q =
      weight T S M u β P J (fun x => q (x + a)) := by
  let v := Equiv.addRight a
  let E := v.prodCongr (Equiv.refl (Fin 2))
  have he : endpoints v E := by
    intro e
    left
    refine ⟨rfl, ?_⟩
    change e.1 + a + Periods.plane.step e.2 = e.1 + Periods.plane.step e.2 + a
    abel
  have hd (x y : Lattice) : Periods.plane.graphDist (v x) (v y) = Periods.plane.graphDist x y := by
    rw [plane_dist, plane_dist]
    congr 1
    change y + a - (x + a) = y - x
    abel
  refine weight_map S M u β v E he hd ?_ P J q
  intro e f
  rw [midpoint_map he, midpoint_map he]
  congr 1
  change (e.1 + a + (Periods.plane.tip e + a)) - (f.1 + a + (Periods.plane.tip f + a)) = _
  unfold midpoint
  abel

private theorem sym_coord (g : Bool × Bool × Bool) (x : Lattice) (i : Fin 2) :
    symMap g x i =
      if (if i = 0 then g.2.1 else g.2.2) then
        -x (if g.1 then 1 - i else i) else x (if g.1 then 1 - i else i) := by
  obtain ⟨a, b, c⟩ := g
  fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

private theorem sym_add (g : Bool × Bool × Bool) (x y : Lattice) :
    symMap g (x + y) = symMap g x + symMap g y := by
  ext i
  simp only [sym_coord, Pi.add_apply]
  split_ifs <;> ring

private theorem sym_sub (g : Bool × Bool × Bool) (x y : Lattice) :
    symMap g (x - y) = symMap g x - symMap g y := by
  ext i
  simp only [sym_coord, Pi.sub_apply]
  split_ifs <;> ring

private theorem sym_norm (g : Bool × Bool × Bool) (x : Lattice) :
    stepNorm (symMap g x) = stepNorm x := by
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;>
    simp [stepNorm, sym_coord, Int.natAbs_neg, Nat.add_comm]

private def inverseCode (g : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (g.1, if g.1 then g.2.2 else g.2.1, if g.1 then g.2.1 else g.2.2)

private theorem sym_inverse (g : Bool × Bool × Bool) (x : Lattice) :
    symMap (inverseCode g) (symMap g x) = x := by
  obtain ⟨a, b, c⟩ := g
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp [sym_coord, inverseCode]

private theorem inverse_involutive (g : Bool × Bool × Bool) :
    inverseCode (inverseCode g) = g := by
  obtain ⟨a, b, c⟩ := g
  cases a <;> rfl

private theorem sym_edge_formula (g : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    let i := if g.1 then 1 - e.2 else e.2
    symEdge g e = (if (if i = 0 then g.2.1 else g.2.2) then
      symMap g (Periods.plane.tip e) else symMap g e.1, i) := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨x, μ⟩ := e
  fin_cases μ <;> cases a <;> cases b <;> cases c <;> rfl

private theorem sym_step (g : Bool × Bool × Bool) (μ : Fin 2) :
    let i := if g.1 then 1 - μ else μ
    symMap g (unitStep μ) =
      if (if i = 0 then g.2.1 else g.2.2) then -unitStep i else unitStep i := by
  obtain ⟨a, b, c⟩ := g
  fin_cases μ <;> cases a <;> cases b <;> cases c <;>
    ext j <;> fin_cases j <;> simp [sym_coord, unitStep]

private theorem square_endpoints (g : Bool × Bool × Bool) :
    endpoints (symMap g) (symEdge g) := by
  intro e
  let i := if g.1 then 1 - e.2 else e.2
  have he : symEdge g e = (if (if i = 0 then g.2.1 else g.2.2) then
      symMap g (Periods.plane.tip e) else symMap g e.1, i) := sym_edge_formula g e
  have hs : symMap g (unitStep e.2) =
      if (if i = 0 then g.2.1 else g.2.2) then -unitStep i else unitStep i :=
    sym_step g e.2
  by_cases h : (if i = 0 then g.2.1 else g.2.2) = true
  · rw [he, ite_eq_left h]
    right
    refine ⟨rfl, ?_⟩
    change symMap g (e.1 + unitStep e.2) + unitStep i = symMap g e.1
    rw [sym_add, hs, ite_eq_left h]
    abel
  · rw [he, ite_eq_right h]
    left
    refine ⟨rfl, ?_⟩
    change symMap g e.1 + unitStep i = symMap g (e.1 + unitStep e.2)
    rw [sym_add, hs, ite_eq_right h]

private theorem edge_endpoints_inj {e f : EdgeOf Lattice}
    (h : (e.1 = f.1 ∧ Periods.plane.tip e = Periods.plane.tip f) ∨
      (e.1 = Periods.plane.tip f ∧ Periods.plane.tip e = f.1)) :
    e = f := by
  obtain ⟨x, μ⟩ := e
  obtain ⟨y, ν⟩ := f
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · change x = y at h₁
    subst y
    have he : unitStep μ = unitStep ν := add_left_cancel h₂
    have hμ : μ = ν := by
      by_contra hne
      have h := congrFun he μ
      simp [unitStep, hne] at h
    subst ν
    rfl
  · change x = y + unitStep ν at h₁
    change x + unitStep μ = y at h₂
    have he : unitStep ν + unitStep μ = 0 := by
      rw [h₁, add_assoc] at h₂
      exact add_left_cancel (h₂.trans (add_zero y).symm)
    have h := congrFun he μ
    change unitStep ν μ + unitStep μ μ = 0 at h
    by_cases hh : ν = μ
    · simp [unitStep, hh] at h
    · simp [unitStep, Ne.symm hh] at h

private theorem edge_inverse (g : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    symEdge (inverseCode g) (symEdge g e) = e := by
  apply edge_endpoints_inj
  rcases square_endpoints g e with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases square_endpoints (inverseCode g) (symEdge g e) with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    simp only [ha, hb, sym_inverse] at hc hd
  · exact Or.inl ⟨hc, hd⟩
  · exact Or.inr ⟨hc, hd⟩
  · exact Or.inr ⟨hc, hd⟩
  · exact Or.inl ⟨hc, hd⟩

theorem weight_square {n : ℕ} (S : StepGeometry) (M : ℕ) (u β : ℝ)
    (g : Bool × Bool × Bool) (P : Finset Lattice) (J : Finset (EdgeOf Lattice))
    (q : Config Lattice n) :
    weight T S M u β (P.image (symMap g)) (J.image (symEdge g)) q =
      weight T S M u β P J (fun x => q (symMap g x)) := by
  let v : Lattice ≃ Lattice :=
    ⟨symMap g, symMap (inverseCode g), sym_inverse g, fun x => by
      simpa only [inverse_involutive] using sym_inverse (inverseCode g) x⟩
  let E : EdgeOf Lattice ≃ EdgeOf Lattice :=
    ⟨symEdge g, symEdge (inverseCode g), edge_inverse g, fun e => by
      simpa only [inverse_involutive] using edge_inverse (inverseCode g) e⟩
  have he : endpoints v E := square_endpoints g
  have hd (x y : Lattice) : Periods.plane.graphDist (v x) (v y) = Periods.plane.graphDist x y := by
    rw [plane_dist, plane_dist]
    change stepNorm (symMap g y - symMap g x) = stepNorm (y - x)
    rw [← sym_sub, sym_norm]
  refine weight_map S M u β v E he hd ?_ P J q
  intro e f
  rw [midpoint_map he, midpoint_map he]
  change stepNorm (symMap g e.1 + symMap g (Periods.plane.tip e) -
    (symMap g f.1 + symMap g (Periods.plane.tip f))) = _
  rw [← sym_add, ← sym_add, ← sym_sub, sym_norm]
  rfl

end SigmaModel.InitialHalf



