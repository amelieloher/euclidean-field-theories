module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Weights
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Geometry

/-! FieldLiftLocal, L7999–L8012: periodized cell weights and squared sums. -/

public section

namespace SigmaModel.FieldLiftLocalAux

/-- A finite supported function folded into a fibre with at most one supported
element takes that element's value. -/
theorem fibre_weight_eq {α γ : Type*} (p : α → γ) (D : Finset α) (w : α → ℝ)
    (hw : ∀ z ∉ D, w z = 0) (hi : Set.InjOn p D) (z : α) (hz : z ∈ D) :
    (∑' y : {y // p y = p z}, w y.val) = w z := by
  classical
  rw [tsum_eq_single ⟨z,rfl⟩]
  intro y hy
  apply hw
  intro hyD
  apply hy
  apply Subtype.ext
  exact hi hyD hz y.property

/-- A folded weight is zero away from the image of its support. -/
theorem fibre_weight_zero {α γ : Type*} [DecidableEq γ] (p : α → γ) (D : Finset α) (w : α → ℝ)
    (hw : ∀ z ∉ D, w z = 0) (x : γ) (hx : x ∉ D.image p) :
    (∑' y : {y // p y = x}, w y.val) = 0 := by
  classical
  have h (y : {y // p y = x}) : w y.val = 0 := hw _ fun hy =>
    hx (Finset.mem_image.mpr ⟨y.val,hy,y.property⟩)
  simp [h]

/-- Periodization preserves the squared sum on an embedded finite support. -/
theorem fibre_weight_square {α γ : Type*} [Fintype γ] (p : α → γ)
    (D : Finset α) (w : α → ℝ) (hw : ∀ z ∉ D, w z = 0)
    (hi : Set.InjOn p D) :
    (∑ x : γ, (∑' y : {y // p y = x}, w y.val)^2) = ∑' z, w z^2 := by
  classical
  let v (x : γ) := ∑' y : {y // p y = x}, w y.val
  change ∑ x, v x ^ 2 = _
  rw [← Finset.sum_subset (Finset.subset_univ (D.image p)) (f := fun x => v x ^ 2)
    (fun x _ hx => by dsimp [v]; rw [fibre_weight_zero p D w hw x hx]; simp),
    Finset.sum_image hi]
  rw [tsum_eq_sum (s := D) (fun z hz => by rw [hw z hz, zero_pow (by decide : 2 ≠ 0)])]
  exact Finset.sum_congr rfl fun z hz => congrArg (fun r : ℝ => r^2)
    (fibre_weight_eq p D w hw hi z hz)

/-- Coarse shift of a folded plane weight agrees with folding a shifted weight. -/
theorem fieldCoarseWeight_shift (X : TorusChain) (k : ℕ)
    (o v : Lattice) (w : Lattice → ℝ) (z : X.Grp k) :
    X.fieldCoarseWeight k o w (z+(X.per k).proj v) =
      X.fieldCoarseWeight k o (fun x => w (x+v)) z := by
  let e : {y : Lattice // (X.per k).proj (o+y) = z+(X.per k).proj v} ≃
      {y : Lattice // (X.per k).proj (o+y) = z} :=
    { toFun := fun y => ⟨y.val-v, by
        rw [show o+(y.val-v) = o+y.val-v by abel, map_sub, y.property, add_sub_cancel_right]⟩
      invFun := fun y => ⟨y.val+v, by
        rw [← add_assoc, map_add, y.property]⟩
      left_inv := fun y => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right _ _) }
  unfold TorusChain.fieldCoarseWeight
  rw [← e.tsum_eq (fun y => w (y.val+v))]
  congr 1
  funext y
  simp [e]

/-- Periodic folding and a lattice difference commute for finite weights. -/
theorem fieldCoarseWeight_difference (X : TorusChain) (k : ℕ)
    (o v : Lattice) (w : Lattice → ℝ) (hw : (Function.support w).Finite)
    (z : X.Grp k) :
    X.fieldCoarseWeight k o w (z+(X.per k).proj v) - X.fieldCoarseWeight k o w z =
      X.fieldCoarseWeight k o (fun x => w (x+v)-w x) z := by
  rw [fieldCoarseWeight_shift]
  unfold TorusChain.fieldCoarseWeight
  have h₁ : Summable w := summable_of_hasFiniteSupport hw
  have h₂ : Summable (fun x => w (x+v)) := (Equiv.addRight v).summable_iff.mpr h₁
  exact (Summable.tsum_sub (h₂.subtype _) (h₁.subtype _)).symm

/-- Injectivity of the projected plane sites on a coordinate box of radius
(3m^2), when the period is large enough. -/
theorem coarse_proj_inj {m : ℝ} (hm : 1 ≤ m) {T : ℕ → ℕ}
    [∀ j, NeZero (T j)] (k : ℕ) (hT : 8*m^2 < T k) (o : Lattice)
    (D : Finset Lattice) (hD : ∀ z ∈ D, ∀ i, |(z i : ℝ)| ≤ 3*m^2) :
    Set.InjOn (fun z => ((rectChain T T).per k).proj (o+z)) D := by
  intro z hz y hy he
  have he' : ((rectChain T T).per k).proj z = ((rectChain T T).per k).proj y := by
    change ((rectChain T T).per k).proj (o+z) =
      ((rectChain T T).per k).proj (o+y) at he
    rw [map_add, map_add] at he
    exact add_left_cancel he
  have h' : fieldCorner (T k) (T k) 1 z = fieldCorner (T k) (T k) 1 y := by
    simpa [fieldCorner, Bg.reduceSite, Periods.square] using he'
  have h'' : mobSite (fieldCorner (T k) (T k) 1 z) ((0,0) : MobOffset 1) =
      mobSite (fieldCorner (T k) (T k) 1 y) ((0,0) : MobOffset 1) :=
    congrArg (fun a => mobSite a ((0,0) : MobOffset 1)) h'
  exact (FieldValueGamma.read_injective hm (by decide : 0 < 1) (by simpa using hT)
    (hD z hz) (hD y hy) h'').1

/-- A bound for the squared coarse masses and their first lattice differences,
using the planar mass estimates of L7943–L7946. -/
theorem folded_weights {m : ℝ} (hm : 1 ≤ m) {T : ℕ → ℕ}
    [∀ j, NeZero (T j)] (k : ℕ) (hT : 32*m^2 < T k) (o : Lattice)
    (w : Lattice → ℝ) (hw : (Function.support w).Finite)
    (hs : ∀ z, w z ≠ 0 → ∀ i, |(z i : ℝ)| ≤ 3*m^2) :
    let X := rectChain T T
    let W := X.fieldCoarseWeight k o w
    (∑ x, W x ^ 2) = ∑' z, w z ^ 2 ∧
      ∀ i : Fin 2, (∑ x, (W (x+(X.per k).step i) - W x)^2) =
        ∑' z, (w (z+Bg.latticeStep i)-w z)^2 := by
  classical
  intro X W
  let D := hw.toFinset
  have hD (z : Lattice) : z ∈ D ↔ w z ≠ 0 := hw.mem_toFinset
  constructor
  · exact fibre_weight_square (fun z => (X.per k).proj (o+z)) D w
      (fun z hz => by by_contra! h; exact hz ((hD z).mpr h))
      (coarse_proj_inj hm k (by nlinarith) o D (fun z hz => hs z ((hD z).mp hz)))
  · intro i
    let v := Bg.latticeStep i
    let D' := D ∪ D.map (Equiv.subRight v).toEmbedding
    have hD' (z : Lattice) (hz : z ∉ D') : w (z+v)-w z = 0 := by
      have hz1 : z ∉ D := fun h => hz (Finset.mem_union_left _ h)
      have hz2 : z+v ∉ D := fun h =>
        hz (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨z+v,h,by simp⟩))
      rw [not_ne_iff.mp ((not_congr (hD z)).mp hz1),
        not_ne_iff.mp ((not_congr (hD (z+v))).mp hz2), sub_self]
    have hcoord (z : Lattice) (hz : z ∈ D') (j : Fin 2) :
        |(z j : ℝ)| ≤ 3*(2*m)^2 := by
      rcases Finset.mem_union.mp hz with h | h
      · exact (hs z ((hD z).mp h) j).trans (by nlinarith)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
        have hv : |(v j : ℝ)| ≤ 1 := by
          by_cases h : j = i <;> simp [v, Bg.latticeStep, h]
        have hd : |((y-v) j : ℝ)| ≤ |(y j : ℝ)| + |(v j : ℝ)| := by
          simpa only [Pi.sub_apply, Int.cast_sub] using abs_sub (y j : ℝ) (v j : ℝ)
        have hh := hs y ((hD y).mp hy) j
        exact hd.trans (by nlinarith)
    have H : 8*(2*m)^2 < T k := by nlinarith
    have hinj := coarse_proj_inj (by linarith : 1 ≤ 2*m) k H o D' hcoord
    have he (x : X.Grp k) : W (x+(X.per k).step i) - W x =
        X.fieldCoarseWeight k o (fun z => w (z+v)-w z) x := by
      have hv : (X.per k).step i = (X.per k).proj v := by
        fin_cases i <;> rfl
      rw [hv]
      exact fieldCoarseWeight_difference X k o v w hw x
    simp_rw [he]
    exact fibre_weight_square _ D' _ hD' hinj

end SigmaModel.FieldLiftLocalAux
