module

public import SigmaModel.Proofs.Obs.Fold.FoldProduct
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! Folding convolution and grid kernels through a lattice quotient (L782, L1011). -/

public section

namespace SigmaModel.ObsFold

/-- Translation through an additive map into the fine or coarse lattice. -/
@[instance_reducible] private def translateAction {Γ : Type} [AddGroup Γ]
    (shift : Γ →+ Lattice) : AddAction Γ Lattice where
  vadd γ x := shift γ + x
  zero_vadd x := by
    change shift 0 + x = x
    simp
  add_vadd a b x := by
    change shift (a + b) + x = shift a + (shift b + x)
    rw [map_add, add_assoc]

private theorem orbit_iff {Γ G : Type} [AddGroup Γ] [AddCommGroup G]
    (T : Periods G) (s : Γ →+ Lattice) (h : ∀ x, T.proj x = 0 ↔ x ∈ Set.range s)
    (x y : Lattice) : T.proj x = T.proj y ↔ ∃ γ, s γ + x = y := by
  constructor
  · intro he
    have hz : T.proj (y - x) = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨γ, hγ⟩ := (h (y - x)).mp hz
    exact ⟨γ, by rw [hγ, sub_add_cancel]⟩
  · rintro ⟨γ, rfl⟩
    rw [map_add, (h _).mpr ⟨γ, rfl⟩, zero_add]

theorem fold_mul {Γ G₁ G₂ G₃ : Type} [AddGroup Γ] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃]
    (T₁ : Periods G₁) (T₂ : Periods G₂) (T₃ : Periods G₃)
    (s₂ s₃ : Γ →+ Lattice)
    (hs₂ : ∀ x, T₂.proj x = 0 ↔ x ∈ Set.range s₂)
    (hs₃ : ∀ x, T₃.proj x = 0 ↔ x ∈ Set.range s₃)
    {K J : Lattice → Lattice → ℝ} (hK : AbsBound K) (hJ : AbsBound J)
    (hJinv : ∀ γ y z, J (s₂ γ + y) (s₃ γ + z) = J y z) :
    foldKernel T₁.lift T₃.proj (kerMul K J) =
      kerMul (foldKernel T₁.lift T₂.proj K) (foldKernel T₂.lift T₃.proj J) := by
  have h := FoldProduct.proof
  exact @h Γ Lattice Lattice Lattice G₁ G₂ G₃ _ (translateAction s₂)
    (translateAction s₂) (translateAction s₃) T₁.lift T₂.lift T₂.proj T₃.proj K J
    T₂.proj_lift (orbit_iff T₂ s₂ hs₂) (orbit_iff T₃ s₃ hs₃) hJinv
    (hK.rowProduct hJ) hK.row hJ.row

private theorem sum_point_in_fibre {Y G : Type} [DecidableEq Y] [DecidableEq G]
    (p : Y → G) (y : Y) (v : G) (r : ℝ) :
    (∑' z : {z // p z = v}, if z.val = y then r else 0) = if v = p y then r else 0 := by
  classical
  by_cases h : p y = v
  · subst v
    rw [tsum_eq_single ⟨y, rfl⟩]
    · simp
    · intro z hz
      exact ite_eq_right (fun he => hz (Subtype.ext he))
  · suffices (fun z : {z // p z = v} => if z.val = y then r else 0) = 0 by
      rw [this, ite_eq_right (Ne.symm h)]
      exact tsum_zero
    funext z
    exact ite_eq_right (fun he => h ((congrArg p he).symm.trans z.property))

theorem fold_point {X G : Type} [AddCommGroup G] [DecidableEq G] (T : Periods G)
    (lift : X → Lattice) (b : Lattice → Lattice) (r : ℝ) (x : X) (y : G) :
    foldKernel lift T.proj (fun u v => if v = b u then r else 0) x y =
      if y = T.proj (b (lift x)) then r else 0 :=
  sum_point_in_fibre T.proj (b (lift x)) y r

theorem fold_one {G : Type} [AddCommGroup G] (T : Periods G) :
    foldKernel T.lift T.proj kerOne = kerOne := by
  classical
  funext x y
  have h : (fun u v : Lattice => if v = u then (1 : ℝ) else 0) = kerOne := by
    funext u v
    by_cases he : u = v <;> simp [kerOne, he, eq_comm]
  have hh := fold_point T T.lift id 1 x y
  rw [show (fun u v : Lattice => if v = id u then (1 : ℝ) else 0) = kerOne from h,
    id_eq, T.proj_lift] at hh
  rw [hh]
  by_cases he : x = y <;> simp [kerOne, he, eq_comm]

theorem fold_add {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {A B : Lattice → Lattice → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) :
    foldKernel T.lift U.proj (fun x y => A x y + B x y) =
      fun x y => foldKernel T.lift U.proj A x y + foldKernel T.lift U.proj B x y := by
  funext x y
  exact ((hA.row (T.lift x)).of_norm.subtype _).tsum_add ((hB.row (T.lift x)).of_norm.subtype _)

theorem fold_sub {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {A B : Lattice → Lattice → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) :
    foldKernel T.lift U.proj (fun x y => A x y - B x y) =
      fun x y => foldKernel T.lift U.proj A x y - foldKernel T.lift U.proj B x y := by
  funext x y
  exact ((hA.row (T.lift x)).of_norm.subtype _).tsum_sub ((hB.row (T.lift x)).of_norm.subtype _)

end SigmaModel.ObsFold
