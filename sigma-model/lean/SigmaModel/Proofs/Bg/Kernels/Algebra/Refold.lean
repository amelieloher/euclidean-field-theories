module

public import SigmaModel.Statements.Bg.Kernels.Refold

/-!
`KernelRefold` identifies the two foldings for the cell periods at L6652–L6654,
with periodized kernel identities as used at L1011.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

theorem KernelRefold.proof : KernelRefold.Stmt := by
  intro W D _hW hD G G' _ _ q q' hq hq' hker
  let eD := Equiv.ofBijective _ hD
  have hinj : ∀ Y Y' : Lattice, W *ᵥ Y = W *ᵥ Y' → Y = Y' := by
    intro Y Y' h
    obtain ⟨⟨x, _⟩, _⟩ := hD.2 0
    have : eD (x, Y) = eD (x, Y') := congrArg (· + (x : Lattice)) h
    exact congrArg Prod.snd (eD.injective this)
  have hwd : ∀ (x : D) (Y Y' : Lattice),
      q' Y = q' Y' → q (W *ᵥ Y + x) = q (W *ᵥ Y' + x) := by
    intro x Y Y' h
    rw [← sub_eq_zero, ← map_sub, hker]
    exact ⟨Y - Y', by rw [map_sub, h, sub_self], by rw [Matrix.mulVec_sub]; abel⟩
  let s := Function.surjInv hq'
  have hs : ∀ y, q' (s y) = y := Function.surjInv_eq hq'
  let f : D × G' → G := fun x => q (W *ᵥ s x.2 + x.1)
  have hf : ∀ (x : D) (Y : Lattice), f (x, q' Y) = q (W *ᵥ Y + x)
    := fun x Y => hwd x _ _ (hs _)
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      obtain ⟨Y, rfl⟩ := hq' y
      obtain ⟨Y', rfl⟩ := hq' y'
      rw [hf, hf, ← sub_eq_zero, ← map_sub, hker] at h
      obtain ⟨Z, hZ, h⟩ := h
      have h1 : eD (x, Y) = eD (x', Y' + Z) := by
        change W *ᵥ Y + (x : Lattice) = W *ᵥ (Y' + Z) + (x' : Lattice)
        rw [Matrix.mulVec_add, ← h]; abel
      have h2 := eD.injective h1
      have h3 : Y = Y' + Z := congrArg Prod.snd h2
      have h4 : x = x' := congrArg Prod.fst h2
      exact Prod.ext h4 (by simp [h3, hZ])
    · intro g
      obtain ⟨z, rfl⟩ := hq g
      obtain ⟨⟨x, Y⟩, h⟩ := hD.2 z
      exact ⟨(x, q' Y), by rw [hf]; exact congrArg q h⟩
  refine ⟨Equiv.ofBijective f hbij, hf, ?_⟩
  rintro R _ K ⟨i, y⟩ ⟨j, y'⟩
  obtain ⟨Y, rfl⟩ := hq' y
  obtain ⟨Y', rfl⟩ := hq' y'
  have hval : ∀ (x : D) (Y : Lattice), Equiv.ofBijective f hbij (x, q' Y) = q (W *ᵥ Y + x)
    := hf
  rw [hval, hval]
  unfold periodizeKernel
  symm
  have hto : ∀ Z : {Z : Lattice // q' Z = q' Y' - q' Y},
      q (W *ᵥ (Z : Lattice) + (j : Lattice) - i) = q (W *ᵥ Y' + j) - q (W *ᵥ Y + i) := by
    rintro ⟨Z, hZ⟩
    have h1 := (hker (W *ᵥ Z + (j : Lattice) - i - ((W *ᵥ Y' + j) - (W *ᵥ Y + i)))).2
      ⟨Z - (Y' - Y), by rw [map_sub, map_sub, hZ, sub_self], by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; abel⟩
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, map_sub]
  let φ : {Z : Lattice // q' Z = q' Y' - q' Y} →
      {z : Lattice // q z = q (W *ᵥ Y' + j) - q (W *ᵥ Y + i)} :=
    fun Z => ⟨W *ᵥ (Z : Lattice) + (j : Lattice) - i, hto Z⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro Z Z' h
      have h1 : W *ᵥ (Z : Lattice) + (j : Lattice) - i = W *ᵥ (Z' : Lattice) + (j : Lattice) - i :=
        congrArg Subtype.val h
      exact Subtype.ext (hinj _ _ (add_right_cancel (sub_left_injective h1)))
    · rintro ⟨z, hz⟩
      rw [← sub_eq_zero, ← map_sub, ← map_sub, hker] at hz
      obtain ⟨Z, hZ, h⟩ := hz
      refine ⟨⟨Z + (Y' - Y), by rw [map_add, map_sub, hZ, zero_add]⟩, Subtype.ext ?_⟩
      change W *ᵥ (Z + (Y' - Y)) + (j : Lattice) - i = z
      rw [Matrix.mulVec_add, ← h, Matrix.mulVec_sub]; abel
  exact (Equiv.ofBijective φ hφ).tsum_eq (fun z => K z)

end SigmaModel.Bg
