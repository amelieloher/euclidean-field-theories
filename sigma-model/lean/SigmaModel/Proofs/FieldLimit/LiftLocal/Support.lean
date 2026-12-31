module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Geometry
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Telescope
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Range

/-! FieldLiftLocal, L7999–L8002: preservation of the microscopic comparison box. -/

public section

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

variable {n L k : ℕ} [NeZero L] {φ : ℝ → ℝ}
variable {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "g" => fun _ : ℕ => ordinaryGrid φ L

/-- The forward-averaged lifted field is supported inside the comparison square. -/
theorem lifted_field_support (hL : 0 < L) (hc : (X).IsCompatible g k)
    (D : ℕ → LiftStepData n L) (b : ℕ → ℝ) (o : Lattice)
    (w : Lattice → ℝ) (u : Amb n) (R : ℕ → ℝ) (hR : ∀ i < k, 0 ≤ R i)
    (hker : ∀ i < k, ∀ (q : (X).LocHistory k n) a b',
      (X).liftHistoryStep D q i a b' ≠ 0 →
        (X).liftParentDist (g i) i a.1 b'.1 ≤ R i)
    (a : Site (T 0) (T 0)) (s pad : ℕ)
    (hcell : ∀ z, w z ≠ 0 → square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) ⊆
      square (a + ((pad : ZMod (T 0)), (pad : ZMod (T 0)))) (s-2*pad))
    (hroom : ∑ i ∈ Finset.range k, (L : ℝ)^i * (L+R i) ≤ pad) :
    let A := (X).fieldRotation (J := k) ⟨k, Nat.lt_succ_self k⟩ o w u
    let U := (X).pointLifted g b (fun q => (X).pointLiftedArray D q 0 k (Nat.zero_le _)) A
    ∀ q x, x ∉ square a s → U q x = 0 := by
  intro A U q x hx
  have ht (h : (X).LocHistory k n) (c : LiftLabel ((X).Grp k) n)
      (y : Site (T 0) (T 0)) (hA : A h c ≠ 0)
      (hy : owner (φ := φ) (L := L) k y = c.1) :
      y ∈ square (a + ((pad : ZMod (T 0)), (pad : ZMod (T 0)))) (s-2*pad) := by
    obtain ⟨z, hz, hz'⟩ := fieldRotation_support hL hc le_rfl o w u h c y hy hA
    exact hcell z hz hz'
  have hsup := (support_collar hL hc k le_rfl D (fun c h => A h c) R hR hker
    a s pad 0 ht (by simpa using hroom)).1
  have hzero (h : (X).LocHistory k n) (τ : Bg.RotPlane n) :
      (X).pointLiftedArray D h 0 k (Nat.zero_le _) (A h) (x, τ) = 0 := by
    rw [pointLiftedArray_eq_lifted]
    by_contra! hz
    apply hx
    have hh := hsup 0 (Nat.zero_le _) h (x, τ) x
      (owner_zero (φ := φ) (L := L) x) hz
    simpa only [Nat.cast_zero, Nat.mul_zero, Nat.sub_zero,
      show ((0 : ZMod (T 0)), (0 : ZMod (T 0))) = 0 from rfl, add_zero] using hh
  apply WithLp.ofLp_injective 2
  funext i
  change (X).liftHat g b (fun h =>
    liftGenerator ((X).pointLiftedArray D h 0 k (Nat.zero_le _) (A h)) x (h 0 x) i) q = 0
  have he : (fun h =>
    liftGenerator ((X).pointLiftedArray D h 0 k (Nat.zero_le _) (A h)) x (h 0 x) i) =
      fun _ => 0 := by
    funext h
    simp [liftGenerator, hzero]
  rw [he]
  simp [TorusChain.liftHat]

end SigmaModel.FieldLiftLocalAux
