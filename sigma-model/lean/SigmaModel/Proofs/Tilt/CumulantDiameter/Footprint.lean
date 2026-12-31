module

public import SigmaModel.Statements.Tilt.Upper
public import SigmaModel.Proofs.Tilt.PathTranslates.Torus

/-! Microscopic supports of the profile tests for `TiltCumulantDiameter`, P2:L5249. -/

public section

open Finset SigmaModel.Tilt SigmaModel.TiltPathTranslates

namespace SigmaModel.TiltCumulantDiameter

/-- The microscopic sites used by the test at a single anchor. -/
def footprint {m : ℕ} (L J j : ℕ) (A : Finset (Site 0 0)) (x : Site m m) :
    Finset (Site (m * L^J) (m * L^J)) :=
  A.biUnion fun a =>
    square (placed L (J-j) (placed (R' := m * L^j) L j x a) (0 : Site 0 0)) (L^(J-j))

/-- Every test depends only on the spins of its microscopic footprint. -/
theorem test_eq_of_agree {n m L J j : ℕ} {β : ℝ} {A : Finset (Site 0 0)}
    {X : Config (Site (m * L^J) (m * L^J)) n → Site (m * L^j) (m * L^j) → Amb n}
    (hX : MicroscopicRead n L J m j β X) (u : A × Fin n → ℂ) (x : Site m m)
    {q q' : Config (Site (m * L^J) (m * L^J)) n}
    (hq : ∀ y ∈ footprint L J j A x, q y = q' y) :
    complexTest L j A X u x q = complexTest L j A X u x q' := by
  unfold complexTest profile
  apply sum_congr rfl
  intro a _
  have hx : X q (placed L j x a.1) = X q' (placed L j x a.1) := by
    rw [hX q, hX q']
    congr 1
    exact sum_congr rfl fun y hy => congrArg Subtype.val
      (hq y (mem_biUnion.mpr ⟨a.1, a.1.property, hy⟩))
  simp only [hx]

theorem continuous_microscopicRead {n m L J j : ℕ} {β : ℝ}
    {X : Config (Site (m * L^J) (m * L^J)) n → Site (m * L^j) (m * L^j) → Amb n}
    (hX : MicroscopicRead n L J m j β X) (z : Site (m * L^j) (m * L^j)) :
    Continuous (fun q => X q z) := by
  have h : (fun q => X q z) = _ := funext (fun q => hX q z)
  rw [h]
  fun_prop

theorem continuous_complexTest {Ω : Type*} [TopologicalSpace Ω] {n m V : ℕ}
    {X : Ω → Site V V → Amb n} (hX : ∀ z, Continuous (fun q => X q z))
    (L j : ℕ) (A : Finset (Site 0 0)) (u : A × Fin n → ℂ) (x : Site m m) :
    Continuous (complexTest L j A X u x) := by
  unfold complexTest profile
  exact continuous_finsetSum _ fun a _ => continuous_const.mul
    (Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ a.2).comp (hX (placed L j x a.1))))

theorem scaleHom_intCast {m B R : ℕ} [NeZero m] (h : R = B * m) (z : ℤ) :
    scaleHom m B R h (z : ZMod m) = ((B : ℤ) * z : ℤ) := by
  rw [scaleHom_apply h, ← Int.cast_natCast, Nat.cast_mul, ZMod.val_intCast,
    ZMod.intCast_eq_intCast_iff_dvd_sub, h, Nat.cast_mul]
  refine ⟨z / (m : ℤ), ?_⟩
  have hz := Int.emod_add_mul_ediv z m
  calc
    (B : ℤ) * z - B * (z % (m : ℤ)) = (B : ℤ) * (z - z % (m : ℤ)) := by ring
    _ = _ := by rw [show z - z % (m : ℤ) = (m : ℤ) * (z / (m : ℤ)) by omega]; ring

private theorem block_coord {m L J j : ℕ} [NeZero m] [NeZero (m * L^j)]
    (hj : j ≤ J) (x : ZMod m) (a : ℤ) (k : ℕ) :
    let B := L^J
    let D := L^(J-j)
    let hm : m * L^J = B * m := Nat.mul_comm _ _
    ((D * (((L^j * x.val : ℕ) : ZMod (m * L^j)) + (a : ZMod (m * L^j))).val : ℕ) :
        ZMod (m * L^J)) + (k : ZMod (m * L^J)) =
      scaleHom m B _ hm x + ((D * a + k : ℤ) : ZMod (m * L^J)) := by
  dsimp only
  have hpow : L^(J-j) * L^j = L^J := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hmul : m * L^J = L^(J-j) * (m * L^j) := by
    rw [← mul_left_comm, hpow]
  rw [← scaleHom_apply hmul, map_add, scaleHom_intCast,
    scaleHom_apply (Nat.mul_comm m (L^J))]
  have h := scaleHom_intCast hmul ((L^j * x.val : ℕ) : ℤ)
  rw [Int.cast_natCast, ← Nat.cast_mul, Int.cast_natCast, ← Nat.mul_assoc, hpow] at h
  rw [h, Int.cast_add, Int.cast_natCast, add_assoc]

/-- Each microscopic coordinate differs from the scaled anchor by at most
`H * L^J`, where `H-1` bounds the absolute values of the profile offsets. -/
theorem mem_footprint_coords {m L J j H : ℕ} [NeZero m] [NeZero (m * L^j)]
    {A : Finset (Site 0 0)} (hL : 0 < L) (hj : j ≤ J)
    (hA : ∀ a ∈ A, a.1.valMinAbs.natAbs + 1 ≤ H ∧ a.2.valMinAbs.natAbs + 1 ≤ H)
    {x : Site m m} {y : Site (m * L^J) (m * L^J)} (hy : y ∈ footprint L J j A x) :
    let B := L^J
    let f := scaleHom m B (m * B) (Nat.mul_comm _ _)
    ∃ δ₁ δ₂ : ℤ, δ₁.natAbs ≤ H * B ∧ δ₂.natAbs ≤ H * B ∧
      y.1 = f x.1 + (δ₁ : ZMod (m * B)) ∧ y.2 = f x.2 + (δ₂ : ZMod (m * B)) := by
  obtain ⟨a, ha, hy⟩ := mem_biUnion.mp hy
  obtain ⟨⟨k₁, k₂⟩, hk, rfl⟩ := mem_image.mp hy
  rw [mem_product, mem_range, mem_range] at hk
  have hpow : L^(J-j) * L^j = L^J := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hD : L^(J-j) ≤ L^J := by
    calc
      _ ≤ L^(J-j) * L^j := Nat.le_mul_of_pos_right _ (pow_pos hL _)
      _ = _ := hpow
  have bound (a : ℤ) (k : ℕ) (ha : a.natAbs + 1 ≤ H) (hk : k < L^(J-j)) :
      ((L^(J-j) : ℕ) * a + k : ℤ).natAbs ≤ H * L^J := by
    calc
      _ ≤ L^(J-j) * a.natAbs + k := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_add_le
          (((L^(J-j) : ℕ) : ℤ) * a) (k : ℤ)
      _ ≤ L^(J-j) * (a.natAbs + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_comm (L^(J-j)) _ ▸ Nat.mul_le_mul ha hD
  refine ⟨_, _, bound a.1.valMinAbs k₁ (hA a ha).1 hk.1,
    bound a.2.valMinAbs k₂ (hA a ha).2 hk.2, ?_, ?_⟩
  · simp only [placed, Prod.fst_add, Prod.fst_zero, ZMod.valMinAbs_zero, Int.cast_zero, add_zero]
    exact block_coord (L := L) hj x.1 a.1.valMinAbs k₁
  · simp only [placed, Prod.snd_add, Prod.snd_zero, ZMod.valMinAbs_zero, Int.cast_zero, add_zero]
    exact block_coord (L := L) hj x.2 a.2.valMinAbs k₂

end SigmaModel.TiltCumulantDiameter
