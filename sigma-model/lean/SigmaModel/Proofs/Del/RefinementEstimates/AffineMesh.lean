module

public import SigmaModel.Statements.Del.RefinementPieces

/-!
# DelRefinementEstimates: derivatives on open mesh triangles
The local affine interpolant of P2:L4461–4464 reads one horizontal and one vertical edge
on each open triangle.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Del

/-- The affine cell formula before imposing periodicity or unit length on the nodal values. -/
@[expose] noncomputable def meshField (h : ℝ) (u : ℤ × ℤ → Amb 3) (z : E2) : Amb 3 :=
  let m := ⌊z 0/h⌋
  let n := ⌊z 1/h⌋
  let x := z 0/h - m
  let y := z 1/h - n
  if x+y ≤ 1 then
    (1-x-y) • u (m,n) + x • u (m+1,n) + y • u (m,n+1)
  else
    (x+y-1) • u (m+1,n+1) + (1-y) • u (m+1,n) + (1-x) • u (m,n+1)

theorem meshField_eq_affineField {R : ℕ} [NeZero R] (h : ℝ) (o : Site R R)
    (q : Config (Site R R) 3) :
    meshField h (fun z => (q (o+((z.1 : ZMod R),(z.2 : ZMod R))) : Amb 3)) =
      affineField h o q := by
  funext z
  unfold meshField affineField
  have hp (a b c d : ZMod R) : ((a,b) : Site R R)+(c,d) = (a+c,b+d) := rfl
  simp only [Int.cast_add, Int.cast_one, add_assoc, hp, add_zero]

private theorem proj_hasFDerivAt (h : ℝ) (i : Fin 2) (m : ℤ) (z : E2) :
    HasFDerivAt (fun w : E2 => w i / h - m)
      (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)
  simpa only [div_eq_inv_mul, EuclideanSpace.coe_proj] using (hp.const_mul h⁻¹).sub_const
    (m : ℝ)

private theorem stable_floor {h : ℝ} {z : E2} {i : Fin 2} {m : ℤ}
    (hlo : (m : ℝ) < z i / h) (hhi : z i / h < m+1) :
    ∀ᶠ w in nhds z, ⌊w i / h⌋ = m := by
  have hp : Continuous fun w : E2 => w i/h :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.div_const h
  have ht := (isOpen_Ioo.preimage hp).mem_nhds (show z ∈ (fun w : E2 => w i/h) ⁻¹'
    Set.Ioo (m : ℝ) (m+1) from ⟨hlo,hhi⟩)
  filter_upwards [ht] with w hw
  exact Int.floor_eq_iff.mpr ⟨hw.1.le, hw.2⟩

/-- In the lower open triangle, the derivative reads the two edges from its lower corner. -/
theorem hasFDerivAt_mesh_lower (h : ℝ) (u : ℤ × ℤ → Amb 3) (z : E2) (m n : ℤ)
    (hx₀ : (m : ℝ) < z 0/h) (hx₁ : z 0/h < m+1)
    (hy₀ : (n : ℝ) < z 1/h) (hy₁ : z 1/h < n+1)
    (hs : z 0/h-m+(z 1/h-n) < 1) :
    HasFDerivAt (meshField h u)
      ((h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (u (m+1,n)-u (m,n)) +
        (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (u (m,n+1)-u (m,n))) z := by
  have hx := proj_hasFDerivAt h 0 m z
  have hy := proj_hasFDerivAt h 1 n z
  have hf := ((hx.smul_const (u (m+1,n)-u (m,n))).add
    (hy.smul_const (u (m,n+1)-u (m,n)))).const_add (u (m,n))
  apply hf.congr_of_eventuallyEq
  have hxy := (hx.continuousAt.add hy.continuousAt).eventually_lt continuousAt_const hs
  filter_upwards [stable_floor hx₀ hx₁, stable_floor hy₀ hy₁, hxy] with w hm hn hw
  unfold meshField
  dsimp only
  change w 0/h-m+(w 1/h-n) < 1 at hw
  rw [hm, hn, ite_eq_left hw.le]
  simp only [Pi.add_apply, sub_smul, one_smul, smul_sub]
  abel

/-- In the upper open triangle, the derivative reads the two edges at its upper corner. -/
theorem hasFDerivAt_mesh_upper (h : ℝ) (u : ℤ × ℤ → Amb 3) (z : E2) (m n : ℤ)
    (hx₀ : (m : ℝ) < z 0/h) (hx₁ : z 0/h < m+1)
    (hy₀ : (n : ℝ) < z 1/h) (hy₁ : z 1/h < n+1)
    (hs : 1 < z 0/h-m+(z 1/h-n)) :
    HasFDerivAt (meshField h u)
      ((h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (u (m+1,n+1)-u (m,n+1)) +
        (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (u (m+1,n+1)-u (m+1,n))) z := by
  have hx := proj_hasFDerivAt h 0 m z
  have hy := proj_hasFDerivAt h 1 n z
  have hf := ((hx.smul_const (u (m+1,n+1)-u (m,n+1))).add
    (hy.smul_const (u (m+1,n+1)-u (m+1,n)))).const_add
    (u (m+1,n)+u (m,n+1)-u (m+1,n+1))
  apply hf.congr_of_eventuallyEq
  have hxy := continuousAt_const.eventually_lt (hx.continuousAt.add hy.continuousAt) hs
  filter_upwards [stable_floor hx₀ hx₁, stable_floor hy₀ hy₁, hxy] with w hm hn hw
  unfold meshField
  dsimp only
  change 1 < w 0/h-m+(w 1/h-n) at hw
  rw [hm, hn, ite_eq_right (not_le.mpr hw)]
  simp only [Pi.add_apply, sub_smul, add_smul, one_smul, smul_sub]
  abel

end SigmaModel.DelRefinementEstimates


