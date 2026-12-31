module

public import SigmaModel.Proofs.Obs.EdgeMap.Bounds
public import SigmaModel.Proofs.Step.Array.Polynomial

/-! Differentiation and convolution of absolutely convergent kernels, L962–L973. -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

/-- Fine differences commute with an absolutely summable linear combination of uniformly
bounded functions. -/
theorem latticeDiff_tsum_mul {I : Type} (ds : List (Fin 2))
    (F : Lattice → I → ℝ) (k : I → ℝ) (hk : Summable (fun j => |k j|))
    {M : ℝ} (hF : ∀ x j, |F x j| ≤ M) (x : Lattice) :
    latticeDiff ds (fun z => ∑' j, F z j * k j) x =
      ∑' j, latticeDiff ds (fun z => F z j) x * k j := by
  induction ds generalizing F M with
  | nil => rfl
  | cons i ds ih =>
    have hs (z : Lattice) : Summable (fun j => F z j * k j) :=
      Summable.of_norm_bounded (hk.mul_left M) fun j => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hF z j) (abs_nonneg _)
    have he : (fun z => (∑' j, F (z + unitStep i) j * k j) - (∑' j, F z j * k j)) =
        fun z => ∑' j, (F (z + unitStep i) j - F z j) * k j := by
      funext z
      simp only [sub_mul, (hs (z + unitStep i)).tsum_sub (hs z)]
    simp only [latticeDiff, he]
    apply ih (fun z j => F (z + unitStep i) j - F z j) (M := 2*M)
    intro z j
    exact (abs_sub _ _).trans (by linarith only [hF (z + unitStep i) j, hF z j])

/-- Convolution with a weighted row preserves an exponential entry majorant. -/
theorem left_product_pointwise {X Y Z : Type} (K : X → Y → ℝ) (F : Y → Z → ℝ)
    (d₁ : X → Y → ℝ) (d₂ : Y → Z → ℝ) (d₃ : X → Z → ℝ)
    {a r c M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hK : KernelLe d₁ a K r c)
    (hF : ∀ y z, |F y z| ≤ M * Real.exp (-a * d₂ y z))
    (ht : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) (x : X) (z : Z) :
    |kerMul K F x z| ≤ r * M * Real.exp (-a * d₃ x z) := by
  let C := M * Real.exp (-a * d₃ x z)
  have hle (y : Y) : ‖K x y * F y z‖ ≤
      Real.exp (a * d₁ x y) * ‖K x y‖ * C := by
    rw [norm_mul, Real.norm_eq_abs]
    have he : Real.exp (-a * d₂ y z) ≤
        Real.exp (a * d₁ x y) * Real.exp (-a * d₃ x z) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (ht x y z) ha])
    calc
      _ ≤ |K x y| * (M * Real.exp (-a * d₂ y z)) :=
        mul_le_mul_of_nonneg_left (hF y z) (abs_nonneg _)
      _ ≤ |K x y| * (M * (Real.exp (a * d₁ x y) * Real.exp (-a * d₃ x z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hM) (abs_nonneg _)
      _ = _ := by dsimp only [C]; ring
  have hs := (hK.1 x).1.hasSum.mul_right C
  have hh := tsum_of_norm_bounded hs hle
  rw [Real.norm_eq_abs] at hh
  refine hh.trans ?_
  calc
    _ ≤ r * C := mul_le_mul_of_nonneg_right (hK.1 x).2 (by dsimp [C]; positivity)
    _ = _ := by dsimp [C]; ring

/-- The column version of the exponential composition majorant. -/
theorem right_product_pointwise {X Y Z : Type} (F : X → Y → ℝ) (K : Y → Z → ℝ)
    (d₁ : X → Y → ℝ) (d₂ : Y → Z → ℝ) (d₃ : X → Z → ℝ)
    {a r c M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hK : KernelLe d₂ a K r c)
    (hF : ∀ x y, |F x y| ≤ M * Real.exp (-a * d₁ x y))
    (ht : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) (x : X) (z : Z) :
    |kerMul F K x z| ≤ c * M * Real.exp (-a * d₃ x z) := by
  have hKt : KernelLe (fun z y => d₂ y z) a (kerT K) c r := ⟨hK.2,hK.1⟩
  have h := left_product_pointwise (kerT K) (kerT F)
    (fun z y => d₂ y z) (fun y x => d₁ x y) (fun z x => d₃ x z) ha hM hKt
    (fun y x => hF x y) (fun z y x => by simpa only [add_comm] using ht x y z) z x
  have he : kerMul F K x z = kerMul (kerT K) (kerT F) z x :=
    tsum_congr fun _ => mul_comm _ _
  rw [he]
  exact h

/-- Translate the convolution variable to the relative displacement. -/
theorem edgeConv_as_sum {Y : Type} (β : EdgeCoef) (F : EdgeOf Lattice → Y → ℝ)
    (x : Lattice) (i : Fin 2) (y : Y) :
    kerMul (edgeKer β) F (x,i) y =
      ∑' z : EdgeOf Lattice, F (x + z.1,z.2) y * β z.1 i z.2 := by
  let e : EdgeOf Lattice ≃ EdgeOf Lattice :=
    (Equiv.addLeft x).prodCongr (Equiv.refl (Fin 2))
  rw [kerMul, ← e.tsum_eq]
  apply tsum_congr
  intro z
  change edgeKer β (x,i) (x+z.1,z.2) * F (x+z.1,z.2) y = _
  simp only [edgeKer, add_sub_cancel_left]
  ring

/-- Fine differences pass through a translation-invariant left edge multiplier. -/
theorem edgeConv_diff {Y : Type} (β : EdgeCoef) (F : EdgeOf Lattice → Y → ℝ)
    (hβ : AbsBound (edgeKer β)) (ds : List (Fin 2)) (x : Lattice) (i : Fin 2) (y : Y)
    {M : ℝ} (hF : ∀ e, |F e y| ≤ M) :
    latticeDiff ds (fun z => kerMul (edgeKer β) F (z,i) y) x =
      kerMul (edgeKer β) (fun e y => latticeDiff ds (fun z => F (z,e.2) y) e.1) (x,i) y := by
  have hsum : Summable (fun z : EdgeOf Lattice => |β z.1 i z.2|) := by
    simpa only [edgeKer, sub_zero, Real.norm_eq_abs] using hβ.row ((0 : Lattice),i)
  simp_rw [edgeConv_as_sum]
  rw [latticeDiff_tsum_mul ds (fun x z => F (x+z.1,z.2) y)
    (fun z : EdgeOf Lattice => β z.1 i z.2) hsum (fun x z => hF _)]
  apply tsum_congr
  intro z
  congr 1
  have he : (fun t => F (t+z.1,z.2) y) = fun t => F (z.1+t,z.2) y := by
    funext t; rw [add_comm]
  rw [he]
  simpa only [add_comm z.1 x] using
    PredictionArray.latticeDiff_translate ds (fun t => F (t,z.2) y) x z.1

/-- Fine differences pass through a fixed right multiplier. -/
theorem rightConv_diff {Y Z : Type} (F : EdgeOf Lattice → Y → ℝ) (K : Y → Z → ℝ)
    (hK : AbsBound K) (ds : List (Fin 2)) (x : Lattice) (i : Fin 2) (z : Z)
    {M : ℝ} (hF : ∀ e y, |F e y| ≤ M) :
    latticeDiff ds (fun x => kerMul F K (x,i) z) x =
      kerMul (fun e y => latticeDiff ds (fun x => F (x,e.2) y) e.1) K (x,i) z := by
  simp only [kerMul]
  exact latticeDiff_tsum_mul ds (fun x y => F (x,i) y) (fun y => K y z)
    (by simpa only [Real.norm_eq_abs] using hK.col z) (fun x y => hF _ _) x

end SigmaModel.ObsEdgeMap
