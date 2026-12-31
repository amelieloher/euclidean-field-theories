module

public import KPZ.Proofs.Sec10.Boxes.Pieces
import KPZ.Proofs.Sec09a.SampledInterval.Height
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import KPZ.Proofs.Common.GaussianKernels

/-! Convexity reduces absolute heights on a box to values on the enlarged
integer grid, as in (10.3). -/

open Set

namespace KPZ.Boxes

/-- Function coordinates for the four coordinates of a pair of plane points. -/
@[expose] public def pointPair : (Fin 2 ⊕ Fin 2 → ℝ) →ₗ[ℝ] Plane × Plane where
  toFun w := (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The nonnegative quadratic added to the height in the lattice argument. -/
@[expose] public noncomputable def endpointQuadratic (w : Fin 2 ⊕ Fin 2 → ℝ) : ℝ :=
  (∑ i, (w i)^2) / 2

/-- Adding the usual quadratic to the height gives a convex function of four
real coordinates. The Gaussian heat factor has a concave logarithm. -/
public theorem convex_height_coordinates {F : Plane × Plane → ℝ} {t : ℝ} (ht : 0 < t)
    (hF : ConvexOn ℝ univ fun z => F z + Real.log (heatKernel t (z.2-z.1)) +
      (‖z.1‖^2 + ‖z.2‖^2)/2) (m : ℝ) :
    ConvexOn ℝ univ fun w => (F (pointPair w) - m) + endpointQuadratic w := by
  let L : Plane × Plane →ₗ[ℝ] Plane := LinearMap.snd ℝ Plane Plane - LinearMap.fst ℝ Plane Plane
  have hn : ConvexOn ℝ (univ : Set Plane) (fun x => ‖x‖^2) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    have hh := (convexOn_univ_norm (E := Plane)).2 hx hy ha hb hab
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      ((convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)
  have hn' := hn.comp_linearMap L
  simp only [preimage_univ, Function.comp_def] at hn'
  have hc := (hn'.smul (show 0 ≤ (2*t)⁻¹ from by positivity)).add_const (Real.log (2*Real.pi*t) - m)
  have h := (hF.add hc).comp_linearMap pointPair
  simp only [preimage_univ, Function.comp_def] at h
  convert h using 1
  funext w
  simp only [Pi.add_apply, smul_eq_mul]
  rw [KPZ.log_heatKernel ht]
  have hq : endpointQuadratic w = (‖(pointPair w).1‖^2 + ‖(pointPair w).2‖^2)/2 := by
    rw [endpointQuadratic, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hq]
  change _ = _ + ((2*t)⁻¹ * ‖(pointPair w).2 - (pointPair w).1‖^2 + _)
  ring

private theorem centered_convex {g : (Fin 2 ⊕ Fin 2 → ℝ) → ℝ}
    (hg : ConvexOn ℝ univ fun w => g w + endpointQuadratic w) (c : Fin 2 ⊕ Fin 2 → ℝ) :
    ConvexOn ℝ univ fun w => g w + endpointQuadratic (w - c) := by
  have hc : ConvexOn ℝ univ (fun w : Fin 2 ⊕ Fin 2 → ℝ => -(∑ i, w i * c i)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    exact (by ring : -(a * (∑ i, x i * c i) + b * (∑ i, y i * c i)) =
      a * -(∑ i, x i * c i) + b * -(∑ i, y i * c i)).le
  have h := (hg.add hc).add_const (endpointQuadratic c)
  convert h using 1
  funext w
  dsimp only [Pi.add_apply, endpointQuadratic]
  simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ]
  rw [show (∑ i, 2 * w i * c i) = 2 * ∑ i, w i * c i by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring]
  ring

/-- The same quadratic correction works after translating the height. -/
public theorem convex_translate_coordinates {g : (Fin 2 ⊕ Fin 2 → ℝ) → ℝ}
    (hg : ConvexOn ℝ univ fun w => g w + endpointQuadratic w) (c : Fin 2 ⊕ Fin 2 → ℝ) :
    ConvexOn ℝ univ fun w => g (w + c) + endpointQuadratic w := by
  let f : (Fin 2 ⊕ Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
    { toFun := fun w => w + c
      linear := LinearMap.id
      map_vadd' := fun p v => by
        change (v+p)+c = v+(p+c)
        exact add_assoc .. }
  have hf (w : Fin 2 ⊕ Fin 2 → ℝ) : f w = w+c := rfl
  have h := (centered_convex hg c).comp_affineMap f
  simpa only [preimage_univ, Function.comp_def, hf, add_sub_cancel_right] using h

/-- An absolute bound on the enlarged integer grid controls the absolute
height on the box. Coordinate bounds for the box are `1 ≤ wᵢ ≤ n-2`. -/
public theorem lattice_bound {g : (Fin 2 ⊕ Fin 2 → ℝ) → ℝ}
    (hg : ConvexOn ℝ univ fun w => g w + endpointQuadratic w)
    {n : ℕ} (w : Fin 2 ⊕ Fin 2 → ℝ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ (n : ℝ)-2)
    {M : ℝ} (hM : 0 ≤ M)
    (hgrid : ∀ u : (Fin 2 ⊕ Fin 2 → Fin n), |g (fun i => (u i).val)| ≤ M) :
    |g w| ≤ 3*M+4 := by
  let c : Fin 2 ⊕ Fin 2 → ℝ := fun i => ⌊w i⌋₊
  let H := fun z => g z + endpointQuadratic (z-c)
  have hH := centered_convex hg c
  have hcn (i : Fin 2 ⊕ Fin 2) : 1 ≤ ⌊w i⌋₊ := by
    exact (Nat.le_floor_iff (by linarith only [(hw i).1])).2 (by simpa using (hw i).1)
  have hc₁ (i : Fin 2 ⊕ Fin 2) : c i ≤ w i :=
    Nat.floor_le (by linarith only [(hw i).1])
  have hc₂ (i : Fin 2 ⊕ Fin 2) : w i < c i + 1 := Nat.lt_floor_add_one _
  have hi (i : Fin 2 ⊕ Fin 2) : ⌊w i⌋₊ + 1 < n := by
    have hh := (hc₁ i).trans (hw i).2
    exact_mod_cast (show (⌊w i⌋₊ : ℝ) + 1 < n by change c i + 1 < n; linarith only [hh])
  let lo (i : Fin 2 ⊕ Fin 2) := c i - 1
  let up (i : Fin 2 ⊕ Fin 2) := c i + 1
  let V := univ.pi (fun i => ({lo i, up i} : Set ℝ))
  have hvert (z : Fin 2 ⊕ Fin 2 → ℝ) (hz : z ∈ V) : z ∈ {z ∈ univ | H z ≤ M+2} := by
    have hzi (i) : z i ∈ ({lo i, up i} : Set ℝ) := hz i (mem_univ _)
    let u : Fin 2 ⊕ Fin 2 → Fin n := fun i =>
      ⟨if z i = lo i then ⌊w i⌋₊-1 else ⌊w i⌋₊+1, by split_ifs <;> have := hi i <;> omega⟩
    have hzu : (fun i => ((u i).val : ℝ)) = z := by
      funext i
      have hh := hzi i
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      rcases hh with hh | hh
      · simp [u, hh, lo, c, Nat.cast_sub (hcn i)]
      · have hne : up i ≠ lo i := by dsimp [up, lo]; linarith
        simp [u, hh, hne, up, c]
    have hq : endpointQuadratic (z-c) = 2 := by
      unfold endpointQuadratic
      have hh (i : Fin 2 ⊕ Fin 2) : ((z-c) i)^2 = 1 := by
        have h := hzi i
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with h | h <;> rw [Pi.sub_apply, h] <;> dsimp only [lo, up] <;> ring
      simp_rw [hh]
      norm_num
    refine ⟨mem_univ _, ?_⟩
    change g z + endpointQuadratic (z-c) ≤ _
    rw [hq]
    exact add_le_add ((le_abs_self _).trans (hzu ▸ hgrid u)) le_rfl
  have hU (z : Fin 2 ⊕ Fin 2 → ℝ) (hz : ∀ i, lo i ≤ z i ∧ z i ≤ up i) : H z ≤ M+2 := by
    have hmem : z ∈ convexHull ℝ V := by
      apply mem_convexHull_pi
      intro i _
      rw [convexHull_pair, segment_eq_Icc (by dsimp [lo, up]; linarith)]
      exact hz i
    exact (convexHull_min hvert (hH.convex_le (M+2)) hmem).2
  have hu₁ := hU w (fun i => ⟨by have := hc₁ i; dsimp [lo]; linarith,
    by have := hc₂ i; exact this.le⟩)
  let w' := (2 : ℝ) • c - w
  have hu₂ := hU w' (fun i => by
    simp only [lo, up, w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith only [hc₂ i, hc₁ i])
  have hmid := hH.2 (mem_univ w) (mem_univ w') (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  have hcent : (1/2 : ℝ) • w + (1/2 : ℝ) • w' = c := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, w']
    ring
  rw [hcent] at hmid
  have hgridc : |g c| ≤ M := hgrid (fun i => ⟨⌊w i⌋₊, by have := hi i; omega⟩)
  have hhc : H c = g c := by simp [H, endpointQuadratic]
  have hnon : 0 ≤ endpointQuadratic (w-c) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  change H c ≤ (1/2 : ℝ) * H w + (1/2 : ℝ) * H w' at hmid
  rw [hhc] at hmid
  change g w + endpointQuadratic (w-c) ≤ _ at hu₁
  have hq : endpointQuadratic (w-c) ≤ 2 := by
    have hh (i : Fin 2 ⊕ Fin 2) : ((w-c) i)^2 ≤ (1 : ℝ) := by
      change (w i - c i)^2 ≤ _
      nlinarith only [hc₂ i, hc₁ i, mul_nonneg (sub_nonneg.mpr (hc₁ i)) (show 0 ≤ 1 - (w i-c i) by linarith only [hc₂ i])]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
    simp only [endpointQuadratic, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.sub_apply]
    norm_num at hs
    linarith only [hs]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hgridc).1, hmid, hu₂, show H w = _ from rfl, hq],
    by linarith only [hu₁, hnon, hM]⟩

end KPZ.Boxes
