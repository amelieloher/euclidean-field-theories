module

public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! # Difference of Gram kernels in absolute row and column norms (L7073). -/

public section

namespace SigmaModel.WeightLaw

open ObsFold

/-- The absolute norm of each row and column of a Gram difference is bounded by
the difference of the underlying rectangular kernels times their common bounds. -/
theorem gram_difference_bound {X Y : Type} (D D' : X → Y → ℝ)
    {r c s t : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : KernelLe (fun _ _ => 0) 0 D r c)
    (hD' : KernelLe (fun _ _ => 0) 0 D' r c)
    (hDiff : KernelLe (fun _ _ => 0) 0 (fun x y => D x y - D' x y) s t) :
    KernelLe (fun _ _ => 0) 0
      (fun x y => kerMul (kerT D) D x y - kerMul (kerT D') D' x y)
      (t*r+c*s) (s*c+r*t) := by
  let Δ := fun x y => D x y - D' x y
  have hDT : KernelLe (fun _ _ => 0) 0 (kerT D) c r := ⟨hD.2,hD.1⟩
  have hD'T : KernelLe (fun _ _ => 0) 0 (kerT D') c r := ⟨hD'.2,hD'.1⟩
  have hΔT : KernelLe (fun _ _ => 0) 0 (kerT Δ) t s := ⟨hDiff.2,hDiff.1⟩
  have h1 := Bg.KernelProduct.proof Y X Y ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 (kerT Δ) D t s r c
    le_rfl ht hs hr hc (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ => by simp)
    hΔT hD
  have h2 := Bg.KernelProduct.proof Y X Y ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 (kerT D') Δ c r s t
    le_rfl hc hr hs ht (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ => by simp)
    hD'T hDiff
  have h3 := Bg.KernelProduct.proof Y X Y ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 (kerT D) D c r r c
    le_rfl hc hr hr hc (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ => by simp)
    hDT hD
  have h4 := Bg.KernelProduct.proof Y X Y ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 (kerT D') D' c r r c
    le_rfl hc hr hr hc (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ => by simp)
    hD'T hD'
  have he : (fun x y => kerMul (kerT D) D x y - kerMul (kerT D') D' x y) =
      fun x y => kerMul (kerT Δ) D x y + kerMul (kerT D') Δ x y := by
    funext x y
    unfold kerMul
    rw [← ((h3.1 x y).of_norm.tsum_sub (h4.1 x y).of_norm),
      ← ((h1.1 x y).of_norm.tsum_add (h2.1 x y).of_norm)]
    apply tsum_congr
    intro z
    dsimp [Δ,kerT]
    ring
  rw [he]
  exact ObsEnergy.kernel_add h1.2 h2.2

/-- Common componentwise kernel bounds can be combined for the two row kinds of a step. -/
theorem tagged_kernel_bound {X Y : Type} (D : Fin 2 × X → Y → ℝ) {r c R C : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h0 : KernelLe (fun _ _ => 0) 0 (fun x y => D (0,x) y) r c)
    (h1 : KernelLe (fun _ _ => 0) 0 (fun x y => D (1,x) y) R C) :
    KernelLe (fun _ _ => 0) 0 D (r+R) (c+C) := by
  constructor
  · rintro ⟨i,x⟩
    fin_cases i
    · exact ⟨(h0.1 x).1, (h0.1 x).2.trans (le_add_of_nonneg_right hR)⟩
    · exact ⟨(h1.1 x).1, (h1.1 x).2.trans (le_add_of_nonneg_left hr)⟩
  · intro y
    let f (p : Fin 2 × X) := Real.exp (0*0) * ‖D p y‖
    have h0' : Summable (fun x => f (0,x)) := (h0.2 y).1
    have h1' : Summable (fun x => f (1,x)) := (h1.2 y).1
    have hf : Summable f := (summable_prod_of_nonneg (fun _ => by dsimp [f]; positivity)).mpr
      ⟨fun i => by fin_cases i; exact h0'; exact h1', Summable.of_finite⟩
    refine ⟨hf, ?_⟩
    change (∑' p, f p) ≤ c+C
    rw [hf.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    exact add_le_add (h0.2 y).2 (h1.2 y).2

/-- The gradient and modified gradient form the two kinds of precision rows. -/
theorem row_kernel_bound {G : Type} [AddCommGroup G] (g : Fin 2 → G) (c₀ : ℝ)
    (E : EdgeOf G → EdgeOf G → ℝ) {R C B : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hg : KernelLe (fun _ _ => 0) 0 (gradKer g) R C)
    (hE : KernelLe (fun _ _ => 0) 0 E B B) :
    KernelLe (fun _ _ => 0) 0 (rowKer g c₀ E)
      (√c₀ * R + B * R) (√c₀ * C + B * C) := by
  apply tagged_kernel_bound (rowKer g c₀ E) (by positivity) (by positivity)
  · simpa only [rowKer, ite_true] using
      ObsEnergy.kernel_scale (Real.sqrt_nonneg c₀) hg
  · have h := Bg.KernelProduct.proof (EdgeOf G) (EdgeOf G) G ℝ
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 E (gradKer g) B B R C
      le_rfl hB hB hR hC (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ _ _ => by simp) hE hg
    simpa only [rowKer, show (1 : Fin 2) ≠ 0 by decide, ite_false, kerMul] using h.2

/-- Differences of precision rows use only the changed roots. -/
theorem row_kernel_difference {G : Type} [AddCommGroup G] (g : Fin 2 → G)
    (c₀ : ℝ) (E E' : EdgeOf G → EdgeOf G → ℝ) {R C B t : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hg : KernelLe (fun _ _ => 0) 0 (gradKer g) R C)
    (hE : KernelLe (fun _ _ => 0) 0 E B B)
    (hE' : KernelLe (fun _ _ => 0) 0 E' B B)
    (hNear : KernelLe (fun _ _ => 0) 0 (fun x y => E x y - E' x y) t t) :
    KernelLe (fun _ _ => 0) 0 (fun h x => rowKer g c₀ E h x - rowKer g c₀ E' h x)
      (t*R) (t*C) := by
  let Δ := fun x y => E x y - E' x y
  have hprod (F : EdgeOf G → EdgeOf G → ℝ) (b : ℝ) (hb : 0 ≤ b)
      (hF : KernelLe (fun _ _ => 0) 0 F b b) :=
    Bg.KernelProduct.proof (EdgeOf G) (EdgeOf G) G ℝ
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 F (gradKer g) b b R C
      le_rfl hb hb hR hC (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ _ _ => by simp) hF hg
  have h0 : KernelLe (fun _ _ => 0) 0
      (fun h : EdgeOf G => fun x : G => rowKer g c₀ E (0,h) x - rowKer g c₀ E' (0,h) x)
      0 0 := by
    simp [KernelLe, Bg.KernelBound, rowKer]
  have he : (fun h : EdgeOf G => fun x : G =>
      rowKer g c₀ E (1,h) x - rowKer g c₀ E' (1,h) x) = kerMul Δ (gradKer g) := by
    funext h x
    simp only [rowKer, show (1 : Fin 2) ≠ 0 by decide, ite_false, kerMul]
    rw [← ((hprod E B hB hE).1 h x).of_norm.tsum_sub
      ((hprod E' B hB hE').1 h x).of_norm]
    apply tsum_congr
    intro z
    dsimp [Δ]
    ring
  have h1 : KernelLe (fun _ _ => 0) 0
      (fun h : EdgeOf G => fun x : G => rowKer g c₀ E (1,h) x - rowKer g c₀ E' (1,h) x)
      (t*R) (t*C) := he.symm ▸ (hprod Δ t ht hNear).2
  simpa only [zero_add] using tagged_kernel_bound
    (fun h x => rowKer g c₀ E h x - rowKer g c₀ E' h x) le_rfl (mul_nonneg ht hR) h0 h1

end SigmaModel.WeightLaw

