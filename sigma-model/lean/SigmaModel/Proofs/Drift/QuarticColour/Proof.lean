module

public import SigmaModel.Statements.Drift.ColourVariance
import SigmaModel.Proofs.Drift.QuarticColour.Crossings
import SigmaModel.Proofs.Drift.QuarticColour.GreenTrace
import SigmaModel.Proofs.Bg.Lattice.Green.TorusGreen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# `DriftQuarticColour`

The Wick crossings and their circle subtraction at L2548–L2563.
-/

public section

open Finset Matrix MeasureTheory
open SigmaModel.Bg
open scoped Kronecker Matrix

namespace SigmaModel.DriftQuarticColour

noncomputable section

private noncomputable def colour {d : ℕ} (u : ℝ) (a b : Fin d) : ℝ :=
  if a = b then u else 0

private theorem colour_square_sum {d : ℕ} (u : ℝ) (a : Fin d) :
    (∑ b, colour u a b ^ 2) = u ^ 2 := by
  simp [colour, ite_pow]

private theorem colour_aligned (d : ℕ) (u v : ℝ) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c, ∑ e, colour u a c ^ 2 * colour v b e ^ 2) =
      (d : ℝ) ^ 2 * (u ^ 2 * v ^ 2) := by
  have h (a b : Fin d) :
      (∑ c, ∑ e, colour u a c ^ 2 * colour v b e ^ 2) = u ^ 2 * v ^ 2 := by
    simp_rw [← mul_sum, colour_square_sum]
    rw [← sum_mul, colour_square_sum]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem colour_dot {d : ℕ} (u v : ℝ) (a b : Fin d) :
    (∑ c, colour u a c * colour v b c) = if b = a then u * v else 0 := by
  simp [colour, ite_mul, mul_ite, eq_comm]

private theorem colour_mixed (d : ℕ) (u v r t : ℝ) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c, ∑ e,
      colour u a c * colour v a e * colour r b c * colour t b e) =
      d * (u * v * r * t) := by
  have h (a b : Fin d) :
      (∑ c, ∑ e, colour u a c * colour v a e * colour r b c * colour t b e) =
        if b = a then u * v * r * t else 0 := by
    calc
      _ = (∑ c, colour u a c * colour r b c) * (∑ e, colour v a e * colour t b e) := by
        rw [sum_mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [colour_dot, colour_dot]
        split <;> ring
  simp only [h, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem sum_scale {ι : Type*} [Fintype ι] (r : ℝ) (f : ι → ℝ) :
    (∑ i, r * f i) = r * ∑ i, f i := by rw [mul_sum]

private theorem colour_crossings (d : ℕ) (u v r t : ℝ) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c, ∑ e,
        (4 * colour u a c ^ 2 * colour t b e ^ 2 + 4 * colour v a e ^ 2 * colour r b c ^ 2 +
          16 * (colour u a c * colour v a e * colour r b c * colour t b e))) =
      4 * (d : ℝ) ^ 2 * (u ^ 2 * t ^ 2 + v ^ 2 * r ^ 2) + 16 * d * (u * v * r * t) := by
  have h (a b c e : Fin d) :
      4 * colour u a c ^ 2 * colour t b e ^ 2 + 4 * colour v a e ^ 2 * colour r b c ^ 2 =
        4 * (colour u a c ^ 2 * colour t b e ^ 2) +
          4 * (colour v a e ^ 2 * colour r b c ^ 2) := by ring
  have hSwap (a b : Fin d) :
      (∑ c, ∑ e, colour v a e ^ 2 * colour r b c ^ 2) =
        ∑ c, ∑ e, colour v a c ^ 2 * colour r b e ^ 2 := sum_comm
  simp only [h, sum_add_distrib, sum_scale 4, sum_scale 16, hSwap, colour_aligned, colour_mixed]
  ring

private theorem integrate_product_of_sums
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (g : κ → Ω → ℝ)
    (h : ∀ i j, Integrable (fun u => f i u * g j u) μ) :
    Integrable (fun u => (∑ i, f i u) * (∑ j, g j u)) μ ∧
      (∫ u, (∑ i, f i u) * (∑ j, g j u) ∂μ) =
        ∑ i, ∑ j, ∫ u, f i u * g j u ∂μ := by
  have hsum (i : ι) : Integrable (fun u => ∑ j, f i u * g j u) μ :=
    integrable_finsetSum _ fun j _ => h i j
  simp_rw [sum_mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ => hsum i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

variable {d s : ℕ} [NeZero s]

private theorem microscopic_psd (hs : 3 ≤ s) : (driftMicroscopicCov d s).PosSemidef := by
  let G : Matrix (Site s s) (Site s s) ℝ := fun x y => torusGreen (y - x)
  have hG : G.PosSemidef := (TorusGreen.proof s s hs hs).2.2.2.1
  have he : driftMicroscopicCov d s = G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext ⟨x, a⟩ ⟨y, b⟩
    change (if a = b then torusGreen (y - x) else 0) =
      torusGreen (y - x) * (1 : Matrix (Fin d) (Fin d) ℝ) a b
    rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [he]
  exact hG.kronecker Matrix.PosSemidef.one

private def wickAt (x y : Site s s) (a b : Fin d) (u : Site s s × Fin d → ℝ) : ℝ :=
  wickMonomial (driftMicroscopicCov d s)
    (![ (x, a), (x, a), (y, b), (y, b)] : Fin 4 → _) univ u

private def wickBlock (x y : Site s s) (u : Site s s × Fin d → ℝ) : ℝ :=
  ∑ p : Fin d × Fin d, wickAt x y p.1 p.2 u

private theorem block_pair (hs : 3 ≤ s) (x y z w : Site s s) :
    let μ := driftMicroscopicGaussian d s
    let g₁ := torusGreen (z - x)
    let g₂ := torusGreen (w - x)
    let g₃ := torusGreen (z - y)
    let g₄ := torusGreen (w - y)
    Integrable (fun u => wickBlock x y u * wickBlock z w u) μ ∧
      (∫ u, wickBlock x y u * wickBlock z w u ∂μ) =
        4 * (d : ℝ) ^ 2 * (g₁ ^ 2 * g₄ ^ 2 + g₂ ^ 2 * g₃ ^ 2) +
          16 * d * (g₁ * g₂ * g₃ * g₄) := by
  dsimp only
  let g₁ := torusGreen (z - x)
  let g₂ := torusGreen (w - x)
  let g₃ := torusGreen (z - y)
  let g₄ := torusGreen (w - y)
  have hp (a b c e : Fin d) :
      Integrable (fun u => wickAt x y a b u * wickAt z w c e u) (driftMicroscopicGaussian d s) ∧
      (∫ u, wickAt x y a b u * wickAt z w c e u ∂driftMicroscopicGaussian d s) =
        4 * colour g₁ a c ^ 2 * colour g₄ b e ^ 2 + 4 * colour g₂ a e ^ 2 * colour g₃ b c ^ 2 +
          16 * (colour g₁ a c * colour g₂ a e * colour g₃ b c * colour g₄ b e) :=
    quartic_pair (driftMicroscopicCov d s) (microscopic_psd (d := d) hs)
      (x, a) (y, b) (z, c) (w, e)
  obtain ⟨hi, he⟩ := integrate_product_of_sums (driftMicroscopicGaussian d s)
    (fun p : Fin d × Fin d => wickAt x y p.1 p.2)
    (fun q : Fin d × Fin d => wickAt z w q.1 q.2)
    (fun p q => (hp p.1 p.2 q.1 q.2).1)
  refine ⟨hi, he.trans ?_⟩
  calc
    _ = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        (4 * colour g₁ p.1 q.1 ^ 2 * colour g₄ p.2 q.2 ^ 2 +
          4 * colour g₂ p.1 q.2 ^ 2 * colour g₃ p.2 q.1 ^ 2 +
          16 * (colour g₁ p.1 q.1 * colour g₂ p.1 q.2 * colour g₃ p.2 q.1 * colour g₄ p.2 q.2)) :=
      sum_congr rfl fun p _ => sum_congr rfl fun q _ => (hp p.1 p.2 q.1 q.2).2
    _ = _ := by
      simpa only [Fintype.sum_prod_type] using colour_crossings d g₁ g₂ g₃ g₄

private def delta (s : ℕ) [NeZero s] : Matrix (Site s s) (Site s s) ℝ :=
  (siteGradient s s)ᵀ * siteGradient s s

private theorem delta_symm : (delta s).IsSymm := by simp [Matrix.IsSymm, delta, transpose_mul]

private def directSum (s : ℕ) [NeZero s] : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ w, delta s x y * delta s z w *
    (torusGreen (z - x) ^ 2 * torusGreen (w - y) ^ 2)

private def mixedSum (s : ℕ) [NeZero s] : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ w, delta s x y * delta s z w *
    (torusGreen (z - x) * torusGreen (w - x) * torusGreen (z - y) * torusGreen (w - y))

private theorem exchange_sites :
    (∑ x, ∑ y, ∑ z, ∑ w, delta s x y * delta s z w *
      (torusGreen (w - x) ^ 2 * torusGreen (z - y) ^ 2)) = directSum s := by
  unfold directSum
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_comm.trans ?_
  refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
  rw [delta_symm.apply z w]

private theorem sum_site_product (f : Site s s × Site s s → ℝ) :
    (∑ p, f p) = ∑ x, ∑ y, f (x, y) := Fintype.sum_prod_type f

private theorem sum_site_pair (hs : 3 ≤ s) :
    (∫ u, (∑ p : Site s s × Site s s, delta s p.1 p.2 * wickBlock p.1 p.2 u) *
      (∑ p : Site s s × Site s s, delta s p.1 p.2 * wickBlock p.1 p.2 u)
      ∂driftMicroscopicGaussian d s) =
      8 * (d : ℝ) ^ 2 * directSum s + 16 * d * mixedSum s := by
  let f (p : Site s s × Site s s) (u : Site s s × Fin d → ℝ) :=
    delta s p.1 p.2 * wickBlock p.1 p.2 u
  have hprod (p q : Site s s × Site s s) (u : Site s s × Fin d → ℝ) :
      f p u * f q u =
        (delta s p.1 p.2 * delta s q.1 q.2) * (wickBlock p.1 p.2 u * wickBlock q.1 q.2 u) := by
    dsimp only [f]
    ring
  have hi (p q : Site s s × Site s s) :
      Integrable (fun u => f p u * f q u) (driftMicroscopicGaussian d s) := by
    simp_rw [hprod]
    exact (block_pair (d := d) hs p.1 p.2 q.1 q.2).1.const_mul _
  change (∫ u, (∑ p, f p u) * (∑ p, f p u) ∂_) = _
  rw [(integrate_product_of_sums _ f f hi).2]
  have hsite (x y z w : Site s s) := (block_pair (d := d) hs x y z w).2
  simp only [hprod, integral_const_mul, hsite, sum_site_product]
  have hsplit (A B u v r t : ℝ) :
      A * B * (4 * (d : ℝ) ^ 2 * (u ^ 2 * t ^ 2 + v ^ 2 * r ^ 2) +
        16 * d * (u * v * r * t)) =
      (4 * (d : ℝ) ^ 2) * (A * B * (u ^ 2 * t ^ 2)) +
        (4 * (d : ℝ) ^ 2) * (A * B * (v ^ 2 * r ^ 2)) +
        (16 * d) * (A * B * (u * v * r * t)) := by ring
  simp only [hsplit, sum_add_distrib, sum_scale (4 * (d : ℝ) ^ 2), sum_scale (16 * (d : ℝ)),
    exchange_sites]
  change (4 * (d : ℝ) ^ 2) * directSum s + (4 * (d : ℝ) ^ 2) * directSum s +
    (16 * d) * mixedSum s = _
  ring

private theorem fourth_variance (hs : 3 ≤ s) :
    driftMicroFourthVariance d s =
      ((d : ℝ) ^ 2 / 16) * directSum s + (d / 8 : ℝ) * mixedSum s := by
  let Q (u : Site s s × Fin d → ℝ) :=
    ∑ p : Site s s × Site s s, delta s p.1 p.2 * wickBlock p.1 p.2 u
  have h (u : Site s s × Fin d → ℝ) :
      driftMicroChaos₄ u ^ 2 = (1 / 64 : ℝ) * (Q u * Q u) := by
    have he : driftMicroChaos₄ u = (-1 / 8 : ℝ) * Q u := by
      simp only [driftMicroChaos₄, Q, Fintype.sum_prod_type, delta, wickBlock, wickAt]
    rw [he]
    ring
  simp_rw [driftMicroFourthVariance, h, integral_const_mul]
  have hQ : (∫ u, Q u * Q u ∂driftMicroscopicGaussian d s) =
      8 * (d : ℝ) ^ 2 * directSum s + 16 * d * mixedSum s := sum_site_pair hs
  rw [hQ]
  ring

end

end SigmaModel.DriftQuarticColour

namespace SigmaModel

theorem DriftQuarticColour.proof : DriftQuarticColour.Stmt := by
  intro d s _ _ hs
  dsimp only
  rw [DriftQuarticColour.fourth_variance hs, DriftQuarticColour.fourth_variance hs]
  have hcircle :
      ((d : ℝ) ^ 2 / 16) * DriftQuarticColour.directSum s +
          (d / 8 : ℝ) * DriftQuarticColour.mixedSum s -
        d * (((1 : ℝ) ^ 2 / 16) * DriftQuarticColour.directSum s +
          (1 / 8 : ℝ) * DriftQuarticColour.mixedSum s) =
        ((d : ℝ) * (d - 1) / 16) * DriftQuarticColour.directSum s := by ring
  push_cast
  rw [hcircle, DriftQuarticColour.directSum,
    DriftQuarticColour.green_trace hs (DriftQuarticColour.delta s) rfl]
  ring

end SigmaModel
