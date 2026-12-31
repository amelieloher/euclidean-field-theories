module

public import SigmaModel.Proofs.Spin.Contraction.GoodSource
public import SigmaModel.Proofs.Spin.Contraction.GoodVelocityBounds
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds

/-!
# The two good-event derivatives

L3460–L3468. The tensor derivative is controlled by the full seminorm
and the rotation loss. For the scalar projection the rotation cancels,
with the moving-pole correction bounded by the pole chord and noise.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped Topology

/-- Pointwise estimates before taking the conditional moments. -/
theorem good_derivative_pair {S : Finset Lattice} {n l : ℕ} {b J : ℝ}
    (hn : 2 ≤ n) (hb : 1 < b) (o : S) (q : Config S n) (hq : spinGood b 1 q)
    (e : Sph n) (f F : (S → Amb n) → Tensor n l)
    (hf : SpinTestNear b f) (heq : SpinEquivariant f)
    (hExt : ∀ q : Config S n, F =ᶠ[𝓝 (ambientConfig q)]
      fun z => spinChordCutoff (descendingCutoff 1 2) b z • f z)
    (v : S → Amb n) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    {M C D₀ g : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hD₀ : 0 ≤ D₀) (hg : 0 ≤ g)
    (hTan : ∀ y, inner ℝ (q y : Amb n) (v y - R (q y)) = 0)
    (hv : ∀ y, ‖v y - R (q y)‖ ≤ M * (spinNoise b * euclNorm (y.1 - o.1) ^ 2))
    (hA : ‖R‖ ≤ D₀ * g) (hvo : ‖v o‖ ≤ D₀ * g)
    (hH : ∀ e q : Sph n, ‖harmonic l (e : Amb n) - harmonic l q‖ ≤ C * ‖(e : Amb n) - q‖)
    (hHd : ∀ e : Sph n, ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ C)
    (hN : spinSemi o b J 6 f ≠ ⊤) (hN₁ : spinSemi o b J 10 (spinParallel o f) ≠ ⊤)
    (hvalue : ‖f (ambientConfig q)‖ ≤ C * (spinSemi o b J 6 f).toReal *
      (spinSize o b J q).toReal ^ 7) :
    let N := (spinSemi o b J 6 f).toReal
    let N₁ := (spinSemi o b J 10 (spinParallel o f)).toReal
    let a := (spinSize o b J q).toReal
    let c := ‖(q o : Amb n) - e‖
    let K := ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * D₀ * C
    let d := fderiv ℝ F (ambientConfig q) v
    ‖d‖ ≤ M * N * a ^ 6 + K * g * N * a ^ 7 ∧
    |inner ℝ d (harmonic l (e : Amb n))| ≤
      M * N₁ * a ^ 10 + (M * N * a ^ 6 + K * g * N * a ^ 7) * (C * c) +
        C * N * a ^ 7 * (C * (D₀ * g)) := by
  intro N N₁ a c K d
  have hgood : spinGood b 3 q := by
    intro e he
    have H := hq e he
    have h₀ : 0 ≤ spinNoise b * Real.log b ^ 2 := by unfold spinNoise; positivity
    exact H.trans (by nlinarith only [h₀])
  obtain ⟨U, hU, hF, hmem⟩ := hf
  have hf : SpinTestNear b f := ⟨U, hU, hF, hmem⟩
  have hd := (hF.contDiffAt (hU.mem_nhds (hmem q hgood))).differentiableAt (by simp)
  have hP : SpinTestNear b (spinParallel o f) := spinParallel_near hn o f hf
  obtain ⟨W, hW, hPW, hmemW⟩ := hP
  have hdP := (hPW.contDiffAt (hW.mem_nhds (hmemW q hgood))).differentiableAt (by simp)
  obtain ⟨_, hDF, _⟩ := source_good_first_order hb hn o q hq f F hf hExt
  have hD := tensor_good_velocity_le o hM q hgood f hd heq.2 hN v R hR hTan hv
  have hparallel := longitudinal_good_velocity_le hn o hM q hgood f hdP heq.2 hN₁ v R hR hTan hv
  change ‖d‖ ≤ _ ∧ _
  have hrot : ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * ‖R‖ *
      ‖f (ambientConfig q)‖ ≤ K * g * N * a ^ 7 := by
    dsimp only [K]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hvalue
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hder : ‖d‖ ≤ M * N * a ^ 6 + K * g * N * a ^ 7 := by
    dsimp only [d]
    rw [hDF]
    exact hD.trans (add_le_add le_rfl hrot)
  refine ⟨hder, ?_⟩
  have hprod := longitudinal_product_bound hn o q e f hd v
  have hch := hH e (q o)
  have hch' : ‖harmonic l (e : Amb n) - harmonic l (q o : Amb n)‖ ≤ C * c := by
    dsimp only [c]
    rw [norm_sub_rev (q o : Amb n) (e : Amb n)]
    exact hch
  have hdharm : ‖fderiv ℝ (harmonic l) (q o : Amb n) (v o)‖ ≤ C * (D₀ * g) :=
    ((fderiv ℝ (harmonic l) (q o : Amb n)).le_opNorm (v o)).trans
      (mul_le_mul (hHd (q o)) hvo (norm_nonneg _) hC)
  dsimp only [d] at hder ⊢
  rw [hDF] at hder ⊢
  refine hprod.trans (add_le_add
    (add_le_add ?_ (mul_le_mul hder hch' (norm_nonneg _) (by positivity)))
    (mul_le_mul hvalue hdharm (norm_nonneg _) (by positivity)))
  rwa [Real.norm_eq_abs] at hparallel

end SigmaModel.SpinContraction
