module

public import SigmaModel.Statements.Bg.Forms.Mixed
public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith

/-!
# Graph identities for ScreenInterior

The residual and its localized energy in L6010–L6022.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenInterior

open Bg FormCalc

noncomputable section

section Projection

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The quadratic projection identity for the residual pair. -/
theorem residual_identity (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (u : E) (P : WithLp 2 (E × F)) (hP : P ∈ G) :
    ⟪u, P.fst⟫_ℝ = ⟪(minPair G u).fst, P.fst⟫_ℝ + ⟪(minPair G u).snd, P.snd⟫_ℝ := by
  have h := G.starProjection_inner_eq_zero (WithLp.toLp 2 (u, 0)) P hP
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply, inner_zero_left, add_zero,
    WithLp.prod_inner_apply] at h
  exact h

/-- Pairing a source against a graph element uses the projected source. -/
theorem residual_pair_bound (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (u : E) (P : WithLp 2 (E × F)) (hP : P ∈ G) :
    |⟪u, P.fst⟫_ℝ| ≤ ‖minPair G u‖ * ‖P‖ := by
  have h := residual_identity G u P hP
  change ⟪u, P.fst⟫_ℝ = ⟪minPair G u, P⟫_ℝ at h
  rw [h, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

/-- The projection of a source onto the derivative graph is a contraction. -/
theorem residual_norm_le (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (u : E) : ‖minPair G u‖ ≤ ‖u‖ := by
  simpa only [minPair, WithLp.norm_toLp_fst] using
    G.norm_starProjection_apply_le (WithLp.toLp 2 (u, 0))

end Projection

section FormGraph

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

/-- The codifferential of the derivative-graph residual is the codifferential of its source. -/
theorem residual_adj (w : ι → ℝ) (u : FormSp ℝ ν 1) (f : FormSp ℝ ν 0)
    (hf : GraphAdjoint (extGraph ℝ ν w 0) u f) :
    GraphAdjoint (extGraph ℝ ν w 0) (minPair (extGraph ℝ ν w 1) u).fst f := by
  intro P hP
  have hc := (ExtGraphComplex.proof ℝ ι n 0 ν w).1 P.fst P.snd hP
  have he := residual_identity (extGraph ℝ ν w 1) u (WithLp.toLp 2 (P.snd, 0)) hc
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, add_zero, ← hf P hP] using he

end FormGraph

private theorem graph_unique {ι : Type} [Fintype ι] {n : ℕ} {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    {V : FormSp ℝ (expLaw U) 1} {P Q : PairSp ℝ (expLaw U) 0}
    (hP : WithLp.toLp 2 (V, P) ∈ hodgeGraph ℝ (expLaw U) w 0)
    (hQ : WithLp.toLp 2 (V, Q) ∈ hodgeGraph ℝ (expLaw U) w 0) : P = Q := by
  have hz : WithLp.toLp 2 (0, P - Q) ∈ hodgeGraph ℝ (expLaw U) w 0 := by
    have hm := (hodgeGraph ℝ (expLaw U) w 0).sub_mem hP hQ
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] at hm
    exact hm
  have hf : (P - Q).fst = 0 := by
    apply Dense.eq_zero_of_inner_left ℝ (ExtGraphClosed.proof ℝ ι n 0 U hU w).2.1
    rintro x ⟨y, hxy⟩
    simpa using (hz.1 (WithLp.toLp 2 (x, y)) hxy)
  have hd : (P - Q).snd = 0 := (ExtGraphClosed.proof ℝ ι n 1 U hU w).1 _ hz.2
  exact sub_eq_zero.mp (WithLp.ofLp_injective 2 (Prod.ext hf hd))

/-- The graph norm of the cutoff equals a pairing with the squared cutoff plus the IMS error. -/
theorem localized_identity (hlocal : LocalisationPair.Stmt)
    {ι : Type} [Fintype ι] {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (c : ι → ι → ℝ)
    (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (d : ℝ)
    (hc : ∀ x y, c x y = c y x)
    (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (hKconst : ∀ u v, K u = K v)
    (hd : d ≠ 0) (χ : ι → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => pairPotential β c g u + K u))
    (u : FormSp ℝ (expLaw (fun u => pairPotential β c g u + K u)) 1) :
    let ν := expLaw (fun u => pairPotential β c g u + K u)
    let w : ι → ℝ := fun _ => d
    let G := extGraph ℝ ν w 1
    let P := minPair G u
    ∀ (f : FormSp ℝ ν 0) (df : FormSp ℝ ν 1)
      (V₁ V₂ : FormSp ℝ ν 1) (D : PairSp ℝ ν 0),
      GraphAdjoint (extGraph ℝ ν w 0) u f →
      WithLp.toLp 2 (f, df) ∈ extGraph ℝ ν w 0 →
      ⟪V₂, df⟫_ℝ = 0 →
      IsLabelMul (fun l => χ (l 0)) P.fst V₁ →
      IsLabelMul (fun l => χ (l 0) ^ 2) P.fst V₂ →
      WithLp.toLp 2 (V₁, D) ∈ hodgeGraph ℝ ν w 0 →
      ‖V₁‖ ^ 2 + ‖D‖ ^ 2 =
        ⟪u, V₂⟫_ℝ + cutoffError β c w (fun l => χ (l 0)) P.fst := by
  intro ν w G P f df V₁ V₂ D hδ hf hzero h₁ h₂ hD
  let := Codifferential.finite_expLaw hU.continuous
  have hP : P ∈ G := G.starProjection_apply_mem (WithLp.toLp 2 (u, 0))
  have hχ (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ι) :
      χ ((l ∘ σ) 0) = χ (l 0) := by
    rw [Function.comp_apply, Subsingleton.elim (σ 0) 0]
  obtain ⟨f₁, f₂, T₁, T₂, hf₁, hT₁, hf₂, hT₂, hE⟩ :=
    hlocal ℝ ι n 0 hn β c g K ∅ hc hK (fun x y _ => hKconst x y)
      w (fun _ => hd) (fun l => χ (l 0)) hχ (fun _ hx => hx.elim)
      P.fst V₁ V₂ f P.snd (residual_adj w u f hδ) hP h₁ h₂
  have hD' : D = WithLp.toLp 2 (f₁, T₁) := graph_unique hU w hD ⟨hf₁, hT₁⟩
  have hz := hf₂ (WithLp.toLp 2 (f, df)) hf
  change ⟪f₂, f⟫_ℝ = ⟪V₂, df⟫_ℝ at hz
  have he := residual_identity G u (WithLp.toLp 2 (V₂, T₂)) hT₂
  change ⟪u, V₂⟫_ℝ = ⟪P.fst, V₂⟫_ℝ + ⟪P.snd, T₂⟫_ℝ at he
  have hnorm : ‖V₁‖ ^ 2 = ⟪P.fst, V₂⟫_ℝ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
    change ⟪V₁.val, V₁.val⟫_ℝ = ⟪P.fst.val, V₂.val⟫_ℝ
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    apply Finset.sum_congr rfl
    intro I _
    rw [show V₁.val q I = χ ((I 0).1) * P.fst.val q I from hq₁ I,
      show V₂.val q I = χ ((I 0).1) ^ 2 * P.fst.val q I from hq₂ I]
    ring
  rw [hD', WithLp.prod_norm_sq_eq_of_L2]
  change ‖V₁‖ ^ 2 + (‖f₁‖ ^ 2 + ‖T₁‖ ^ 2) = _
  rw [hnorm]
  rw [hz, hzero] at hE
  change 0 + ⟪T₂, P.snd⟫_ℝ = _ at hE
  rw [real_inner_comm P.snd T₂] at hE
  linarith

/-- In degree one the IMS error is a finite sum of site pairings. -/
theorem cutoffError_sitePair {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} (β d : ℝ) (c : ι → ι → ℝ)
    (χ : ι → ℝ) (V : FormSp ℝ ν 1) :
    cutoffError β c (fun _ => d) (fun l => χ (l 0)) V =
      (∑ x, ∑ y, β * d ^ 2 * (χ x - χ y) ^ 2 * c x y * sitePair V x y) / 2 := by
  have he (x y : ι) :
      (∫ q, ∑ i : Fin n, ∑ I : Idx ι n 0, (χ x - χ y) ^ 2 *
        (V.val q (Fin.cons (x, i) I) * V.val q (Fin.cons (y, i) I)) ∂ν) =
        (χ x - χ y) ^ 2 * sitePair V x y := by
    simp only [← Finset.mul_sum, integral_const_mul, sitePair, starRingEnd_apply, star_trivial]
  simp only [cutoffError, Nat.zero_add, Nat.cast_one, cutoffDiff, Fin.cons_zero,
    RCLike.re_to_real, starRingEnd_apply, star_trivial, he]
  rw [div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The cutoff error is bounded by half the row sum times the squared residual norm. -/
theorem cutoffError_le (hsite : SitePairBounds.Stmt)
    {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (β d : ℝ) (c : ι → ι → ℝ) (χ : ι → ℝ)
    (hc : ∀ x y, c x y = c y x) (hc0 : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, ∑ y, c x y ≤ 4)
    (hs : ∀ x y, c x y ≠ 0 → β * d ^ 2 * (χ x - χ y) ^ 2 ≤ 1)
    (hβ : 0 ≤ β) (V : FormSp ℝ ν 1) :
    cutoffError β c (fun _ => d) (fun l => χ (l 0)) V ≤ 2 * ‖V‖ ^ 2 := by
  let b (x y : ι) := β * d ^ 2 * (χ x - χ y) ^ 2 * c x y
  have h := hsite ℝ ι n 0 ν V V
  have hterm (x y : ι) :
      b x y * sitePair V x y ≤ (c x y * siteEnergy V x + c x y * siteEnergy V y) / 2 := by
    have hp := h.2.2.1 x y 1 1
    simp only [one_mul, one_pow, RCLike.re_to_real] at hp
    have hb : 0 ≤ b x y := mul_nonneg (by positivity) (hc0 x y)
    have hbc : b x y ≤ c x y := by
      by_cases h0 : c x y = 0
      · simp [b, h0]
      · exact mul_le_of_le_one_left (hc0 x y) (hs x y h0)
    have h₁ := mul_le_mul_of_nonneg_left hp hb
    have h₂ := mul_le_mul_of_nonneg_right hbc (add_nonneg (h.2.1 x).1 (h.2.1 y).1)
    linarith only [h₁, h₂]
  have hsum : (∑ x, ∑ y, b x y * sitePair V x y) ≤
      ∑ x, ∑ y, (c x y * siteEnergy V x + c x y * siteEnergy V y) / 2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
  have hdiag : ∑ x, ∑ y, c x y * siteEnergy V x ≤ 4 * ‖V‖ ^ 2 := by
    simp only [← Finset.sum_mul, ← h.1, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hrow x) (h.2.1 x).1
  have hswap : (∑ x, ∑ y, c x y * siteEnergy V y) = ∑ x, ∑ y, c x y * siteEnergy V x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hc y x]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hswap] at hsum
  norm_num at hsum
  simp only [← Finset.sum_mul] at hdiag
  rw [cutoffError_sitePair]
  change (∑ x, ∑ y, b x y * sitePair V x y) / 2 ≤ _
  linarith

end

end SigmaModel.ScreenInterior
