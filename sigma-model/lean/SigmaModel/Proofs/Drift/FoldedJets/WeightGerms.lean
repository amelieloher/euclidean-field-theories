module

public import SigmaModel.Proofs.Drift.FoldedJets.ChartCap

/-!
# Uniform cutoff identities in both charts, L2219–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open Filter
open scoped Matrix Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d)

omit [DecidableEq Y] in
theorem weight_zero_large (κ : Lattice → ℝ) (g : ℝ) (k : ℕ) (hg : 0 < g)
    (T : X → Sph (d+1)) (F : RowOf X ⊕ Y → Amb (d+1))
    (hT : (∀ x, (T x : Amb (d+1)) = pole d) ∨
      ∀ x, (T x : Amb (d+1)) = scaledRef I v g x)
    (w : X → Amb (d+1)) (htan : ∀ x, inner ℝ (T x : Amb (d+1)) (w x) = 0)
    (hw : 2*((k+1:ℕ):ℝ) < ‖w‖) :
    scaledGaussianWeight T (Matrix.of I.full) (Matrix.of I.ops.cov) F g
      (commonTest I v κ g k) w = 0 := by
  classical
  let q := graphAmbient T (g • w)
  have ht (x : X) : g⁻¹ • tang (T x : Amb (d+1)) (q x) = w x := by
    let z : Bg.SpinTangent (T x) := ⟨g • w x, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        real_inner_smul_right,htan x,mul_zero]⟩
    have h := tangent_graph_projection (T x) z
    change tang (T x : Amb (d+1)) (q x) = g • w x at h
    rw [h,smul_smul,inv_mul_cancel₀ hg.ne',one_smul]
  have hnorm : ‖w‖ ≤ ‖ambientRead I v g q‖ := by
    rcases hT with hT | hT
    · have he : (ambientRead I v g q).1 = w := by
        funext x
        rw [← ht x,hT x]
        rfl
      rw [← he]
      exact norm_fst_le _
    · have he : (ambientRead I v g q).2 = w := by
        funext x
        rw [← ht x,hT x]
        rfl
      rw [← he]
      exact norm_snd_le _
  have htest : commonTest I v κ g k q = 0 := by
    unfold commonTest
    split_ifs with h
    · rw [cutoff_zero _ _ (hw.le.trans hnorm),zero_mul]
    · rfl
  unfold scaledGaussianWeight
  split_ifs with h
  · rw [show graphAmbient T (g • w) = q from rfl, htest]
    ring
  · rfl

theorem parent_weight_germ {κ : Lattice → ℝ} (D : ExactInputData I κ) (k : ℕ) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ w : X → Amb (d+1),
      (∀ x, inner ℝ (scaledRef I v g x) (w x) = 0) →
      scaledGaussianWeight (parentSpin I v g) (Matrix.of I.full) (Matrix.of I.ops.cov)
        (scaledOffset I v g) g (commonTest I v κ g k) w =
        cutoff k (commonProjection I v g w,w) * Real.exp (parentPhase I v κ g w) := by
  let R := 2*((k+1:ℕ):ℝ)
  filter_upwards [(parent_ref_near I v).filter_mono nhdsWithin_le_nhds,
    (uniform_chart_small I v R).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)] with g hg hsmall hpos w htan
  have hg0 : 0 < g := hpos
  by_cases hw : ‖w‖ ≤ R
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hsmall w hw
    let q := graphAmbient (parentSpin I v g) (g • w)
    have hq (x : X) : ‖q x‖ = 1 := by
      apply graph_norm_unit (parentSpin I v g x)
      · rw [parent_spin_val I v g hg.1, Pi.smul_apply, real_inner_smul_right,
          htan x,mul_zero]
      · have hn : ‖g • w x‖^2 = g^2*‖w x‖^2 := by
          rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        change ‖g • w x‖ ≤ 1
        nlinarith [h₁ x,norm_nonneg (g • w x)]
    have hclose (x : X) : ‖q x - pole d‖ < 1/4 := by
      rw [show q x = _ from parent_graph_base I v g hg.1 w h₁ x,add_sub_cancel_left]
      exact h₃ x
    exact parent_weight_eq I v g hg0 D k hg.1 w h₁ htan
      (cap_of_close I v g q hq hg.2.1 hclose hg.2.2)
  · have hz := weight_zero_large I v κ g k hg0 (parentSpin I v g) (scaledOffset I v g)
      (.inr (parent_spin_val I v g hg.1)) w (fun x => by rw [parent_spin_val I v g hg.1,htan])
      (lt_of_not_ge hw)
    rw [hz, cutoff_zero _ _ ((lt_of_not_ge hw).le.trans
      (norm_snd_le (commonProjection I v g w,w))),zero_mul]

theorem common_weight_germ {κ : Lattice → ℝ} (D : ExactInputData I κ) (k : ℕ) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ w : X → Amb (d+1),
      (∀ x, inner ℝ (pole d) (w x) = 0) →
      scaledGaussianWeight (commonRef (X := X) (d := d)) (Matrix.of I.full)
        (Matrix.of I.ops.cov) (commonOffset (X := X) v) g
        (commonTest I v κ g k) w =
        cutoff k (w,parentProjection I v g w) * Real.exp (commonPhase I v κ g w) := by
  let R := 2*((k+1:ℕ):ℝ)
  filter_upwards [(parent_ref_near I v).filter_mono nhdsWithin_le_nhds,
    (uniform_chart_small I v R).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)] with g hg hsmall hpos w htan
  have hg0 : 0 < g := hpos
  by_cases hw : ‖w‖ ≤ R
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hsmall w hw
    let T : X → Sph (d+1) := commonRef
    let q := graphAmbient T (g • w)
    have hq (x : X) : ‖q x‖ = 1 := by
      apply graph_norm_unit (T x)
      · change inner ℝ (pole d) (g • w x) = 0
        rw [real_inner_smul_right,htan x,mul_zero]
      · have hn : ‖g • w x‖^2 = g^2*‖w x‖^2 := by
          rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        change ‖g • w x‖ ≤ 1
        nlinarith [h₁ x,norm_nonneg (g • w x)]
    have hclose (x : X) : ‖q x - pole d‖ < 1/4 := by
      rw [show q x = _ from common_graph_base g w htan h₂ x,add_sub_cancel_left]
      exact h₄ x
    exact common_weight_eq I v g hg0 D k hg.1 w h₁ h₂ htan
      (cap_of_close I v g q hq hg.2.1 hclose hg.2.2)
  · have hz := weight_zero_large I v κ g k hg0 commonRef (commonOffset (X := X) v)
      (.inl fun _ => rfl) w htan (lt_of_not_ge hw)
    rw [hz, cutoff_zero _ _ ((lt_of_not_ge hw).le.trans
      (norm_fst_le (w,parentProjection I v g w))),zero_mul]

end

end SigmaModel.DriftFoldedJets

