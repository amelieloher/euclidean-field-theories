module

public import SigmaModel.Proofs.Exp.ResidualTerms.SpinFactors

/-!
# The ordinary insertion is small in the jet norm (L1608, L1616)

A rough first power of the original chord suffices for the residual series.
The positive-order jet cost is controlled by the scaled displacement.
-/

public section

namespace SigmaModel.ResidualWalks

open Bg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem chord_jet_le (r : ℕ) (z : E) (f g : E → Amb n) (a b : Sph n) (w : ℝ)
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z)
    (hfa : jetNorm r (fun v => f v - a) z ≤ w)
    (hgb : jetNorm r (fun v => g v - b) z ≤ w) :
    jetNorm r (fun v => f v - g v) z ≤ ‖(a : Amb n) - b‖ + 2 * w := by
  let c := fun _ : E => (a : Amb n) - b
  let df := fun v => f v - a
  let dg := fun v => g v - b
  have he : (fun v => f v - g v) = fun v => c v + (df v - dg v) := by
    funext v
    dsimp [c, df, dg]
    abel
  rw [he]
  have hdf : ContDiffAt ℝ r df z := hf.sub contDiffAt_const
  have hdg : ContDiffAt ℝ r dg z := hg.sub contDiffAt_const
  refine (JetNormAdd.proof r c (fun v => df v - dg v) z contDiffAt_const
    (hdf.sub hdg)).trans ?_
  have h := (jet_sub_le r df dg z hdf hdg).trans (add_le_add hfa hgb)
  unfold c
  rw [jet_const_vec]
  linarith

theorem square_chord_jet_le (r : ℕ) (z : E) (f g : E → Amb n) (a b : Sph n) (w : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z)
    (hfa : jetNorm r (fun v => f v - a) z ≤ w)
    (hgb : jetNorm r (fun v => g v - b) z ≤ w) :
    jetNorm r (fun v => ‖f v - g v‖ ^ 2) z ≤ 4 * ‖(a : Amb n) - b‖ + 8 * w := by
  simp_rw [← real_inner_self_eq_norm_sq]
  refine (jet_inner_le r _ _ z (hf.sub hg) (hf.sub hg)).trans ?_
  have hc := chord_jet_le r z f g a b w hf hg hfa hgb
  have hcn : 0 ≤ jetNorm r (fun v => f v - g v) z := JetNormNonneg.proof r _ _
  have hd : ‖(a : Amb n) - b‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have hd₀ : 0 ≤ ‖(a : Amb n) - b‖ := norm_nonneg _
  calc
    _ ≤ (‖(a : Amb n) - b‖ + 2 * w) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hc hc hcn (by positivity)
    _ ≤ 2 * ‖(a : Amb n) - b‖ ^ 2 + 8 * w ^ 2 := by
      nlinarith [sq_nonneg (‖(a : Amb n) - b‖ - 2 * w)]
    _ ≤ _ := by nlinarith [mul_nonneg hd₀ (sub_nonneg.mpr hd), mul_nonneg hw (sub_nonneg.mpr hw')]

theorem tangent_scalar_jet_le (r : ℕ) (z : E) (f g a : E → Amb n) (B : ℝ)
    (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z) (ha : ContDiffAt ℝ r a z)
    (hF : jetNorm r f z ≤ 2) (hG : jetNorm r g z ≤ 2) (hA : jetNorm r a z ≤ B) :
    jetNorm r (fun v => inner ℝ (tang (f v) (g v)) (a v)) z ≤ 10 * B := by
  have hB : 0 ≤ B := (JetNormNonneg.proof r a z).trans hA
  have ht : ContDiffAt ℝ r (fun v => tang (f v) (g v)) z := by
    unfold tang
    exact hg.sub ((ContDiffAt.inner ℝ hf hg).smul hf)
  have hT := jet_tang_le r f g z hf hg
  apply (jet_inner_le r _ a z ht ha).trans
  have hT' : jetNorm r (fun v => tang (f v) (g v)) z ≤ 10 := by
    refine hT.trans ?_
    calc
      _ ≤ (1 + (2 : ℝ) ^ 2) * 2 :=
        mul_le_mul (add_le_add_right (pow_le_pow_left₀ (JetNormNonneg.proof r f z) hF 2) 1)
          hG (JetNormNonneg.proof r g z) (by norm_num)
      _ = 10 := by norm_num
  exact mul_le_mul hT' hA (JetNormNonneg.proof r a z) (by norm_num)

end SigmaModel.ResidualWalks

