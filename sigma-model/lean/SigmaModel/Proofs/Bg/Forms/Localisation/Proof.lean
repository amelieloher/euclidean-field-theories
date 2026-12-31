module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.Localisation.Blocks
import SigmaModel.Proofs.Bg.Forms.Localisation.Cutoffs
import SigmaModel.Proofs.Bg.Forms.Localisation.Graphs
import SigmaModel.Proofs.Bg.Forms.SiteSplit.Split
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-!
# Localisation

The IMS identity for a symmetric label cutoff at an arbitrary smooth positive density
(L4827–L4834, L5456–L5469, L5785–L5791).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace Localisation

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

private noncomputable def diagonalEnergy (w : ι → ℝ) (f : ι → FormSp 𝕜 ν p)
    (T : ι → FormSp 𝕜 ν (p + 1 + 1)) : ℝ :=
  ∑ x, w x ^ 2 * (‖f x‖ ^ 2 + ‖T x‖ ^ 2)

private theorem diagonal_cutoff (w : ι → ℝ) (f f₁ f₂ : ι → FormSp 𝕜 ν p)
    (T T₁ T₂ : ι → FormSp 𝕜 ν (p + 1 + 1))
    (hf : ∀ x, RCLike.re ⟪f₂ x, f x⟫_𝕜 = ‖f₁ x‖ ^ 2)
    (hT : ∀ x, RCLike.re ⟪T₂ x, T x⟫_𝕜 = ‖T₁ x‖ ^ 2) :
    diagonalEnergy w (f₂ + f) (T₂ + T) - diagonalEnergy w f₂ T₂ -
      diagonalEnergy w f T - 2 * diagonalEnergy w f₁ T₁ = 0 := by
  unfold diagonalEnergy
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro x _
  simp only [Pi.add_apply, norm_add_sq (𝕜 := 𝕜), hf, hT]
  ring

open Classical in
private theorem localisation_proof : Localisation.Stmt := by
  intro 𝕜 _ ι _ n p hn U hU w hw Φ hΦ ν V V₁ V₂ f T hf hT h₁ h₂
  let := Codifferential.finite_expLaw hU.continuous
  obtain ⟨fs, Ts, hs, _, _, _, _⟩ := SiteSplit.proof 𝕜 ι n p hn U hU w hw V f T hf hT
  choose fs₁ fs₂ Ts₁ Ts₂ hf₁ hf₂ hT₁ hT₂ hd₁ hd₂ using
    fun x => cutoff_site x Φ hΦ (hs x).1 (hs x).2 h₁ h₂
  let f₁ := ∑ x, (w x : 𝕜) • fs₁ x
  let f₂ := ∑ x, (w x : 𝕜) • fs₂ x
  let T₁ := ∑ x, (w x : 𝕜) • Ts₁ x
  let T₂ := ∑ x, (w x : 𝕜) • Ts₂ x
  have hg₁ := recombine_sites hn hU w V₁ fs₁ Ts₁ hf₁ hT₁
  have hg₂ := recombine_sites hn hU w V₂ fs₂ Ts₂ hf₂ hT₂
  refine ⟨f₁, f₂, T₁, T₂, hg₁.1, hg₁.2, hg₂.1, hg₂.2, ?_⟩
  have hsplit (W : FormSp 𝕜 ν (p + 1)) (g : FormSp 𝕜 ν p) (S : FormSp 𝕜 ν (p + 1 + 1))
      (gs : ι → FormSp 𝕜 ν p) (Ss : ι → FormSp 𝕜 ν (p + 1 + 1))
      (hg : GraphAdjoint (extGraph 𝕜 ν w p) W g)
      (hS : WithLp.toLp 2 (W, S) ∈ extGraph 𝕜 ν w (p + 1))
      (hgs : ∀ x, GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) W (gs x))
      (hSs : ∀ x, WithLp.toLp 2 (W, Ss x) ∈ extGraph 𝕜 ν (siteSpeed x) (p + 1)) :
      ‖g‖ ^ 2 + ‖S‖ ^ 2 = diagonalEnergy w gs Ss + mixedEnergy U w W :=
    split_given_sites hn hU w hw W g S gs Ss hg hS hgs hSs
  have hsumAdj (u : ι → ℝ) {A B : FormSp 𝕜 ν (p + 1)} {a b : FormSp 𝕜 ν p}
      (ha : GraphAdjoint (extGraph 𝕜 ν u p) A a)
      (hb : GraphAdjoint (extGraph 𝕜 ν u p) B b) :
      GraphAdjoint (extGraph 𝕜 ν u p) (A + B) (a + b) := by
    intro Q hQ
    simp only [inner_add_left, ha Q hQ, hb Q hQ]
  have hsumExt (u : ι → ℝ) {A B : FormSp 𝕜 ν (p + 1)}
      {a b : FormSp 𝕜 ν (p + 1 + 1)}
      (ha : WithLp.toLp 2 (A, a) ∈ extGraph 𝕜 ν u (p + 1))
      (hb : WithLp.toLp 2 (B, b) ∈ extGraph 𝕜 ν u (p + 1)) :
      WithLp.toLp 2 (A + B, a + b) ∈ extGraph 𝕜 ν u (p + 1) :=
    (extGraph 𝕜 ν u (p + 1)).add_mem ha hb
  have he₀ := hsplit V f T fs Ts hf hT (fun x => (hs x).1) (fun x => (hs x).2)
  have he₁ := hsplit V₁ f₁ T₁ fs₁ Ts₁ hg₁.1 hg₁.2 hf₁ hT₁
  have he₂ := hsplit V₂ f₂ T₂ fs₂ Ts₂ hg₂.1 hg₂.2 hf₂ hT₂
  have heSum := hsplit (V₂ + V) (f₂ + f) (T₂ + T) (fs₂ + fs) (Ts₂ + Ts)
    (hsumAdj w hg₂.1 hf) (hsumExt w hg₂.2 hT)
    (fun x => hsumAdj (siteSpeed x) (hf₂ x) (hs x).1)
    (fun x => hsumExt (siteSpeed x) (hT₂ x) (hs x).2)
  have hD := diagonal_cutoff w fs fs₁ fs₂ Ts Ts₁ Ts₂ hd₁ hd₂
  have hB := mixed_cutoff_identity hU w h₁ h₂
  rw [norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜)] at heSum
  change _ = ‖f₁‖ ^ 2 + ‖T₁‖ ^ 2 + mixedCutoffError U w Φ V
  linear_combination (heSum - he₀ - he₂ - 2 * he₁ + hD + hB) / 2

end Localisation

theorem Localisation.proof : Localisation.Stmt := Localisation.localisation_proof

end SigmaModel.Bg
