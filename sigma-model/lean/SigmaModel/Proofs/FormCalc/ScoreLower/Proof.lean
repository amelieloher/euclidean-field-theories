module

public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.FormCalc.ScoreLower.Labels
import SigmaModel.Proofs.FormCalc.ScoreLower.Boundary
import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence
import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import SigmaModel.Proofs.Screen.Interior.Energy
import SigmaModel.Proofs.Screen.Interior.Labels
import Mathlib.Tactic.Linarith

/-!
# FormCalc.ScoreLower

The lower resolvent trial in the score lemma (L5430–L5434 and L5762–L5766).
Test the derivative-graph residual with the squared cutoff, use the localisation
identity to evaluate the Hodge energy, and then test the Hodge projection.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc

open Bg ScoreLower

theorem ScoreLower.proof : ScoreLower.Stmt := by
  classical
  intro ι _ n hn β c g K P f s h A hA
  dsimp only [scoreLaw]
  let ν := expLaw (fun u => pairPotential β c g u + K u)
  let w : ι → ℝ := fun x => s x / √β
  let m := minPair (extGraph ℝ ν w 1) (cls ν (rotArr (fun x => (w x)⁻¹) fun _ => A))
  have hcont : Continuous fun u => pairPotential β c g u + K u := by
    have := h.weight_smooth.continuous
    unfold pairPotential
    fun_prop
  let : IsFiniteMeasure ν := Bg.Codifferential.finite_expLaw hcont
  have hw : ∀ x, w x ≠ 0 := fun x =>
    (div_pos (h.speed_pos x) (Real.sqrt_pos.2 h.beta_pos)).ne'
  let U : FormSp ℝ ν 1 := cls ν (rotArr (fun x => (w x)⁻¹) fun _ => A)
  let V : FormSp ℝ ν 1 := cls ν (rotArr (fun x => f x / w x) fun _ => A)
  let V₂ : FormSp ℝ ν 1 := cls ν (rotArr (fun x => f x ^ 2 / w x) fun _ => A)
  let S : FormSp ℝ ν 0 := funCls ν fun q => rotScore β c g (fun _ => 1) A (ambient q)
  have hrot (r : ι → ℝ) (hr : ∀ x ∈ P, ∀ y ∈ P, r x = r y) :
      let B := rotArr (fun x => r x / w x) fun _ => A
      IsClass (cls ν B) B ∧
        GraphAdjoint (extGraph ℝ ν w 0) (cls ν B)
          (funCls ν fun q => rotScore β c g r A (ambient q)) := by
    have hB := RotationDivergence.proof ℝ ι n β c g K P r w A
      h.bond_symm h.weight_smooth h.weight_local h.weight_rot hr hw hA
    exact ⟨hB.1, hB.2.2⟩
  have hU := hrot (fun _ => 1) (fun _ _ _ _ => rfl)
  have hV := hrot f h.profile_const
  have hV₂ := hrot (fun x => f x ^ 2) (fun x hx y hy => by rw [h.profile_const x hx y hy])
  have hUV : IsLabelMul (fun l => f (l 0)) U V := by
    apply rot_label_mul f (fun x => (w x)⁻¹) (fun _ => A)
    · simpa only [U, one_div] using hU.1
    · simpa only [V, div_eq_mul_inv] using hV.1
  have hVV₂ : IsLabelMul (fun l => f (l 0)) V V₂ := by
    apply rot_label_mul f (fun x => f x / w x) (fun _ => A) hV.1
    simpa only [V₂, pow_two, div_eq_mul_inv, mul_assoc] using hV₂.1
  obtain ⟨Y₁, hY₁⟩ := ScreenInterior.exists_labelMul f m.fst
  obtain ⟨Y₂, hY₂'⟩ := ScreenInterior.exists_labelMul f Y₁
  have hY₂ := label_mul_comp hY₁ hY₂'
  have hδ : GraphAdjoint (extGraph ℝ ν w 0) m.fst S := by
    apply ScreenInterior.residual_adj w U S
    simpa only [U, S, one_div] using hU.2
  have hm : WithLp.toLp 2 (m.fst, m.snd) ∈ extGraph ℝ ν w 1 :=
    (extGraph ℝ ν w 1).starProjection_apply_mem (WithLp.toLp 2 (U, 0))
  let Φ : (Fin 1 → ι) → ℝ := fun l => f (l 0)
  have hΦ (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ι) : Φ (l ∘ σ) = Φ l := by
    simp [Φ, show σ 0 = 0 from Subsingleton.elim _ _]
  have hP (x : ι) (hx : x ∈ P) (y : ι) (hy : y ∈ P) (l : Fin 0 → ι) :
      cutoffDiff Φ x y l = 0 := by
    simp [cutoffDiff, Φ, h.profile_const x hx y hy]
  obtain ⟨d₁, d₂, T₁, T₂, hd₁, hT₁, hd₂, hT₂, hE⟩ :=
    LocalisationPair.proof ℝ ι n 0 hn β c g K P h.bond_symm h.weight_smooth
      h.weight_local w hw Φ hΦ hP m.fst Y₁ Y₂ S m.snd hδ hm hY₁ hY₂
  have hz : ⟪d₂, S⟫_ℝ = 0 :=
    boundary_pair_zero β c g f w h.profile_boundary A hY₂ hd₂
  have hweak := ScreenInterior.residual_identity (extGraph ℝ ν w 1) U
    (WithLp.toLp 2 (Y₂, T₂)) hT₂
  change ⟪U, Y₂⟫_ℝ = ⟪m.fst, Y₂⟫_ℝ + ⟪m.snd, T₂⟫_ℝ at hweak
  have hb₁ := inner_label_mul hUV hY₂'
  have hb₂ := inner_label_mul hVV₂ hY₁
  have hnorm : ⟪m.fst, Y₂⟫_ℝ = ‖Y₁‖ ^ 2 := by
    rw [← inner_label_mul hY₁ hY₂', real_inner_self_eq_norm_sq]
  simp only [RCLike.re_to_real, hz, zero_add] at hE
  have hcomm : ⟪m.snd, T₂⟫_ℝ = ⟪T₂, m.snd⟫_ℝ := real_inner_comm _ _
  rw [hnorm, hcomm, ← hb₁] at hweak
  let trial : WithLp 2 (FormSp ℝ ν 1 × PairSp ℝ ν 0) :=
    WithLp.toLp 2 (Y₁, WithLp.toLp 2 (d₁, T₁))
  have htrial : trial ∈ hodgeGraph ℝ ν w 0 := ⟨hd₁, hT₁⟩
  have henergy : ‖trial‖ ^ 2 = ⟪V, Y₁⟫_ℝ + cutoffError β c w Φ m.fst := by
    simp only [trial, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith only [hE, hweak]
  let R := minPair (F := PairSp ℝ ν 0) (hodgeGraph ℝ ν w 0) V
  have hbound : ⟪V, Y₁⟫_ℝ ≤ ‖R‖ * ‖trial‖ :=
    (le_abs_self _).trans (ScreenInterior.residual_pair_bound (hodgeGraph ℝ ν w 0) V trial htrial)
  have hlow : ⟪V₂, m.fst⟫_ℝ - cutoffError β c w Φ m.fst ≤ ‖R‖ ^ 2 := by
    nlinarith only [hb₂, hbound, henergy, sq_nonneg (‖R‖ - ‖trial‖)]
  rw [cutoffError_one β c f s h.beta_pos m.fst] at hlow
  exact hlow

end SigmaModel.FormCalc
