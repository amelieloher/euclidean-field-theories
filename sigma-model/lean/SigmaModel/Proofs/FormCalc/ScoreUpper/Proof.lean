module

public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.FormCalc.ScoreUpper.Source
import SigmaModel.Proofs.FormCalc.ScoreUpper.TrialLabels
import SigmaModel.Proofs.FormCalc.ScoreUpper.Trial
import SigmaModel.Proofs.FormCalc.ScoreUpper.Energy
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import SigmaModel.Proofs.Bg.Forms.SiteSplit.Split
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import SigmaModel.Proofs.Screen.Commutators.RotationWedge

/-!
# ScoreUpper (L5436–L5469, L5764–L5766)

Use the symmetric two-label trial for the primal minimum, together with the
signed mixed block contribution in the site decomposition.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc

open Bg ScoreUpperAux

theorem ScoreUpper.proof : ScoreUpper.Stmt := by
  classical
  intro ι _ n hn β c g K P f s h A hA ν w m
  let U₀ := cls ν (rotArr (fun x => (w x)⁻¹) fun _ => A)
  let V := cls ν (rotArr (fun x => f x * (w x)⁻¹) fun _ => A)
  let V₂ := cls ν (rotArr (fun x => f x ^ 2 * (w x)⁻¹) fun _ => A)
  let U := fun u => pairPotential β c g u + K u
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U :=
    (ScreenCommutators.pairPotential_smooth β c g).add h.weight_smooth
  let : IsFiniteMeasure ν := Codifferential.finite_expLaw hU.continuous
  have hw (x : ι) : w x ≠ 0 := div_ne_zero (h.speed_pos x).ne' (Real.sqrt_pos.2 h.beta_pos).ne'
  have hm := (MinPairResidual.proof ℝ _ _ (extGraph ℝ ν w 1) U₀).1
  change HilbertResidual.IsResidual (extGraph ℝ ν w 1) 1 U₀ m.fst m.snd at hm
  have hY : WithLp.toLp 2 (m.fst, m.snd) ∈ extGraph ℝ ν w 1 := by
    simpa using hm.mem
  have hD := hm.adj
  have hT := (ExtGraphComplex.proof ℝ ι n 1 ν w).1 _ _ hY
  obtain ⟨H, H₁, H₂, hG, hG₁, hG₂, hV, hV₂, _, hH, hH₂, hH₂'⟩ :=
    rotation_graphs (ν := ν) w (fun x => (w x)⁻¹) f A hA
  obtain ⟨Ds, Es, hs, hDs, hEs, hmix, _⟩ :=
    SiteSplit.proof ℝ ι n 1 hn U hU w hw m.snd (U₀ - m.fst) 0 hD hT
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hDs hEs
  have hc := avg_codiff hU hn w f m.snd Ds Es (fun x => (hs x).1) (fun x => (hs x).2)
  have hc' := avg_codiff hU hn w (fun x => f x ^ 2) m.snd Ds Es
    (fun x => (hs x).1) (fun x => (hs x).2)
  rw [← hDs] at hc hc'
  have ht := trial_bound w f U₀ V V₂ m.fst m.snd H H₁ H₂ hY hG hG₁ hG₂
    hV hV₂ hH₂ hH₂' hD _ _ hc hc'
  have he := site_energy_bound h hn hU hw m.snd (U₀ - m.fst) hD hT Ds Es hDs hEs hmix
  simp only [div_eq_mul_inv] at ⊢
  change ‖minPair (extGraph ℝ ν w 1) V‖ ^ 2 ≤ ⟪V₂, m.fst⟫_ℝ +
    (∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair m.snd x y) / 2
  exact ht.trans (add_le_add_right (div_le_div_of_nonneg_right he (by norm_num : 0 ≤ (2 : ℝ))) _)

end SigmaModel.FormCalc
