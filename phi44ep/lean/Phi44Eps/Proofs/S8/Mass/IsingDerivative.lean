module

public import Phi44Eps.Proofs.S8.Mass.Response
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Mass.Scaling
import Phi44Eps.Proofs.S8.Replica.Derivative
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative of the susceptibility of the Ising model in `b`

Paper `paper/phi44eps.tex`, lines 2383–2387: `b ∂_b log χ_R = 1 + ∂_{J_R} log χ_R`. In Lean `b = -λ`. The susceptibility at the mass `l < 0` is `(l/λ)` times that of the law with the parameter `-λ` and the kernel
`(l/λ) J_R` without diagonal. To differentiate on both sides of `λ`, the kernel is written as `½ J_R + s J_R` with `s` near `½`.

* `hasDerivAt_ising`: `λ ∂_λ χ_R = χ_R + ∑_i J_R(i) 𝒯(i)`.
* `pairSum_zero_ising`: `𝒯(0) = 0`, since the insertion of `Q = 1_{x=0}` does not change the law.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionMass

variable {ε lam R : ℝ}

private theorem isInteractionKernel_mul {q : Site → ℝ} (hq : IsInteractionKernel q) {a : ℝ} (ha : 0 ≤ a) : IsInteractionKernel fun z => a * q z :=
  ⟨fun x => congrArg (a * ·) (hq.1 x), fun x hx => mul_nonneg ha (hq.2.1 x hx), hq.2.2.mul_left a⟩

theorem hasDerivAt_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hR : 0 < R) (hχ : cutSusceptibility ε ⊤ lam R < ⊤) :
    HasDerivAt (fun l => cutChi ε ⊤ l R) (lam⁻¹ * (cutChi ε ⊤ lam R + ∑' i, bondKernel ε R i * pairSum ε ⊤ lam R i)) lam := by
  have hb : 0 < -lam := neg_pos.2 hlam
  have hgb (l : ℝ) (hl : l < 0) : IsFerroParam ⊤ (-l) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hl⟩
  have hq := isInteractionKernel_bondKernel hε hR
  have hq0 := bondKernel_nonneg hε hR
  have hJ (l : ℝ) := FlowSeries.isInteractionKernel_cutKernel hε l hR
  obtain ⟨s₁, hs₁, hfin⟩ := ReplicaWords.exists_top hε (hgb lam hlam) hR hχ hq0 hq.1 hq.2.2
  -- the law at `s = 1/2` and at the end of the window
  have e0 : freeState ⊤ (-lam) (fun z => 1 / 2 * bondKernel ε R z + 1 / 2 * bondKernel ε R z) 0 = cutLaw ε ⊤ lam R 0 :=
    freeState_congr_offDiag hb fun x hx => by
      rw [← bondKernel_eq_interactionKernel ε lam R hx]
      ring
  have e1 : freeState ⊤ (-lam) (fun z => 1 / 2 * bondKernel ε R z + (1 / 2 + s₁) * bondKernel ε R z) 0 =
      freeState ⊤ (-lam) (fun z => interactionKernel ε lam (cutKernel ε R) z + s₁ * bondKernel ε R z) 0 :=
    freeState_congr_offDiag hb fun x hx => by
      rw [← bondKernel_eq_interactionKernel ε lam R hx]
      ring
  have h := (ReplicaWords.hasDerivWithinAt_chi (hgb lam hlam) (isInteractionKernel_mul hq one_half_pos.le) hq0 hq.1 hq.2.2 (s₁ := 1 / 2 + s₁)
    (fun m hm => by rw [e1]; exact hfin m hm) (s := 1 / 2) ⟨one_half_pos.le, by linarith only [hs₁]⟩).hasDerivAt (Icc_mem_nhds one_half_pos (by linarith only [hs₁]))
  set P : ℝ → ℝ := fun s => ∑' z, twoPoint (freeState ⊤ (-lam) (fun z => 1 / 2 * bondKernel ε R z + s * bondKernel ε R z) 0) z with hP
  have hT (i : Site) : pairSum ε ⊤ lam R i = ReplicaWords.cluster (cutLaw ε ⊤ lam R 0) [(true, i), (false, 0)] :=
    ReplicaWords.replicaSum_eq _ i 0 [] fun ψ => (ReplicaWords.word_nil ψ).symm
  rw [e0] at h
  simp only [← hT] at h
  have hP0 : P (1 / 2) = cutChi ε ⊤ lam R := by
    rw [cutChi, ReplicaWords.toReal_susceptibility (hgb lam hlam) (hJ lam)]
    simp only [hP, e0]
  -- the change of the parameter
  have hc : HasDerivAt (fun l : ℝ => l * lam⁻¹) lam⁻¹ lam := by simpa using (hasDerivAt_id lam).mul_const lam⁻¹
  have h1 : HasDerivAt (fun l : ℝ => l * lam⁻¹ - 1 / 2) lam⁻¹ lam := hc.sub_const _
  have e2 : lam * lam⁻¹ - 1 / 2 = 1 / 2 := by
    rw [mul_inv_cancel₀ hlam.ne]
    norm_num
  have h2 := HasDerivAt.comp lam (h₂ := P) (by rw [e2]; exact h) h1
  have h3 := hc.mul h2
  refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds hlam] with l hl
    have hr : 0 < l * lam⁻¹ := mul_pos_of_neg_of_neg hl (inv_lt_zero.2 hlam)
    have hK : IsInteractionKernel fun z => 1 / 2 * bondKernel ε R z + (l * lam⁻¹ - 1 / 2) * bondKernel ε R z := by
      simpa only [← add_mul, add_sub_cancel] using isInteractionKernel_mul hq hr.le
    change cutChi ε ⊤ l R = l * lam⁻¹ * P (l * lam⁻¹ - 1 / 2)
    rw [cutChi, ReplicaWords.toReal_susceptibility (hgb l hl) (hJ l), hP, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    have h4 := twoPoint_scale hb (neg_pos.2 hl) hK (hJ l) (fun x hx => by
      rw [← bondKernel_eq_interactionKernel ε l R hx]
      field_simp [hlam.ne]
      ring) z
    change twoPoint (freeState ⊤ (-l) (interactionKernel ε l (cutKernel ε R)) 0) z = _
    refine mul_left_cancel₀ hb.ne' (h4.trans ?_)
    generalize twoPoint (freeState ⊤ (-lam) _ 0) z = t
    have h5 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne
    linear_combination (l * t) * h5
  · change lam⁻¹ * P (lam * lam⁻¹ - 1 / 2) + lam * lam⁻¹ * _ = _
    rw [e2, hP0, mul_inv_cancel₀ hlam.ne]
    ring

/-- "In the Ising model `Q(0)` does not matter" (line 2383): `𝒯(0) = 0`. -/
theorem pairSum_zero_ising (hp : IsFlowParam ε ⊤ lam) (hR : 0 < R) (hχ : cutSusceptibility ε ⊤ lam R < ⊤) : pairSum ε ⊤ lam R 0 = 0 := by
  have h0 (x : Site) : (0 : ℝ) ≤ if x = 0 then 1 else 0 := by split_ifs <;> norm_num
  have h1 := (insertedChi_eq_sum hp hR hχ (Q := fun x => if x = 0 then 1 else 0) h0 (fun x => by simp only [neg_eq_zero]) (hasSum_ite_eq (0 : Site) (1 : ℝ)).summable).2
  simp only [ite_mul, one_mul, zero_mul, tsum_ite_eq] at h1
  rw [← h1, insertedChi]
  have h2 : perturbedChi ε ⊤ lam R (fun x => if x = 0 then 1 else 0) = fun _ => cutChi ε ⊤ lam R := by
    funext s
    have h3 : latticeLaw ε ⊤ lam (insertedCutoff ε R s fun x => if x = 0 then 1 else 0) 0 = latticeLaw ε ⊤ lam (cutKernel ε R) 0 :=
      freeState_congr_offDiag (hp.2.2.2 rfl) fun x hx => by simp [interactionKernel, insertedCutoff, hx]
    rw [perturbedChi, cutChi, susceptibility, cutSusceptibility, susceptibility, h3]
  rw [h2]
  exact (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (cutChi ε ⊤ lam R)).derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)

end Phi44Eps.Proofs.InsertionMass
