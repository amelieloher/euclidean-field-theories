module

public import SigmaModel.Statements.JoinCont.Isolation
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Target isometries for `JoinContContract`
Preserve the energy and transport the joining chain back to its original frame
(P2:L4094–4100, L4152–4154, C3–C4).

-/

public section

open Set

namespace SigmaModel.JoinContContract

/-- Composition with an isometry of the target. -/
theorem density_isometry (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (v : JoinContField) (x : E2) :
    insertionEnergyDensity (fun x => O (v x)) x = insertionEnergyDensity v x := by
  unfold insertionEnergyDensity
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : fderiv ℝ (fun x => O (v x)) x =
      (O : Amb 3 →L[ℝ] Amb 3).comp (fderiv ℝ v x) := O.comp_fderiv
  rw [this]; simp

theorem energy_isometry (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (v : JoinContField) (S : Set E2) :
    joinContEnergy (fun x => O (v x)) S = joinContEnergy v S := by
  unfold joinContEnergy; simp only [density_isometry]

theorem regular_isometry (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) {R : ℝ} {v : JoinContField}
    (h : JoinContRegular R v) : JoinContRegular R (fun x => O (v x)) :=
  ⟨O.contDiff.comp_contDiffOn h.1, fun x hx => by simpa using h.2 x hx⟩

private theorem homotopy_isometry (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) {R H : ℝ} {S : Set E2} {v w p}
    (h : JoinContHomotopy R S H v w p) :
    JoinContHomotopy R S H (fun x => O (v x)) (fun x => O (w x))
      (fun t x => O (p t x)) := by
  obtain ⟨p0, p1, hp, cp, dp, K, hK, lp⟩ := h
  refine ⟨by simp [p0], by simp [p1],
    fun t ht => ⟨regular_isometry O (hp t ht).1, fun x hx => ?_, ?_⟩,
    O.continuous.comp_continuousOn cp, ?_, K, hK, fun s hs t ht x hx => ?_⟩
  · simp [(hp t ht).2.1 hx]
  · rw [energy_isometry]; exact (hp t ht).2.2
  · have : ∀ tx : ℝ × E2, fderiv ℝ (fun x => O (p tx.1 x)) tx.2 =
        (O : Amb 3 →L[ℝ] Amb 3).comp (fderiv ℝ (p tx.1) tx.2) := fun tx => O.comp_fderiv
    simp only [this]
    exact continuousOn_const.clm_comp dp
  · rw [← map_sub, O.norm_map]; exact lp s hs t ht x hx

private theorem insertion_isometry (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) {ψ : ℝ → ℝ} {D R : ℝ} {S : Set E2}
    {v w : JoinContField} (h : JoinContInsertion ψ D R S v w) :
    JoinContInsertion ψ D R S (fun x => O (v x)) (fun x => O (w x)) := by
  obtain ⟨z, t, d, A, P, hpos, hd, hd₁, hz, hS, hp, heq, he⟩ := h
  refine ⟨z, t, d, A, P.trans O, hpos, hd, hd₁, hz, hS, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simp [(hp x hx).1, (hp x hx).2]
  · simp [heq hx]
  · rw [energy_isometry, energy_isometry]; exact he

theorem chain_isometry (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) {ψ : ℝ → ℝ} {D R H : ℝ} {S : Set E2}
    {v w : JoinContField} {n : ℕ} (h : JoinContChain ψ D R S H n v w) :
    JoinContChain ψ D R S H n (fun x => O (v x)) (fun x => O (w x)) := by
  induction h with
  | refl hv he => exact .refl (regular_isometry O hv) (by rwa [energy_isometry])
  | hom p hp => exact .hom _ (homotopy_isometry O hp)
  | jump hv hw he he' hp =>
    exact .jump (regular_isometry O hv) (regular_isometry O hw)
      (by rwa [energy_isometry]) (by rwa [energy_isometry])
      (hp.imp (insertion_isometry O) (insertion_isometry O))
  | trans _ _ ih ih' => exact .trans ih ih'

end SigmaModel.JoinContContract
