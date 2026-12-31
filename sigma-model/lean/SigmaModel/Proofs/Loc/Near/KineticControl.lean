module

public import SigmaModel.Proofs.Loc.Near.KineticJets
public import SigmaModel.Proofs.Loc.Near.Ambient
import Mathlib.Tactic.Linarith

/-! The crude kinetic bound and the weighted kinetic tail for `LocDerivativeNear`
(L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

omit [Fintype G] in
open Classical in
theorem chord_restriction_zero (S : Finset G) (e : EdgeOf G)
    (h : e.1 ∉ S ∧ T.tip e ∉ S) :
    (chordMap (n := n) T e).comp (supportMap S) = 0 := by
  ext v
  simp [chordMap, h.1, h.2]

open Classical in
theorem chord_restriction_sum (S : Finset G) :
    ∑ e : EdgeOf G, ‖(chordMap (n := n) T e).comp (supportMap S)‖ ≤ 8 * S.card := by
  let A := nearbyEdges T S 0
  have hoff (e : EdgeOf G) (he : e ∉ A) : e.1 ∉ S ∧ T.tip e ∉ S := by
    refine ⟨fun h => he ((mem_nearbyEdges T).mpr ⟨e.1, h, ?_⟩),
      fun h => he ((mem_nearbyEdges T).mpr ⟨T.tip e, h, ?_⟩)⟩
    · simp [ObsLoads.graphDist_self]
    · simp [ObsLoads.graphDist_self]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun e _ he => by
    rw [chord_restriction_zero T S e (hoff e he), norm_zero])]
  have hA : (A.card : ℝ) ≤ 4 * S.card := by
    have h := nearbyEdges_card T S 0
    have h' : A.card ≤ 4 * S.card := by simpa [A, mul_comm] using h
    exact_mod_cast h'
  calc
    _ ≤ ∑ _e ∈ A, 2 := Finset.sum_le_sum fun e _ =>
      ((chordMap T e).opNorm_comp_le _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (supportMap_norm S)).trans (norm_chordMap T e))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith

open Classical in
theorem kinetic_word_jet (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] {n L : ℕ} [NeZero L]
      (T : Periods G) {φ : ℝ → ℝ} {C_L : ℝ} {K : StepGeometry} (_hK : K.IsValid φ L C_L)
      (α γ : EdgeOf G → ℝ) (i : ℕ) (q : Config G n) (word : LocWord G n)
      (_hw : word.IsUnit) (_hlen : word.length = r) (S : Finset G)
      (_hS : ∀ c ∈ word, c.1 ∈ S),
      let E := fun p : Config G n => kineticQuadratic T α γ K i S q (Bg.ambientConfig p)
      |locWordDeriv word E q| ≤
        C * ((∑ e, |α e| * ‖(chordMap (n := n) T e).comp (supportMap S)‖) +
        C_L * (∑ e, |γ e| * ‖(rootMap (n := n) T K i e).comp (supportMap S)‖)) := by
  obtain ⟨C, hC, hword⟩ := Bg.RotWordAmbient.proof r hr
  refine ⟨C * (2 : ℝ) ^ (r + 1), by positivity, ?_⟩
  intro G _ _ n L _ T φ CL K hK α γ i q w hw hl S _ E
  let f := kineticQuadratic (n := n) T α γ K i S q
  have hCL : 0 ≤ CL := by simpa using hK.bound i 0 ∅
  let N := (∑ e, |α e| * ‖(chordMap (n := n) T e).comp (supportMap S)‖) +
    CL * (∑ e, |γ e| * ‖(rootMap (n := n) T K i e).comp (supportMap S)‖)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hf := kineticQuadratic_smooth T α γ K i S q
  have hj (j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
      ‖iteratedFDeriv ℝ j f (Bg.ambientConfig q)‖ ≤ (2 : ℝ) ^ (r + 1) * N := by
    refine (kineticQuadratic_jet T hK α γ i S q j hj).trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j + 1 ≤ r + 1 by omega)) hN
    convert hh using 1
    dsimp [N]
    rw [pow_succ]
    ring
  rw [ambient_word_jet w hw q E f (fun _ => rfl)
    (hf.contDiffAt.of_le (by simp)), ← Real.norm_eq_abs]
  exact (hword n f q _ (hf.contDiffAt.of_le (by simp)) hj w hl
    (fun c hc => (hw c hc).2)).trans_eq (by dsimp [N]; ring)

end SigmaModel.LocNear
