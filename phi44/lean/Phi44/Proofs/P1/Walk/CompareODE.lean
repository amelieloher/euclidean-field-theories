module

public import Phi44.Statements.Foundations.P1b.Walk
public import Phi44.Proofs.P1.Walk.Adjacency
import Phi44.Proofs.P1.Walk.Comparison

/-! The derivative of the mass discrepancy with an interior comparison region. -/

@[expose] public noncomputable section

open Set

namespace Phi44.Proofs.Walk

/-- Count absolute discrepancies inside the comparison set and both masses outside it. -/
def discrepancy {I : Type*} [DecidableEq I] (S : Finset I) (u v : I → ℝ) (x : I) : ℝ :=
  if x ∈ S then |u x - v x| else u x + v x

/-- Flux through the edges leaving the comparison set, indexed by their exterior endpoints. -/
def exteriorFlux {L : ℕ} [NeZero L] (S : Finset (TorusSite L)) (v : TorusField L) : ℝ :=
  ∑ x, if x ∈ S then 0 else
    ∑ d, if x + torusStep L d ∈ S then v (x + torusStep L d) else 0

private theorem abs_deriv_le {w w' a c e s : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivWithinAt f w' (Ici s) s) (hw : f s = w) (hd : w' = e + c * w)
    (he : |e| ≤ a) :
    ∃ d, HasDerivWithinAt (fun r => |f r|) d (Ici s) s ∧ d ≤ a + c * |w| := by
  refine ⟨_, abs_right_deriv hf, ?_⟩
  rw [hw, hd]
  rcases lt_trichotomy w 0 with hn | hz | hp
  · rw [ite_eq_right (not_lt_of_gt hn), ite_eq_left hn, abs_of_neg hn]
    linarith only [neg_le_abs e, he]
  · simpa [hz] using he
  · rw [ite_eq_left hp, abs_of_pos hp]
    linarith only [le_abs_self e, he]

theorem discrepancy_deriv {L : ℕ} [NeZero L] (S : Finset (TorusSite L))
    (u v du dv V W : ℝ → TorusField L) {a s : ℝ} (hs : 0 ≤ s)
    (hu : ∀ x, 0 ≤ u s x) (hv : ∀ x, 0 ≤ v s x)
    (hV : ∀ x, -V s x ≤ a) (hW : ∀ x, -W s x ≤ a)
    (hud : ∀ x, HasDerivWithinAt (fun r => u r x) (du s x) (Ici 0) s)
    (hvd : ∀ x, HasDerivWithinAt (fun r => v r x) (dv s x) (Ici 0) s)
    (hu_eq : ∀ x, du s x = (∑ d, u s (x + torusStep L d)) - (8 + V s x) * u s x)
    (hv_le : ∀ x, dv s x ≤ (∑ d, v s (x + torusStep L d)) - (8 + W s x) * v s x)
    (hv_eq : ∀ x ∈ S, dv s x = (∑ d, v s (x + torusStep L d)) - (8 + W s x) * v s x) :
    ∃ D, HasDerivWithinAt (fun r => ∑ x, discrepancy S (u r) (v r) x) D (Ici s) s ∧
      D ≤ a * (∑ x, discrepancy S (u s) (v s) x) +
        (∑ x ∈ S, |V s x - W s x| * v s x) + 2 * exteriorFlux S (v s) := by
  classical
  let F (r : ℝ) (x : TorusSite L) := discrepancy S (u r) (v r) x
  let G (x : TorusSite L) := (∑ d, F s (x + torusStep L d)) + (a - 8) * F s x
  let Q (x : TorusSite L) := if x ∈ S then |V s x - W s x| * v s x else
    2 * ∑ d, if x + torusStep L d ∈ S then v s (x + torusStep L d) else 0
  have hsum (x : TorusSite L) : |u s x - v s x| ≤ F s x := by
    by_cases hx : x ∈ S
    · simp [F, discrepancy, hx]
    · simpa [F, discrepancy, hx, abs_of_nonneg (hu x), abs_of_nonneg (hv x)] using
        abs_sub (u s x) (v s x)
  have heach (x : TorusSite L) : ∃ d,
      HasDerivWithinAt (fun r => F r x) d (Ici s) s ∧ d ≤ G x + Q x := by
    have hu' := (hud x).mono (Ici_subset_Ici.mpr hs)
    have hv' := (hvd x).mono (Ici_subset_Ici.mpr hs)
    by_cases hx : x ∈ S
    · let E := (∑ d, (u s (x + torusStep L d) - v s (x + torusStep L d))) -
        (V s x - W s x) * v s x
      have hh : du s x - dv s x = E + (-(8 + V s x)) * (u s x - v s x) := by
        rw [hu_eq x, hv_eq x hx]
        dsimp [E]
        rw [Finset.sum_sub_distrib]
        ring
      have hE : |E| ≤ (∑ d, F s (x + torusStep L d)) + |V s x - W s x| * v s x := by
        calc
          _ ≤ |∑ d, (u s (x + torusStep L d) - v s (x + torusStep L d))| +
                |(V s x - W s x) * v s x| := abs_sub _ _
          _ ≤ _ := by
            rw [abs_mul, abs_of_nonneg (hv x)]
            exact add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun d _ => hsum _)) le_rfl
      obtain ⟨d, hd, hle⟩ := abs_deriv_le (hu'.sub hv') rfl hh hE
      refine ⟨d, ?_, ?_⟩
      · simpa only [F, discrepancy, ite_eq_left hx, Pi.sub_apply] using hd
      · have hm := mul_le_mul_of_nonneg_right
          (show -(8 + V s x) ≤ a - 8 by linarith only [hV x]) (abs_nonneg (u s x - v s x))
        change d ≤ (∑ d, F s (x + torusStep L d)) + |V s x - W s x| * v s x +
          -(8 + V s x) * |u s x - v s x| at hle
        simp only [G, Q, show F s x = |u s x - v s x| by simp [F, discrepancy, hx], ite_eq_left hx]
        linarith only [hle, hm]
    · refine ⟨du s x + dv s x, ?_, ?_⟩
      · simp only [F, discrepancy, ite_eq_right hx]
        exact hu'.add hv'
      · have hneighbors :
            (∑ d, u s (x + torusStep L d)) + (∑ d, v s (x + torusStep L d)) ≤
              (∑ d, F s (x + torusStep L d)) +
                2 * ∑ d, if x + torusStep L d ∈ S then v s (x + torusStep L d) else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro d _
          let y := x + torusStep L d
          change u s y + v s y ≤ F s y + 2 * (if y ∈ S then v s y else 0)
          by_cases hy : y ∈ S
          · simp only [F, discrepancy, ite_eq_left hy]
            linarith only [le_abs_self (u s y - v s y)]
          · simp [F, discrepancy, hy]
        have hpotU := mul_le_mul_of_nonneg_right (show -(8 + V s x) ≤ a - 8 by
          linarith only [hV x]) (hu x)
        have hpotV := mul_le_mul_of_nonneg_right (show -(8 + W s x) ≤ a - 8 by
          linarith only [hW x]) (hv x)
        simp only [G, Q, show F s x = u s x + v s x by simp [F, discrepancy, hx], ite_eq_right hx]
        linarith only [hu_eq x, hv_le x, hneighbors, hpotU, hpotV]
  choose d hd hle using heach
  refine ⟨∑ x, d x, HasDerivWithinAt.fun_sum fun x _ => hd x, ?_⟩
  refine (Finset.sum_le_sum fun x _ => hle x).trans_eq ?_
  have hG : ∑ x, G x = a * ∑ x, F s x := by
    simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset Direction))]
    simp_rw [torus_sum_step L]
    simp [Direction]
    ring
  have hQ : ∑ x, Q x = (∑ x ∈ S, |V s x - W s x| * v s x) + 2 * exteriorFlux S (v s) := by
    have hsplit (x : TorusSite L) : Q x = (if x ∈ S then |V s x - W s x| * v s x else 0) +
        2 * (if x ∈ S then 0 else ∑ d, if x + torusStep L d ∈ S then v s (x + torusStep L d) else 0) := by
      by_cases hx : x ∈ S <;> simp [Q, hx]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  rw [Finset.sum_add_distrib, hG, hQ, add_assoc]

theorem exteriorFlux_eq {L : ℕ} [NeZero L] (S : Finset (TorusSite L)) (v : TorusField L) :
    exteriorFlux S v = ∑ x ∈ S, ∑ d, if x + torusStep L d ∉ S then v x else 0 := by
  classical
  have hsplit (x : TorusSite L) : (if x ∈ S then 0 else
      ∑ d, if x + torusStep L d ∈ S then v (x + torusStep L d) else 0) =
      ∑ d, if x + torusStep L d ∈ S then (if x ∉ S then v (x + torusStep L d) else 0) else 0 := by
    by_cases hx : x ∈ S <;> simp [hx]
  let e : Direction ≃ Direction :=
    ⟨fun d => (d.1, !d.2), fun d => (d.1, !d.2),
      fun d => by cases d; simp, fun d => by cases d; simp⟩
  let G (d : Direction) := ∑ x ∈ S, if x + torusStep L d ∉ S then v x else 0
  simp only [exteriorFlux, hsplit]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  calc
    _ = ∑ d, G (e d) := by
      apply Finset.sum_congr rfl
      intro d _
      let g (x : TorusSite L) :=
        if x ∈ S then (if x - torusStep L d ∉ S then v x else 0) else 0
      have h := torus_sum_step L d g
      simp only [g, add_sub_cancel_right] at h
      rw [h]
      simp only [G, e, Equiv.coe_fn_mk, torusStep_flip, ← sub_eq_add_neg]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := Equiv.sum_comp e G

end Phi44.Proofs.Walk
