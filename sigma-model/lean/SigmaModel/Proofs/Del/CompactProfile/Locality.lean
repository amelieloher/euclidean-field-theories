module

public import SigmaModel.Proofs.Del.CompactProfile.Profile
public import SigmaModel.Proofs.Stiff.TerminalInput.Increment
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import SigmaModel.Proofs.Cal.ForwardCompose.Regions

/-!
# Restoring the exterior for DelCompactProfileEnergy, P2:L3990–3992
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Compact Del Sampling

noncomputable section

variable {R : ℕ} [NeZero R]

structure Patch (R : ℕ) [NeZero R] where
  ψ : ℝ → ℝ
  frame : Sph 3 → Sph 3
  frame_ok : Del.IsFrame frame
  u : ℝ
  scale : ℝ
  scale_one : 1 ≤ scale
  scale_le_radius : scale ≤ u
  p : Site R R
  offset : E2
  offset_le : ‖offset‖ ≤ 1
  side_large : 100 * (u + 1) < (R : ℝ)
  b : Sph 3
  phase : Sph 2
  sign : Fin 2
  A : ℝ
  A_pos : 0 < A
  unit : ∀ z, ‖insertionProfile ψ u scale (ContinuousLinearEquiv.refl ℝ E2) z‖ = 1
  exterior : ∀ z, 2 * u ≤ ‖z‖ →
    insertionProfile ψ u scale (ContinuousLinearEquiv.refl ℝ E2) z = EuclideanSpace.single 2 1
  lip : ∀ x y, ‖insertionProfile ψ u scale (ContinuousLinearEquiv.refl ℝ E2) x -
    insertionProfile ψ u scale (ContinuousLinearEquiv.refl ℝ E2) y‖ ≤
      A / scale * ‖x - y‖

namespace Patch

variable (P : Patch R)

@[expose] def insert (q : Spins R 3) : Spins R 3 :=
  exactInsert P.ψ P.u P.scale P.frame P.p P.offset P.b P.phase P.sign q

@[expose] def centreSet : Finset (Site R R) := changedDisk P.p P.offset P.u

@[expose] def flat : Spins R 3 := fun _ => P.b

@[expose] def profile := insertionProfile P.ψ P.u P.scale (ContinuousLinearEquiv.refl ℝ E2)

theorem insert_off (q : Spins R 3) {x : Site R R} (hx : x ∉ P.centreSet) :
    P.insert q x = q x :=
    exactInsert_off (frame := P.frame) P.ψ P.u P.scale P.p P.offset P.b P.phase P.sign q hx

theorem insert_flat_read (x : Site R R) :
    (P.insert P.flat x : Amb 3) =
      profileFrame P.frame_ok P.b P.phase P.sign (P.profile (faceOffset P.p x - P.offset)) :=
  exactInsert_read P.frame_ok P.ψ P.u P.scale P.p P.offset P.b P.phase P.sign
    P.unit P.exterior P.flat (Or.inr rfl)

theorem insert_agree {q : Spins R 3} {x : Site R R} (hx : q x = P.b) :
    P.insert q x = P.insert P.flat x := by
  by_cases h : x ∈ P.centreSet
  · apply Subtype.ext
    exact (exactInsert_on P.frame_ok P.ψ P.u P.scale P.p P.offset P.b P.phase P.sign
      P.unit q h).trans
      (P.insert_flat_read x).symm
  · rw [P.insert_off q h, P.insert_off P.flat h, hx]
    rfl

theorem flat_chords (x y : Site R R) :
    ‖(P.insert P.flat x : Amb 3) - P.insert P.flat y‖ ≤
      (P.A + 2) / P.scale * siteDist x y := by
  have hu : 1 ≤ P.u := P.scale_one.trans P.scale_le_radius
  have hs : 0 < P.scale := by linarith [P.scale_one]
  have H (x y : Site R R) (hx : x ∈ P.centreSet) :
      ‖(P.insert P.flat x : Amb 3) - P.insert P.flat y‖ ≤
        (P.A + 2) / P.scale * siteDist x y := by
    by_cases hd : (siteDist x y : ℝ) ≤ P.u+1
    · have hh := (changedDisk_near P.side_large hu P.offset_le hx hd).1
      rw [P.insert_flat_read x, P.insert_flat_read y, ← map_sub, LinearIsometry.norm_map]
      refine (P.lip _ _).trans
        ((mul_le_mul_of_nonneg_left hh (div_nonneg P.A_pos.le hs.le)).trans ?_)
      gcongr
      linarith [P.A_pos]
    · have hdist : P.scale ≤ siteDist x y := by linarith [P.scale_le_radius]
      calc
        _ ≤ 2 := by
          simpa [one_add_one_eq_two] using
            norm_sub_le (P.insert P.flat x : Amb 3) (P.insert P.flat y : Amb 3)
        _ ≤ (P.A + 2) / P.scale * P.scale := by rw [div_mul_cancel₀ _ hs.ne']; linarith [P.A_pos]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by have := P.A_pos; positivity)
  by_cases hx : x ∈ P.centreSet
  · exact H x y hx
  by_cases hy : y ∈ P.centreSet
  · rw [norm_sub_rev, Bg.PathGeometry.dist_comm]
    exact H y x hy
  · rw [P.insert_off _ hx, P.insert_off _ hy]
    change ‖(P.b : Amb 3) - P.b‖ ≤ _
    rw [sub_self, norm_zero]
    have := P.A_pos
    positivity

theorem small_bond_chords {q : Spins R 3}
    (hflat : ∀ x, ‖faceOffset P.p x - P.offset‖ ≤ 4*P.u → q x = P.b)
    (e : Bond R) (he : e.1 ∈ P.centreSet ∨ e.tip ∈ P.centreSet) :
    chord q e = 0 ∧ chord (P.insert q) e = chord (P.insert P.flat) e := by
  have hu : 1 ≤ P.u := P.scale_one.trans P.scale_le_radius
  have h0 : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have h (x y : Site R R) (hx : x ∈ P.centreSet) (hd : siteDist x y ≤ 1) :
      q x = P.b ∧ q y = P.b := by
    have hd' : (siteDist x y : ℝ) ≤ P.u+1 := by
      have hd'' : (siteDist x y : ℝ) ≤ 1 := by exact_mod_cast hd
      linarith
    refine ⟨hflat x (by linarith [(mem_changedDisk.mp hx)]), ?_⟩
    exact hflat y (changedDisk_near P.side_large hu P.offset_le hx hd').2
  have ⟨ha, hb⟩ : q e.1 = P.b ∧ q e.tip = P.b := by
    rcases he with hx | hy
    · exact h _ _ hx h0
    · exact (h _ _ hy (by rwa [Bg.PathGeometry.dist_comm])).symm
  simp [chord, ha, hb, P.insert_agree ha, P.insert_agree hb]

theorem flat_bond_chord (e : Bond R) :
    chord (P.insert P.flat) e ≤ (P.A+2)/P.scale := by
  have h : (siteDist e.1 e.tip : ℝ) ≤ 1 := by exact_mod_cast Bg.PathGeometry.dist_step_le e
  exact (P.flat_chords e.1 e.tip).trans (by
    have := P.A_pos
    have := P.scale_one
    simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ (P.A+2)/P.scale by positivity))

theorem restore_exterior {t : Tests} {U : Spins R 3 → ℝ} {s₀ : ℕ} {rate : ℝ}
    (hInc : IncrementMatch true t.τ 1 rate s₀ U U) {q : Spins R 3}
    (hq : q ∈ chart t.τ)
    (hflat : ∀ x, ‖faceOffset P.p x - P.offset‖ ≤ 4*P.u → q x = P.b)
    (hs : s₀ ≤ ⌈P.scale⌉₊) (hτ : 0 < t.τ) (hδ : 0 < t.δ)
    (hc : (P.A+2)/P.scale < t.τ) (hpen : ((P.A+2)/P.scale)^2/2 ≤ t.δ) :
    |(spinEnergy t U (P.insert q) - spinEnergy t U q) -
        (U (P.insert P.flat) - U P.flat)| ≤
      (P.centreSet.card : ℝ) * Real.exp (-rate * ⌈P.scale⌉₊) := by
  have hnear (x : Site R R) (hx : x ∈ neighbourhood P.centreSet ⌈P.scale⌉₊) : q x = P.b := by
    obtain ⟨y, hy, hxy⟩ := CalForwardCompose.mem_neighbourhood.mp hx
    rw [Bg.PathGeometry.dist_comm] at hxy
    have hh : (siteDist y x : ℝ) ≤ P.u+1 :=
      (Nat.cast_le.mpr hxy).trans (by
        linarith [Nat.ceil_lt_add_one (show 0 ≤ P.scale by linarith [P.scale_one]),
          P.scale_le_radius])
    exact hflat x (changedDisk_near P.side_large (P.scale_one.trans P.scale_le_radius)
      P.offset_le hy hh).2
  have hsame (e : Bond R) (h : ¬(e.1 ∈ P.centreSet ∨ e.tip ∈ P.centreSet)) :
      chord (P.insert q) e = chord q e := by
    rw [not_or] at h
    simp [chord, P.insert_off q h.1, P.insert_off q h.2]
  have hv : P.insert q ∈ chart t.τ := by
    intro e
    by_cases he : e.1 ∈ P.centreSet ∨ e.tip ∈ P.centreSet
    · rw [(P.small_bond_chords hflat e he).2]
      exact (P.flat_bond_chord e).trans_lt hc
    · rw [hsame e he]; exact hq e
  have hV : t.V (P.insert q) = t.V q := by
    unfold Tests.V
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.1 ∈ P.centreSet ∨ e.tip ∈ P.centreSet
    · obtain ⟨h₁, h₂⟩ := P.small_bond_chords hflat e he
      rw [h₁, h₂, penalty_zero t hδ (by simpa using hδ.le : (0 : ℝ)^2/2 ≤ t.δ)]
      apply penalty_zero t hδ
      have hh := pow_le_pow_left₀ (norm_nonneg ((P.insert P.flat e.1 : Amb 3) -
        P.insert P.flat e.tip)) (P.flat_bond_chord e) 2
      change chord (P.insert P.flat) e ^ 2 ≤ _ at hh
      linarith
    · rw [hsame e he]
  have h := TerminalHistoryInput.incrementMatch_identity hInc P.centreSet hs
    hq hv (fun _ => by simpa [flat, chord] using hτ) (fun e => (P.flat_bond_chord e).trans_lt hc)
    (fun x hx => (P.insert_off q hx).symm) (fun x hx => (P.insert_off P.flat hx).symm)
    hnear (fun x hx => P.insert_agree (hnear x hx))
  unfold spinEnergy
  rw [hV, add_sub_add_right_eq_sub]
  simpa using h

end Patch

end
end SigmaModel.DelCompactProfileEnergy
