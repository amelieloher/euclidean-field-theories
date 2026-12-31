module

public import SigmaModel.Proofs.Lift.CopyMatrices.Labels
public import SigmaModel.Proofs.Lift.CopyMatrices.Fields

/-!
# Entry majorants for the full and first-copy error products

LiftCopyMatrices, L4158–L4164.
-/

public section

namespace SigmaModel.LiftCopyProof

open scoped Matrix

noncomputable section

variable {X : TorusChain} {n L : ℕ}

/-- The deterministic site majorants dominate the full matrix, the copied tail,
and their difference, simultaneously for every spin realization. -/
theorem entry_bounds {φ : ℝ → ℝ} {i m : ℕ} {ρ H₀ : ℝ} (hL : 0 < L)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH : 0 ≤ H₀)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) (i+(m+1)))
    (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n)
    (hU : ∀ j ∈ Finset.Ico i (i+(m+1)), LiftStepMajorized X (ordinaryGrid φ L) j
      (U j) ρ H₀)
    {Ω : Type} (q : ∀ j, Ω → Config (X.Grp j) n) :
    let k := i+(m+1)
    let r := (Fintype.card (Bg.RotPlane n) + 1 : ℝ)*(1+2*H₀/(1-ρ))
    let s := (Fintype.card (Bg.RotPlane n) + 1 : ℝ)*(2*H₀)*ρ^m
    let N := (L : ℝ)^(2*(m+1))
    let V := fun ω j => U j (q j ω) (q (j+1) ω)
    ∃ (K D : LiftLabel (X.Grp i) n → LiftLabel (X.Grp k) n → ℝ),
      Mass K r (r*N) ∧ Mass D s (s*N) ∧
      ∀ ω x y, |X.liftProduct (V ω) i (m+1) x y| ≤ K x y ∧
        |X.liftTailCopy (fun _ => ordinaryGrid φ L) (V ω) i m x y| ≤ K x y ∧
        |X.liftProduct (V ω) i (m+1) x y -
          X.liftTailCopy (fun _ => ordinaryGrid φ L) (V ω) i m x y| ≤ D x y := by
  classical
  dsimp only
  let k := i+(m+1)
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hi : i < k := by omega
  have steps (j : ℕ) (hij : i ≤ j) (hjk : j < k) :
      Nonempty (StepBounds U φ L k j ρ H₀) :=
    stepBounds_exists hjk (hU j (Finset.mem_Ico.mpr ⟨hij,hjk⟩))
  obtain ⟨S⟩ := steps i le_rfl hi
  obtain ⟨P⟩ := bounds_exists (k := k) hL hρ hρ' hX (by omega : i+1 ≤ k)
    (fun j hj hj' => steps j (by omega) hj')
  have hs : 0 ≤ 2*ρ^(k-(i+1)) := by positivity
  let Q := Bounds.extend hL hX hi S P hs
  let K := Q.site
  let D := S.H.mul P.grad hs
  let c := (Fintype.card (Bg.RotPlane n) + 1 : ℝ)
  have hc : 0 ≤ c := by positivity
  have hKm : Mass (fun (x : LiftLabel (X.Grp i) n) (y : LiftLabel (X.Grp k) n) =>
      K.val x.1 y.1) (c*(1+2*H₀/(1-ρ))) (c*(1+2*H₀/(1-ρ))*(L : ℝ)^(2*(m+1))) := by
    have hb : budget ρ H₀ (k-(i+1)) + H₀*(2*ρ^(k-(i+1))) =
        budget ρ H₀ (k-i) := by rw [← budget_succ hρ', show k-(i+1)+1 = k-i by omega]
    have hp : ρ^(k-i) ≤ 1 := pow_le_one₀ hρ hρ'.le
    have hK := tagged_mass (n := n) (by rw [hb]; unfold budget; positivity)
      hL hX hi.le K
    have hR := mul_le_mul_of_nonneg_left (budget_le hρ hρ' hH (k-i)) hc
    apply hK.weaken
    · rw [hb]; exact hR
    · rw [hb, show k-i = m+1 by omega]
      have hR' := hR
      rw [show k-i = m+1 by omega] at hR'
      exact mul_le_mul_of_nonneg_right hR' (by positivity)
  have hDm := tagged_mass (n := n) (by positivity : 0 ≤ H₀*(2*ρ^(k-(i+1)))) hL hX hi.le D
  have hDm' : Mass (fun (x : LiftLabel (X.Grp i) n) (y : LiftLabel (X.Grp k) n) =>
      D.val x.1 y.1) (c*(2*H₀)*ρ^m) (c*(2*H₀)*ρ^m*(L : ℝ)^(2*(m+1))) := by
    apply hDm.weaken
    · change c*(H₀*(2*ρ^(k-(i+1)))) ≤ c*(2*H₀)*ρ^m
      rw [show k-(i+1) = m by omega]
      exact le_of_eq (by ring)
    · change c*(H₀*(2*ρ^(k-(i+1))))*(L : ℝ)^(2*(k-i)) ≤
        c*(2*H₀)*ρ^m*(L : ℝ)^(2*(m+1))
      rw [show k-(i+1) = m by omega, show k-i = m+1 by omega]
      exact le_of_eq (by ring)
  refine ⟨_, _, hKm, hDm', ?_⟩
  intro ω x y
  let V := fun j => U j (q j ω) (q (j+1) ω)
  obtain ⟨B,hBk,hB⟩ := exists_fields V k (Pi.single y (1 : ℝ))
  let F : Field U k :=
    ⟨fun j => q j ω, B, y.1, hB, fun z => by rw [hBk]; exact basis_norm y z⟩
  let p := (X.per i).blockOf (g i) (X.per (i+1)) x.1
  have full : X.liftProduct V i (m+1) x y = B i x := by
    rw [← matrix_basis (X.liftProduct V i (m+1)) x y, ← hBk]
    exact congrFun (product_field V B hB i (m+1) le_rfl) x
  have tail : X.liftTailCopy g V i m x y = B (i+1) (p,x.2) := by
    rw [← matrix_basis (X.liftTailCopy g V i m) x y, ← hBk]
    exact tail_field V g B hB i m le_rfl x
  change |X.liftProduct V i (m+1) x y| ≤ K.val x.1 y.1 ∧
    |X.liftTailCopy g V i m x y| ≤ K.val x.1 y.1 ∧
    |X.liftProduct V i (m+1) x y-X.liftTailCopy g V i m x y| ≤ D.val x.1 y.1
  rw [full, tail]
  refine ⟨(coord_le _ _).trans (Q.site_le F x.1), ?_,
    (coord_diff_le _ _ _ _).trans (Bounds.error_le S P hs F x.1)⟩
  exact (coord_le (B (i+1)) (p,x.2)).trans
    ((P.site_le F p).trans (le_add_of_nonneg_right (D.nonneg x.1 y.1)))

end
end SigmaModel.LiftCopyProof
