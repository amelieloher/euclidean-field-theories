module

public import SigmaModel.Proofs.Join.Lattice.Energy
public import SigmaModel.Statements.Join.Potential
public import SigmaModel.Statements.Join.PathCalculus

/-!
# Finishing a near-constant region by short arcs, L2–L3 (P2:L4094–4125,
L4158–4368). The terminal potential controls each individual angle.
-/

public section

namespace SigmaModel.JoinLatticeProof

open Compact

theorem angle_bound_of_potential {p : ℕ} {Q : Finset (Site p p)}
    {q v : Config (Site p p) 3} {c : Sph 3} {lam I d : ℝ}
    {μ : Site p p → ℝ → ℝ} (hd : 0 < d)
    (hE : joinPotential Q c q v lam I 0 μ ≤ 1)
    (hfirst : 0 ≤ lam * (energyOn 1 Q v - energyOn 1 Q q + I))
    (hμ : ∀ y ∈ Q, 0 ≤ μ y 0) {x : Site p p} (hx : x ∈ Q)
    (hweight : μ x 0 = Real.pi / d) :
    InnerProductGeometry.angle (v x : Amb 3) (c : Amb 3) ≤ d := by
  unfold joinPotential at hE
  have h2 := Finset.single_le_sum
    (f := fun y => μ y 0 * Real.sqrt (joinDefect c (v y)))
    (fun y hy => mul_nonneg (hμ y hy) (Real.sqrt_nonneg _)) hx
  rw [hweight] at h2
  have h3 : Real.pi / d * Real.sqrt (joinDefect c (v x)) ≤ 1 := by linarith
  refine (angle_le_defect c (v x)).trans ?_
  have h4 : Real.pi / d * d = Real.pi := div_mul_cancel₀ _ hd.ne'
  calc
    Real.pi * Real.sqrt (joinDefect c (v x)) =
        (Real.pi / d * d) * Real.sqrt (joinDefect c (v x)) := by rw [h4]
    _ = d * (Real.pi / d * Real.sqrt (joinDefect c (v x))) := by ring
    _ ≤ d * 1 := mul_le_mul_of_nonneg_left h3 hd.le
    _ = d := mul_one d

/-- A path whose endpoint is near a constant on S can be extended by arcs
at a cost of at most eight times the cardinality of S times the angle bound. -/
theorem finish_to_constant (hs : JoinShortArcs.Stmt) (hc : JoinPathCalculus.Stmt)
    {p : ℕ} {Q P S : Finset (Site p p)} (hp : p = 0 ∨ 3 ≤ p)
    (hSP : S ⊆ P) (hPQ : P ⊆ Q)
    {q v : Config (Site p p) 3} {L h d H : ℝ} (c : Sph 3)
    (hpath : JoinPath Q P q v L h) (hd : 0 ≤ d)
    (hsmall : ∀ x ∈ S, InnerProductGeometry.angle (v x : Amb 3) (c : Amb 3) ≤ d)
    (hcost : h + 8 * S.card * d ≤ H) :
    ∃ w : Config (Site p p) 3,
      JoinPath Q P q w (L + d) H ∧ ∀ x ∈ S, w x = c := by
  classical
  let w : Config (Site p p) 3 := fun x => if x ∈ S then c else v x
  have harc := hs p Q S hp (hSP.trans hPQ) v w d hd
    (fun x hx => by simp [w, hx]) (fun x hx => by simpa [w, hx] using hsmall x hx)
  have hv := (path_end hpath).1
  have harc' : JoinPath Q P v w d H := by
    refine (hc p Q S v w w d d _ _).2.2 harc le_rfl ?_ P hSP
    have hmin := mul_le_mul_of_nonneg_left (min_le_right 1 d)
      (show 0 ≤ 8 * (S.card : ℝ) by positivity)
    linarith
  have hwide := (hc p Q P q v v L L h H).2.2 hpath le_rfl
    (by linarith [show 0 ≤ 8 * (S.card : ℝ) * d by positivity]) P (by rfl)
  exact ⟨w, (hc p Q P q v w L d H H).2.1 hwide harc', fun x hx => by simp [w, hx]⟩

end SigmaModel.JoinLatticeProof
