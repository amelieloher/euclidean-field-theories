module

public import SigmaModel.Defs.Join.Lattice
public import SigmaModel.Defs.Join.Variation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Local energy and angle estimates for L2–L4
P2:L4070–4074, L4158–4171, L4370–4372.

-/

public section

namespace SigmaModel.JoinLatticeProof

open Compact
open scoped RealInnerProductSpace

theorem mem_bondsMeeting {p : ℕ} {Q : Finset (Site p p)} {i : Fin 2} {x : Site p p} :
    x ∈ bondsMeeting Q i ↔ x ∈ Q ∨ x + step p p i ∈ Q := by
  simp only [bondsMeeting, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · right; simpa using hy
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, by simp⟩

theorem energy_transfer {p : ℕ} {P Q₀ Q : Finset (Site p p)} (h1 : P ⊆ Q₀) (h2 : Q₀ ⊆ Q)
    {v q : Config (Site p p) 3} (hv : ∀ x ∉ P, v x = q x) :
    energyOn 1 Q v - energyOn 1 Q q = energyOn 1 Q₀ v - energyOn 1 Q₀ q := by
  unfold energyOn
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_
  · rw [mem_bondsMeeting] at hx ⊢; exact hx.imp (fun h => h2 h) (fun h => h2 h)
  · rw [mem_bondsMeeting, not_or] at hx
    simp only [bondEnergy]
    rw [hv x (fun h => hx.1 (h1 h)), hv _ (fun h => hx.2 (h1 h)), sub_self]

theorem path_transfer {p : ℕ} {P Q₀ Q : Finset (Site p p)} (h1 : P ⊆ Q₀) (h2 : Q₀ ⊆ Q)
    {q v : Config (Site p p) 3} {l δ : ℝ} (h : JoinPath Q₀ P q v l (energyOn 1 Q₀ q + δ)) :
    JoinPath Q P q v l (energyOn 1 Q q + δ) := by
  obtain ⟨hl, f, f0, f1, fs, fa, fE⟩ := h
  refine ⟨hl, f, f0, f1, fs, fa, fun t ht => ?_⟩
  have := energy_transfer h1 h2 (fs t ht)
  linarith [fE t ht]

theorem path_end {p : ℕ} {P Q : Finset (Site p p)} {q v : Config (Site p p) 3} {l h : ℝ}
    (hp : JoinPath Q P q v l h) : energyOn 1 Q v ≤ h ∧ ∀ x ∉ P, v x = q x := by
  obtain ⟨hl, f, _, f1, fs, _, fE⟩ := hp
  exact ⟨f1 ▸ fE l ⟨hl, le_rfl⟩, fun x hx => by rw [← f1]; exact fs l ⟨hl, le_rfl⟩ x hx⟩

theorem bond_le_two {p : ℕ} (q : Config (Site p p) 3) (x : Site p p) (i : Fin 2) :
    0 ≤ bondEnergy 1 q x i ∧ bondEnergy 1 q x i ≤ 2 := by
  rw [joinBond_eq_bondEnergy, joinBond]
  have hx : ‖(q x : Amb 3)‖ = 1 := by simp
  have hy : ‖(q (x + step p p i) : Amb 3)‖ = 1 := by simp
  have := abs_real_inner_le_norm (q x : Amb 3) (q (x + step p p i) : Amb 3)
  rw [hx, hy, one_mul, abs_le] at this
  constructor <;> linarith [this.1, this.2]

theorem energy_bounds {p : ℕ} (Q : Finset (Site p p)) (q : Config (Site p p) 3) :
    0 ≤ energyOn 1 Q q ∧ energyOn 1 Q q ≤ 8 * Q.card := by
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => (bond_le_two q x i).1
  · unfold energyOn
    have : ∀ i : Fin 2, ∑ x ∈ bondsMeeting Q i, bondEnergy 1 q x i ≤ 4 * Q.card := by
      intro i
      refine (Finset.sum_le_card_nsmul _ _ 2 fun x _ => (bond_le_two q x i).2).trans ?_
      have hc : (bondsMeeting Q i).card ≤ 2 * Q.card := by
        refine (Finset.card_union_le _ _).trans ?_
        have := Finset.card_image_le (s := Q) (f := fun x => x - step p p i)
        omega
      have hc' : ((bondsMeeting Q i).card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hc
      rw [nsmul_eq_mul]; linarith
    rw [Fin.sum_univ_two]; linarith [this 0, this 1]

theorem defect_bounds (c w : Sph 3) : 0 ≤ joinDefect c w ∧ joinDefect c w ≤ 2 := by
  rw [joinDefect, joinBond]
  have hx : ‖(c : Amb 3)‖ = 1 := by simp
  have hy : ‖(w : Amb 3)‖ = 1 := by simp
  have := abs_real_inner_le_norm (c : Amb 3) (w : Amb 3)
  rw [hx, hy, one_mul, abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-- angle ≤ π √σ. -/
theorem angle_le_defect (c w : Sph 3) :
    InnerProductGeometry.angle (w : Amb 3) (c : Amb 3) ≤ Real.pi * Real.sqrt (joinDefect c w) := by
  set θ := InnerProductGeometry.angle (w : Amb 3) (c : Amb 3) with hθ
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hx : ‖(c : Amb 3)‖ = 1 := by simp
  have hy : ‖(w : Amb 3)‖ = 1 := by simp
  have hs : joinDefect c w = 1 - Real.cos θ := by
    rw [joinDefect, joinBond, hθ, InnerProductGeometry.cos_angle, hx, hy, real_inner_comm]; simp
  have hj := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ θ (two_ne_zero' ℝ)] at this
    linarith
  have hp := Real.pi_pos
  have h3 : (θ / Real.pi) ^ 2 ≤ joinDefect c w := by
    rw [hs, hcos]
    have e : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
    rw [e] at hj
    have : 0 ≤ θ / Real.pi := by positivity
    nlinarith
  have := Real.le_sqrt_of_sq_le h3
  rw [div_le_iff₀ hp] at this
  linarith

end SigmaModel.JoinLatticeProof
