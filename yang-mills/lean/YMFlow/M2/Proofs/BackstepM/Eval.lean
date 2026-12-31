module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Taylor.Taylor23

/-!
# BackstepM, helper: the value of `𝒮_{m'}[s,ϱ]P`

At a field `B` with finitely many nonzero coordinates, `𝒮_{m'}[s,ϱ]P(B)` is
`Σ_{k+j≤n} s^{k+j} ⟨(P∘𝒲)_k⟩^{(m')}_j(ϱB)` ((e.stepmap), 12:133-135: the substitution `B ↦ ϱB` multiplies
the kernel of degree `d` by `ϱ^d`).
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow M2 Finset YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ} {K' : Construction N ε}

theorem coord_smul (r : ℝ) (A : Field ℤ (Lie N)) (x : Slot N) : coord (r • A) x = r * coord A x := by
  simp [coord, inner_smul_right]

theorem prod_coord_smul {m : ℕ} (r : ℝ) (A : Field ℤ (Lie N)) (w : Fin m → Slot N) :
    ∏ j, coord (r • A) (w j) = r ^ m * ∏ j, coord A (w j) := by
  simp [coord_smul, Finset.prod_mul_distrib]

/-- `𝒮_{m'}[s,ϱ]P(B) = Σ_{k+j≤n} s^{k+j} ⟨(P∘𝒲)_k⟩^{(m')}_j(ϱB)` at fields with finitely many nonzero
coordinates. -/
theorem stepMap_eval {c : ℝ} {Cj : ℕ → ℝ} (H : HaarChart N) (n : ℕ)
    (W : ℕ → Fin (n + 1) → LocalAction N c Cj) (m' : ℕ) (s ϱ : ℝ) (P : ZPoly N) {D : ℕ}
    (hdeg : ∀ k j, k + j ≤ n → (avgLevel K' H n W m' (compWPoly P k) j).DegLE D)
    (hS : (stepMap K' H n W m' s ϱ P).DegLE D)
    (Z : Finset (Slot N)) (B : Field ℤ (Lie N)) (hZ : ∀ x ∉ Z, coord B x = 0) :
    (stepMap K' H n W m' s ϱ P).eval B = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
      s ^ (k + j) * (avgLevel K' H n W m' (compWPoly P k) j).eval (ϱ • B) := by
  have hZ' : ∀ x ∉ Z, coord (ϱ • B) x = 0 := fun x hx => by rw [coord_smul, hZ x hx, mul_zero]
  have h1 : ∀ k ∈ range (n + 1), ∀ j ∈ range (n + 1 - k),
      s ^ (k + j) * (avgLevel K' H n W m' (compWPoly P k) j).eval (ϱ • B) =
        ∑ m ∈ range (D + 1), ∑ w ∈ Fintype.piFinset fun _ : Fin m => Z,
          s ^ (k + j) * ϱ ^ m * avgLevel K' H n W m' (compWPoly P k) j m w * ∏ i, coord B (w i) := by
    intro k hk j hj
    rw [mem_range] at hk hj
    rw [eval_polyRep (hdeg k j (by omega)) Z (ϱ • B) hZ']
    simp_rw [prod_coord_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => by ring
  rw [eval_polyRep hS Z B hZ, Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl (h1 k hk)]
  simp only [stepMap, Finset.sum_mul]
  refine ((Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  exact (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm

end YMFlow.M2.Proofs.BackstepM
