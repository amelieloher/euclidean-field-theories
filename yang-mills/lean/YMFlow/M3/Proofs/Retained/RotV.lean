module

public import YMFlow.M3.Proofs.Retained.TrZ
public import YMFlow.M3.Proofs.Retained.Sum2

/-!
# x.retained, stage D7: sums over vertices with rotated slots

If the vertices `Φ̃` are the vertices `Φ` with every slot rotated (`tree_vertex`), then the sum of `Φ̃` against the vectors `x_r` is the sum of
`Φ` against the rotated vectors `rv R x_r` (`rot_sum`). `tree_sum` is this for the vertices at `(Ũ^{(t)}, U^{(t)})`; `tree_V3`, `tree_V4` give
the cubic and quartic energies of the rotated vectors.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.Lib.Ward VX

section Abs

variable {S C : Type} [Fintype C]

/-- The rotated vector. -/
def rv (R : S → C → C → T3) (x : S × C → T3) : S × C → T3 := fun i => ∑ α, R i.1 i.2 α * x (i.1, α)

/-- Sites and colours of a configuration. -/
def cfgE (m : ℕ) (S C : Type) : (Fin m → S × C) ≃ (Fin m → S) × (Fin m → C) where
  toFun i := (fun r => (i r).1, fun r => (i r).2)
  invFun p := fun r => (p.1 r, p.2 r)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_cfg {m : ℕ} {g : (Fin m → S × C) → T3} (h : Sm g) : ∑' i, g i = ∑' s : Fin m → S, ∑ α : Fin m → C, g fun r => (s r, α r) := by
  obtain ⟨h1, e1⟩ := via (cfgE m S C) (g := fun p => g fun r => (p.1 r, p.2 r)) h fun _ => rfl
  rw [e1, h1.tsum_prod]
  exact tsum_congr fun s => tsum_fintype _

/-- **The rotation of the slots.** -/
theorem rot_sum {m : ℕ} {R : S → C → C → T3} {Φ Φt : (Fin m → S × C) → T3}
    (hΦ : ∀ i, Φt i = ∑ β : Fin m → C, (∏ r, R (i r).1 (β r) (i r).2) * Φ fun r => ((i r).1, β r)) {x : Fin m → S × C → T3}
    (h1 : Sm fun i => Φt i * ∏ r, x r (i r)) (h2 : Sm fun i => Φ i * ∏ r, rv R (x r) (i r)) :
    ∑' i, Φt i * ∏ r, x r (i r) = ∑' i, Φ i * ∏ r, rv R (x r) (i r) := by
  classical
  rw [sum_cfg h1, sum_cfg h2]
  refine tsum_congr fun s => ?_
  simp only [hΦ, rv, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_mul_distrib]; ring

end Abs

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)

/-- The coefficients of the rotation of the labels. -/
def rT (i : JLink) (β α : LieIdx N) : T3 := tT fun t => rJ K X t i β α

/-- The vertices at `(Ũ^{(t)}, U^{(t)})`. -/
def phiTr {m : ℕ} (is : Fin m → JLab N) : T3 := tT fun t => labDeriv (treeF K X W0 t) is

/-- **The sums over the vertices at `(Ũ^{(t)}, U^{(t)})`.** -/
theorem tree_sum {m : ℕ} {x : Fin (m + 1) → JLab N → T3} (h1 : Sm fun i => phiTr K X W0 i * ∏ r, x r (i r))
    (h2 : Sm fun i => T3.mk (jointPhiVert K W0 X i) * ∏ r, rv (rT K X) (x r) (i r)) :
    ∑' i, phiTr K X W0 i * ∏ r, x r (i r) = ∑' i, T3.mk (jointPhiVert K W0 X i) * ∏ r, rv (rT K X) (x r) (i r) :=
  rot_sum (R := rT K X) (Φ := fun i => T3.mk (jointPhiVert K W0 X i)) (fun i => tree_vertex K X W0 i) h1 h2

/-- The coarse slots of the rotation do not see the fine ones. -/
theorem rv_congr {R : JLink → LieIdx N → LieIdx N → T3} {x y : JLab N → T3} {e : JLink} (h : ∀ α, x (e, α) = y (e, α)) (β : LieIdx N) :
    rv R x (e, β) = rv R y (e, β) := Finset.sum_congr rfl fun α _ => by rw [h α]

variable {X W0} {c₁ : ℝ} {Cj₁ : ℕ → ℝ} {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} (j : JB K W0 W1 H X)

include j

/-- The cubic energy as one sum. -/
theorem phi_V3 {x : Fin 3 → JLab N → T3} (hx : ∀ r, Vd (vJS K W0 W1 H X).wF (x r))
    (h2 : Sm fun i => T3.mk (jointPhiVert K W0 X i) * ∏ r, x r (i r)) :
    ∑' i, T3.mk (jointPhiVert K W0 X i) * ∏ r, x r (i r) = V3 (vJS K W0 W1 H X) (x 0) (x 1) (x 2) := by
  obtain ⟨h3, e3⟩ := via (eq3 (JLab N)) (g := fun p : JLab N × JLab N × JLab N => x 0 p.2.1 *
    (x 1 p.2.2 * (vJS K W0 W1 H X).S p.2.1 p.2.2 p.1) * x 2 p.1) h2 fun i => by
      have e : T3.mk (jointPhiVert K W0 X i) = (vJS K W0 W1 H X).S (i 0) (i 1) (i 2) := by
        show _ = T3.mk (jointPhiVert K W0 X ![i 0, i 1, i 2])
        congr 2; funext r; fin_cases r <;> rfl
      rw [e, Fin.prod_univ_three]
      show _ = x 0 (i 0) * (x 1 (i 1) * (vJS K W0 W1 H X).S (i 0) (i 1) (i 2)) * x 2 (i 2)
      ring
  rw [e3]
  exact V3_sum j.loc (hx 0) (hx 1) h3

/-- **The cubic energy of the rotated vectors.** -/
theorem tree_V3 {x : Fin 3 → JLab N → T3} (hx : ∀ r, Vd (vJS K W0 W1 H X).wF (rv (rT K X) (x r)))
    (h1 : Sm fun i => phiTr K X W0 i * ∏ r, x r (i r)) (h2 : Sm fun i => T3.mk (jointPhiVert K W0 X i) * ∏ r, rv (rT K X) (x r) (i r)) :
    ∑' i, phiTr K X W0 i * ∏ r, x r (i r) =
      V3 (vJS K W0 W1 H X) (rv (rT K X) (x 0)) (rv (rT K X) (x 1)) (rv (rT K X) (x 2)) := by
  rw [tree_sum K X W0 h1 h2]
  exact phi_V3 K j hx h2

/-- The quartic vertex as one sum. -/
theorem phi_V4 {x : Fin 4 → JLab N → T3} (hx : ∀ r, Vd (vJS K W0 W1 H X).wF (x r))
    (h2 : Sm fun i => T3.mk (jointPhiVert K W0 X i) * ∏ r, x r (i r)) :
    ∑' i, T3.mk (jointPhiVert K W0 X i) * ∏ r, x r (i r) = V4 (vJS K W0 W1 H X) (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨h3, e3⟩ := via (eq4 (JLab N)) (g := fun p : JLab N × (JLab N × JLab N) × JLab N => ox (x 0) (x 1) p.2.1 *
    (x 2 p.2.2 * (vJS K W0 W1 H X).V4 p.2.1.1 p.2.1.2 p.2.2 p.1) * x 3 p.1) h2 fun i => by
      have e : T3.mk (jointPhiVert K W0 X i) = (vJS K W0 W1 H X).V4 (i 0) (i 1) (i 2) (i 3) := by
        show _ = T3.mk (jointPhiVert K W0 X ![i 0, i 1, i 2, i 3])
        congr 2; funext r; fin_cases r <;> rfl
      rw [e, Fin.prod_univ_four]
      show _ = x 0 (i 0) * x 1 (i 1) *
        (x 2 (i 2) * (vJS K W0 W1 H X).V4 (i 0) (i 1) (i 2) (i 3)) * x 3 (i 3)
      ring
  rw [e3]
  exact V4_sum j.loc (hx 0) (hx 1) (hx 2) h3

/-- **The quartic vertex of the rotated vectors.** -/
theorem tree_V4 {x : Fin 4 → JLab N → T3} (hx : ∀ r, Vd (vJS K W0 W1 H X).wF (rv (rT K X) (x r)))
    (h1 : Sm fun i => phiTr K X W0 i * ∏ r, x r (i r)) (h2 : Sm fun i => T3.mk (jointPhiVert K W0 X i) * ∏ r, rv (rT K X) (x r) (i r)) :
    ∑' i, phiTr K X W0 i * ∏ r, x r (i r) =
      V4 (vJS K W0 W1 H X) (rv (rT K X) (x 0)) (rv (rT K X) (x 1)) (rv (rT K X) (x 2)) (rv (rT K X) (x 3)) := by
  rw [tree_sum K X W0 h1 h2]
  exact phi_V4 K j hx h2

end YMFlow.M3.Proofs.Retained
