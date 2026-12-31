module

public import SigmaModel.Defs.Obs.Edges
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Gradient kernel algebra for the edge-map identities at L952–L962. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- A right gradient kernel differentiates the two incident columns in each direction. -/
theorem kerMul_grad_right {I : Type} (M : I → EdgeOf Lattice → ℝ) (a : I)
    (x : Lattice) :
    kerMul M (gradKer unitStep) a x =
      ∑ μ, (M a (x - unitStep μ, μ) - M a (x, μ)) := by
  classical
  let f (p : Fin 2 × Lattice) :=
    M a (p.2, p.1) * gradKer unitStep (p.2, p.1) x
  have he (μ : Fin 2) (y : Lattice) :
      f (μ, y) = M a (y, μ) * ((if y = x - unitStep μ then 1 else 0) -
        (if y = x then 1 else 0)) := by
    have h1 : x = y + unitStep μ ↔ y = x - unitStep μ := by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [f, gradKer, h1, eq_comm]
    split_ifs <;> rfl
  have hs : Summable f := by
    apply summable_of_ne_finset_zero (s := Finset.univ.product
      ({x, x - unitStep 0, x - unitStep 1} : Finset Lattice))
    rintro ⟨μ,y⟩ hy
    rw [he]
    have h0 : y ≠ x := fun hh => hy (by simp [hh])
    have h1 : y ≠ x - unitStep μ := by
      intro hh
      fin_cases μ <;> exact hy (by simp [hh])
    simp [h0, h1]
  have hsum (μ : Fin 2) : (∑' y : Lattice, f (μ,y)) =
      M a (x - unitStep μ, μ) - M a (x, μ) := by
    simp only [he, mul_sub]
    let g (y : Lattice) := M a (y, μ) * (if y = x - unitStep μ then 1 else 0)
    let h (y : Lattice) := M a (y, μ) * (if y = x then 1 else 0)
    have hg : Summable g := summable_of_ne_finset_zero
      (s := {x - unitStep μ}) (fun b hb => by
        have hb' : b ≠ x - unitStep μ := by simpa only [Finset.mem_singleton] using hb
        simp [g, hb'])
    have hh : Summable h := summable_of_ne_finset_zero (s := {x}) (fun b hb => by
      have hb' : b ≠ x := by simpa only [Finset.mem_singleton] using hb
      simp [h, hb'])
    change (∑' y : Lattice, (g y - h y)) = _
    rw [hg.tsum_sub hh, tsum_eq_single (x - unitStep μ) (f := g),
      tsum_eq_single x (f := h)]
    · simp [g, h]
    · intro b hb
      simp [h, hb]
    · intro b hb
      simp [g, hb]
  change (∑' e : EdgeOf Lattice, M a e * gradKer unitStep e x) = _
  rw [← (Equiv.prodComm (Fin 2) Lattice).tsum_eq]
  change (∑' p : Fin 2 × Lattice, f p) = _
  rw [hs.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun μ _ => hsum μ

/-- A left gradient kernel computes the forward difference of rows. -/
theorem kerMul_grad_left {I : Type} (M : Lattice → I → ℝ) (e : EdgeOf Lattice)
    (a : I) : kerMul (gradKer unitStep) M e a =
      M (e.1 + unitStep e.2) a - M e.1 a := by
  classical
  let f (x : Lattice) := (if x = e.1 + unitStep e.2 then 1 else 0) * M x a
  let g (x : Lattice) := (if x = e.1 then 1 else 0) * M x a
  have hf : Summable f := summable_of_ne_finset_zero (s := {e.1 + unitStep e.2})
    (fun x hx => by
      have hh : x ≠ e.1 + unitStep e.2 := by simpa only [Finset.mem_singleton] using hx
      simp [f, hh])
  have hg : Summable g := summable_of_ne_finset_zero (s := {e.1}) (fun x hx => by
    have hh : x ≠ e.1 := by simpa only [Finset.mem_singleton] using hx
    simp [g, hh])
  have he : kerMul (gradKer unitStep) M e a = ∑' x, (f x - g x) := by
    unfold kerMul
    apply tsum_congr
    intro x
    simp only [gradKer, f, g, sub_mul]
    split_ifs <;> rfl
  rw [he, hf.tsum_sub hg, tsum_eq_single (e.1 + unitStep e.2) (f := f),
    tsum_eq_single e.1 (f := g)]
  · simp [f, g]
  · intro x hx; simp [g, hx]
  · intro x hx; simp [f, hx]

/-- The transposed gradient on the left is the backward divergence of rows. -/
theorem kerMul_gradT_left {I : Type} (M : EdgeOf Lattice → I → ℝ) (x : Lattice)
    (a : I) : kerMul (kerT (gradKer unitStep)) M x a =
      ∑ μ, (M (x - unitStep μ, μ) a - M (x, μ) a) := by
  have he : kerMul (kerT (gradKer unitStep)) M x a =
      kerMul (kerT M) (gradKer unitStep) a x := by
    unfold kerMul kerT
    exact tsum_congr fun _ => mul_comm _ _
  rw [he, kerMul_grad_right]
  rfl

/-- The represented scalar form is the divergence of the lifted gradient. -/
theorem edge_form_identity (β : EdgeCoef) :
    kerMul (kerT (gradKer unitStep)) (kerMul (edgeKer β) (gradKer unitStep)) =
      convKer (formOfEdge β) := by
  funext x z
  rw [kerMul_gradT_left]
  simp only [kerMul_grad_right, edgeKer, convKer, formOfEdge, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [show z - unitStep ν - (x - unitStep μ) =
      z - x + unitStep μ - unitStep ν by abel,
    show z - (x - unitStep μ) = z - x + unitStep μ by abel,
    show z - unitStep ν - x = z - x - unitStep ν by abel]
  ring

end SigmaModel.ObsEdgeMap
