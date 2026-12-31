module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.KForm.Term

/-!
# The scalar part of a form of degree two (Statement 6.1)

The kernel `diagK F(e,e') = (dim 𝔰𝔲(N))⁻¹ Σ_a F(e,e')[t_a, t_a]` of a form `F` of degree `2`
(`scalarPart` of the Core). If every coefficient of `F` is invariant under conjugation, it is a real
multiple of `⟨·,·⟩` by Statement 2.10, and the multiple is `diagK F(e,e')`; the invariance of `F`
under translations, symmetries and the symmetry of `F` pass to the kernel.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.KForm

variable {N : ℕ}

/-- The scalar part of the form `F` of degree two. -/
def diagK (F : Form N 2) : Kern := fun e e' =>
  (Module.finrank ℝ (Lie N) : ℝ)⁻¹ *
    ∑ a, F ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]

theorem diagK_eq_scalarPart (F : Form N 2) (h : Link ℤ → Link ℤ → Lie N → Lie N → ℝ)
    (hh : ∀ e e' X Y, h e e' X Y = F ![e, e'] ![X, Y]) : scalarPart h = diagK F := by
  funext e e'
  simp only [scalarPart, diagK, hh]

theorem update_zero_vec (Y z : Lie N) : Function.update (![0, Y] : Fin 2 → Lie N) 0 z = ![z, Y] := by
  funext i; fin_cases i <;> simp

theorem update_one_vec (X z : Lie N) : Function.update (![X, 0] : Fin 2 → Lie N) 1 z = ![X, z] := by
  funext i; fin_cases i <;> simp

/-- The bilinear form of a form of degree two at a pair of links. -/
def bilin (F : Form N 2) (e e' : Link ℤ) : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => F ![e, e'] ![X, Y])
    (fun X X' Y => by
      have := (F ![e, e']).map_update_add ![0, Y] 0 X X'
      rw [update_zero_vec, update_zero_vec, update_zero_vec] at this
      exact this)
    (fun r X Y => by
      have := (F ![e, e']).map_update_smul ![0, Y] 0 r X
      rw [update_zero_vec, update_zero_vec] at this
      exact this)
    (fun X Y Y' => by
      have := (F ![e, e']).map_update_add ![X, 0] 1 Y Y'
      rw [update_one_vec, update_one_vec, update_one_vec] at this
      exact this)
    (fun r X Y => by
      have := (F ![e, e']).map_update_smul ![X, 0] 1 r Y
      rw [update_one_vec, update_one_vec] at this
      exact this)

theorem bilin_apply (F : Form N 2) (e e' : Link ℤ) (X Y : Lie N) :
    bilin F e e' X Y = F ![e, e'] ![X, Y] := rfl

theorem diagK_const (F : Form N 2) (e e' : Link ℤ) (c : ℝ)
    (h : ∀ X Y, F ![e, e'] ![X, Y] = c * inner ℝ X Y) :
    ∀ X Y, F ![e, e'] ![X, Y] = diagK F e e' * inner ℝ X Y := by
  intro X Y
  by_cases h0 : Module.finrank ℝ (Lie N) = 0
  · have hs : Subsingleton (Lie N) := Module.finrank_zero_iff.1 h0
    rw [Subsingleton.elim X 0]
    simp only [inner_zero_left, mul_zero]
    exact (F ![e, e']).map_coord_zero (m := ![0, Y]) 0 rfl
  · have hd : diagK F e e' = c := by
      simp only [diagK, h]
      have : ∀ a, inner ℝ (stdOrthonormalBasis ℝ (Lie N) a) (stdOrthonormalBasis ℝ (Lie N) a) = (1 : ℝ) := by
        intro a
        simp
      simp only [this, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (Module.finrank ℝ (Lie N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      field_simp
    rw [hd, h]

/-- A form of degree two whose coefficients are invariant under conjugation is `diagK F ⟨·,·⟩`
(Statement 2.10, clause 2). -/
theorem form_eq_diagK (hC : _root_.YMFlow.Commutant.Stmt N) (F : Form N 2) (e e' : Link ℤ)
    (hconj : ∀ (V : SU N) (X Y : Lie N), F ![e, e'] ![adSU V X, adSU V Y] = F ![e, e'] ![X, Y]) :
    ∀ X Y, F ![e, e'] ![X, Y] = diagK F e e' * inner ℝ X Y := by
  obtain ⟨c, hc⟩ := hC.2.1 (bilin F e e') (fun V X Y => hconj V X Y)
  exact diagK_const F e e' c hc

end YMFlow.M1.KForm
