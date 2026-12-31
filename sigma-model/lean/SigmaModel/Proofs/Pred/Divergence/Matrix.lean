module

public import SigmaModel.Proofs.Pred.Divergence.Path
public import SigmaModel.Proofs.Pred.Divergence.Adjoint

/-! # Path matrix and its double divergence (P2:L2386–2388). -/

public section

namespace SigmaModel.CutDiv

open SigmaModel.Pred

@[expose] noncomputable def pathTerm (K : Lattice → Lattice → ℝ) (e f : Edge)
    (p : Lattice × Lattice) : ℝ :=
  -K p.1 p.2 / 2 * charge p.1 p.2 e * charge p.1 p.2 f

@[expose] noncomputable def edgeMatrix (K : Lattice → Lattice → ℝ) (e f : Edge) : ℝ :=
  ∑' p, pathTerm K e f p

theorem edgeMatrix_symm (K : Lattice → Lattice → ℝ) (e f : Edge) :
    edgeMatrix K e f = edgeMatrix K f e := by
  unfold edgeMatrix
  apply tsum_congr
  intro p
  unfold pathTerm
  ring

theorem edgeMatrix_translate (K : Lattice → Lattice → ℝ) (t : Lattice)
    (hK : ∀ x y, K (x + t) (y + t) = K x y) (e f : Edge) :
    edgeMatrix K (e.1 + t, e.2) (f.1 + t, f.2) = edgeMatrix K e f := by
  unfold edgeMatrix
  rw [← (Equiv.prodCongr (Equiv.addRight t) (Equiv.addRight t)).tsum_eq]
  apply tsum_congr
  intro p
  change pathTerm K (e.1 + t, e.2) (f.1 + t, f.2) (p.1 + t, p.2 + t) = _
  simp only [pathTerm, hK, charge_translate]

private theorem div_hasSum {I : Type*} (F : I → Edge → ℝ)
    (h : ∀ e, Summable (fun i => F i e)) (x : Lattice) :
    HasSum (fun i => div (F i) x) (div (fun e => ∑' i, F i e) x) := by
  unfold div
  exact hasSum_sum (fun j _ => ((h (x - unitStep j, j)).hasSum.sub
    (h (x, j)).hasSum))

private theorem div_mul (c : ℝ) (v : Edge → ℝ) (x : Lattice) :
    div (fun e => c * v e) x = c * div v x := by
  unfold div
  simp only [mul_sub, Finset.mul_sum]

private theorem delta_hasSum (x : Lattice) (f : Lattice → ℝ) :
    HasSum (fun z => (if x = z then 1 else 0 : ℝ) * f z) (f x) := by
  classical
  have h : HasSum (fun z => (if x = z then 1 else 0 : ℝ) * f z)
      (∑ z ∈ ({x} : Finset Lattice), (if x = z then 1 else 0 : ℝ) * f z) :=
    hasSum_sum_of_ne_finset_zero (s := {x})
    (f := fun z => (if x = z then 1 else 0 : ℝ) * f z) (by
      intro z hz
      have hx : x ≠ z := by simpa [eq_comm] using hz
      simp [hx])
  simpa using h

private noncomputable def δ (x a : Lattice) : ℝ := if x = a then 1 else 0

private theorem delta_row (K : Lattice → Lattice → ℝ)
    (hK : ∀ a, HasSum (K a) 0) (a x y : Lattice) :
    HasSum (fun b => -K a b / 2 * (δ x b - δ x a) * (δ y b - δ y a))
      (-1 / 2 * (K a x * δ y x - δ x a * K a y - δ y a * K a x)) := by
  have h₁ := delta_hasSum x (fun b => K a b * δ y b)
  have h₂ := (delta_hasSum y (K a)).mul_left (δ x a)
  have h₃ := (delta_hasSum x (K a)).mul_left (δ y a)
  have h₄ := (hK a).mul_left (δ x a * δ y a)
  have h := (((h₁.sub h₂).sub h₃).add h₄).mul_left (-1 / 2)
  convert h using 1
  · funext b
    simp only [δ]
    ring
  · simp

private theorem delta_total (K : Lattice → Lattice → ℝ)
    (hK : ∀ a, HasSum (K a) 0) (hs : ∀ a b, K a b = K b a) (x y : Lattice)
    (h : Summable (fun p : Lattice × Lattice =>
      -K p.1 p.2 / 2 * (δ x p.2 - δ x p.1) * (δ y p.2 - δ y p.1))) :
    (∑' p : Lattice × Lattice,
      -K p.1 p.2 / 2 * (δ x p.2 - δ x p.1) * (δ y p.2 - δ y p.1)) = K x y := by
  rw [h.tsum_prod]
  simp_rw [(delta_row K hK _ x y).tsum_eq]
  have hcol : HasSum (fun a => K a x) 0 := by
    simpa only [hs _ x] using hK x
  have h₁ := hcol.mul_right (δ y x)
  have h₂ := delta_hasSum x (fun a => K a y)
  have h₃ := delta_hasSum y (fun a => K a x)
  have ht := ((h₁.sub h₂).sub h₃).mul_left (-1 / 2)
  convert ht.tsum_eq using 1
  · rfl
  · rw [hs y x]
    ring

private theorem term_div (K : Lattice → Lattice → ℝ) (p : Lattice × Lattice)
    (e : Edge) (y : Lattice) :
    div (fun f => pathTerm K e f p) y =
      -K p.1 p.2 / 2 * charge p.1 p.2 e * (δ y p.2 - δ y p.1) := by
  rw [show (fun f => pathTerm K e f p) =
    fun f => (-K p.1 p.2 / 2 * charge p.1 p.2 e) * charge p.1 p.2 f by rfl]
  rw [div_mul, charge_div]
  rfl

private theorem term_double_div (K : Lattice → Lattice → ℝ) (p : Lattice × Lattice)
    (x y : Lattice) :
    div (fun e => div (fun f => pathTerm K e f p) y) x =
      -K p.1 p.2 / 2 * (δ x p.2 - δ x p.1) * (δ y p.2 - δ y p.1) := by
  simp_rw [term_div]
  have he : (fun e => -K p.1 p.2 / 2 * charge p.1 p.2 e * (δ y p.2 - δ y p.1)) =
      fun e => (-K p.1 p.2 / 2 * (δ y p.2 - δ y p.1)) * charge p.1 p.2 e := by
    funext e
    ring
  rw [he, div_mul, charge_div]
  change _ * (δ x p.2 - δ x p.1) = _
  ring

theorem edgeMatrix_divergence (K : Lattice → Lattice → ℝ)
    (hr : ∀ x, HasSum (K x) 0) (hs : ∀ x y, K x y = K y x)
    (ht : ∀ e f, Summable (pathTerm K e f)) : DivergenceForm K (edgeMatrix K) := by
  apply divergence_of_double
  intro x y
  have h₁ (e : Edge) := div_hasSum (fun p f => pathTerm K e f p) (ht e) y
  have h₂ := div_hasSum (fun p e => div (fun f => pathTerm K e f p) y)
    (fun e => (h₁ e).summable) x
  simp_rw [(h₁ _).tsum_eq] at h₂
  have hsum := h₂.tsum_eq
  simp_rw [term_double_div] at hsum
  unfold edgeMatrix
  rw [← hsum]
  exact (delta_total K hr hs x y (by
    simpa only [term_double_div] using h₂.summable)).symm

end SigmaModel.CutDiv
