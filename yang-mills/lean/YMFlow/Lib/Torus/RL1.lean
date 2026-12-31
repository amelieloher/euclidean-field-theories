module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.SUChart.PJ3

/-!
# YMFlow.Lib.Torus.RL1

Library subject `Torus`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CovOps.Psd`
- `YMFlow.M2.Proofs.CovOps.SymC`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open Filter Topology
open scoped ComplexOrder
open YMFlow

theorem kdot_sub (k : Dir → ℝ) (x x' : Pt ℤ) : kdot k (x' - x) = kdot k x' - kdot k x := by
  simp only [kdot, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem ewave_sub_CovOps (k : Dir → ℝ) (x x' : Pt ℤ) : ewave k (x' - x) = star (ewave k x) * ewave k x' := by
  unfold ewave
  rw [kdot_sub, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The symbol of a real matrix valued function on `ℤ⁴`. -/
def symP {ι : Type} (P : Pt ℤ → Matrix ι ι ℝ) (k : Dir → ℝ) : Matrix ι ι ℂ :=
  fun i j => ∑' z, ((P z i j : ℝ) : ℂ) * ewave k z

/-- The finite form of `P` on real families of vectors. -/
def frm {ι : Type} [Fintype ι] (P : Pt ℤ → Matrix ι ι ℝ) (S : Finset (Pt ℤ)) (v w : Pt ℤ → ι → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ x' ∈ S, ∑ i, ∑ j, v x i * P (x' - x) i j * w x' j

theorem frm_comm {ι : Type} [Fintype ι] (P : Pt ℤ → Matrix ι ι ℝ) (hP : ∀ z i j, P (-z) i j = P z j i)
    (S : Finset (Pt ℤ)) (v w : Pt ℤ → ι → ℝ) : frm P S v w = frm P S w v := by
  unfold frm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hP, neg_sub]; ring

/-- The complex form is the sum of two real forms. -/
theorem frm_complex {ι : Type} [Fintype ι] (P : Pt ℤ → Matrix ι ι ℝ) (hP : ∀ z i j, P (-z) i j = P z j i)
    (S : Finset (Pt ℤ)) (V : Pt ℤ → ι → ℂ) :
    ∑ x ∈ S, ∑ x' ∈ S, ∑ i, ∑ j, star (V x i) * ((P (x' - x) i j : ℝ) : ℂ) * V x' j =
      ((frm P S (fun x i => (V x i).re) (fun x i => (V x i).re) +
        frm P S (fun x i => (V x i).im) (fun x i => (V x i).im) : ℝ) : ℂ) := by
  have h := frm_comm P hP S (fun x i => (V x i).re) (fun x i => (V x i).im)
  have e : ∀ x x' i j, star (V x i) * ((P (x' - x) i j : ℝ) : ℂ) * V x' j =
      (((V x i).re * P (x' - x) i j * (V x' j).re : ℝ) : ℂ) +
        (((V x i).im * P (x' - x) i j * (V x' j).im : ℝ) : ℂ) +
        (((V x i).re * P (x' - x) i j * (V x' j).im : ℝ) : ℂ) * Complex.I -
        (((V x i).im * P (x' - x) i j * (V x' j).re : ℝ) : ℂ) * Complex.I := by
    intro x x' i j
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
      ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
  change ((frm P S _ _ : ℝ) : ℂ) + ((frm P S _ _ : ℝ) : ℂ) + ((frm P S _ _ : ℝ) : ℂ) * Complex.I -
    ((frm P S _ _ : ℝ) : ℂ) * Complex.I = _
  rw [h, add_sub_cancel_right, Complex.ofReal_add]

theorem symP_herm {ι : Type} (P : Pt ℤ → Matrix ι ι ℝ) (hP : ∀ z i j, P (-z) i j = P z j i) (k : Dir → ℝ) :
    (symP P k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, symP]
  rw [tsum_star, ← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun z => ?_
  have h := YMFlow.Lib.Torus.ewave_sub_CovOps k z 0
  have h0 : ewave k 0 = 1 := by simp [ewave, kdot]
  rw [zero_sub, h0, mul_one] at h
  simp only [Equiv.neg_apply, hP, h, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]

/-- **Positive symbols.** -/
theorem symbol_psd {ι : Type} [Fintype ι] (P : Pt ℤ → Matrix ι ι ℝ) (hs : ∀ i j, Summable fun z => |P z i j|)
    (hP : ∀ z i j, P (-z) i j = P z j i) (hpos : ∀ S v, 0 ≤ frm P S v v) (k : Dir → ℝ) :
    (symP P k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symP_herm P hP k) fun w => ?_
  set F : Pt ℤ → ℂ := fun z => ∑ i, ∑ j, star (w i) * (((P z i j : ℝ) : ℂ) * ewave k z) * w j
  have hsn : ∀ i j, Summable fun z => ‖((P z i j : ℝ) : ℂ) * ewave k z‖ := fun i j =>
    (hs i j).congr fun z => by rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsc : ∀ i j, Summable fun z => star (w i) * (((P z i j : ℝ) : ℂ) * ewave k z) * w j := fun i j =>
    ((hsn i j).of_norm.mul_left _).mul_right _
  have hF : Summable fun z => ‖F z‖ := by
    have hG : Summable fun z => ∑ i, ∑ j, ‖w i‖ * ‖((P z i j : ℝ) : ℂ) * ewave k z‖ * ‖w j‖ :=
      summable_sum fun i _ => summable_sum fun j _ => ((hsn i j).mul_left ‖w i‖).mul_right ‖w j‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hG
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul, norm_mul (star (w i)), norm_star]
  have e1 : star w ⬝ᵥ (symP P k).mulVec w = ∑' z, F z := by
    simp only [F, dotProduct, Matrix.mulVec, symP, Pi.star_apply]
    rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsc i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => hsc i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_right, tsum_mul_left, mul_assoc]
  have hlim := YMFlow.Lib.Misc.tendsto_box_sum F hF
  rw [← e1] at hlim
  set z0 := star w ⬝ᵥ (symP P k).mulVec w
  have hbox : ∀ n : ℕ, ∃ r : ℝ, 0 ≤ r ∧
      ((n : ℂ) ^ 4)⁻¹ * ∑ x ∈ YMFlow.Lib.Misc.boxN n, ∑ x' ∈ YMFlow.Lib.Misc.boxN n, F (x' - x) = (r : ℂ) := by
    intro n
    set V : Pt ℤ → ι → ℂ := fun x i => ewave k x * w i
    have e2 : ∑ x ∈ YMFlow.Lib.Misc.boxN n, ∑ x' ∈ YMFlow.Lib.Misc.boxN n, F (x' - x) =
        ∑ x ∈ YMFlow.Lib.Misc.boxN n, ∑ x' ∈ YMFlow.Lib.Misc.boxN n, ∑ i, ∑ j, star (V x i) * ((P (x' - x) i j : ℝ) : ℂ) * V x' j := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [V, star_mul', YMFlow.Lib.Torus.ewave_sub_CovOps]
      ring
    rw [e2, frm_complex P hP]
    refine ⟨((n : ℝ) ^ 4)⁻¹ * (frm P (YMFlow.Lib.Misc.boxN n) (fun x i => (V x i).re) (fun x i => (V x i).re) +
      frm P (YMFlow.Lib.Misc.boxN n) (fun x i => (V x i).im) (fun x i => (V x i).im)),
      mul_nonneg (by positivity) (add_nonneg (hpos _ _) (hpos _ _)), ?_⟩
    push_cast
    rfl
  choose r hr0 hr using hbox
  simp only [hr] at hlim
  have hre := (Complex.continuous_re.tendsto z0).comp hlim
  have him := (Complex.continuous_im.tendsto z0).comp hlim
  simp only [Function.comp_def, Complex.ofReal_re, Complex.ofReal_im] at hre him
  rw [Complex.le_def]
  exact ⟨ge_of_tendsto' hre hr0, tendsto_nhds_unique tendsto_const_nhds him⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ComplexOrder
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- A nonnegative form of a kernel which is diagonal in the Lie index. -/
theorem frm_free_nonneg (b : ℕ) (hb : 0 < b) (M : Kern) (P : Pt ℤ → Matrix (FreeIdx b N) (FreeIdx b N) ℝ)
    (hP : ∀ x x' i j, P (x' - x) i j = if i.1.2.2 = j.1.2.2 then M (i.1.link x) (j.1.link x') else 0)
    (hM : ∀ (s : Finset (Link ℤ)) (A : Field ℤ ℝ), (∀ e ∉ s, A e = 0) → (∀ e, inTree b e → A e = 0) →
      0 ≤ ∑ e ∈ s, ∑ e' ∈ s, A e * M e e' * A e')
    (S : Finset (Pt ℤ)) (v : Pt ℤ → FreeIdx b N → ℝ) : 0 ≤ frm P S v v := by
  classical
  set V : Pt ℤ → CellIdx b N → ℝ := fun x a => if h : ¬ inTree b (a.link 0) then v x ⟨a, h⟩ else 0 with hV
  set s := (S ×ˢ (Finset.univ : Finset ((Dir → Fin b) × Dir))).map (YMFlow.Lib.SUChart.linkE b hb).toEmbedding
  set A : LieIdx N → Field ℤ ℝ := fun l f => if f ∈ s then
    V ((YMFlow.Lib.SUChart.linkE b hb).symm f).1 (((YMFlow.Lib.SUChart.linkE b hb).symm f).2.1, ((YMFlow.Lib.SUChart.linkE b hb).symm f).2.2, l) else 0
  have hv : ∀ x (i : FreeIdx b N), v x i = V x i.1 := fun x i => by simp only [hV, dif_pos i.2]
  have hVt : ∀ x a, inTree b (a.link 0) → V x a = 0 := fun x a h => by simp only [hV, dif_neg (not_not.2 h)]
  have hA : ∀ x ∈ S, ∀ a : CellIdx b N, V x a = A a.2.2 (a.link x) := by
    intro x hx a
    have hm : a.link x ∈ s := Finset.mem_map.2 ⟨(x, a.1, a.2.1), by simp [hx], rfl⟩
    simp only [A, if_pos hm]
    rw [← YMFlow.Lib.SUChart.linkE_apply b hb, Equiv.symm_apply_apply]
  have e1 : ∀ x x', ∑ i, ∑ j, v x i * P (x' - x) i j * v x' j = ∑ a : CellIdx b N, ∑ a' : CellIdx b N,
      V x a * (if a.2.2 = a'.2.2 then M (a.link x) (a'.link x') else 0) * V x' a' := by
    intro x x'
    simp only [hv, hP]
    rw [← YMFlow.Lib.SUChart.sum_free b _ fun j hj => Finset.sum_eq_zero fun a' _ => by rw [hVt x j hj]; ring]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← YMFlow.Lib.SUChart.sum_free b _ fun j hj => by rw [hVt x' j hj]; ring]
  have e2 : frm P S v v = ∑ l, ∑ e ∈ s, ∑ e' ∈ s, A l e * M e e' * A l e' := by
    unfold frm
    simp only [e1]
    calc _ = ∑ x ∈ S, ∑ a : CellIdx b N, ∑ x' ∈ S, ∑ a' : CellIdx b N,
          A a.2.2 (a.link x) * (if a.2.2 = a'.2.2 then M (a.link x) (a'.link x') else 0) * A a'.2.2 (a'.link x') := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x' hx' =>
            Finset.sum_congr rfl fun a' _ => ?_
          rw [hA x hx, hA x' hx']
      _ = ∑ e ∈ s, ∑ l, ∑ e' ∈ s, ∑ l', A l e * (if l = l' then M e e' else 0) * A l' e' := by
          rw [YMFlow.Lib.SUChart.sum_cells b hb S fun e l => ∑ x' ∈ S, ∑ a' : CellIdx b N,
            A l e * (if l = a'.2.2 then M e (a'.link x') else 0) * A a'.2.2 (a'.link x')]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun l _ => ?_
          rw [YMFlow.Lib.SUChart.sum_cells b hb S fun e' l' => A l e * (if l = l' then M e e' else 0) * A l' e']
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun e' _ => ?_
          rw [Fintype.sum_eq_single l fun l' hl => by rw [if_neg hl.symm]; ring, if_pos rfl]
  rw [e2]
  refine Finset.sum_nonneg fun l _ => hM s (A l) (fun e he => if_neg he) fun e he => ?_
  simp only [A]
  split_ifs
  · refine hVt _ _ ?_
    rw [← YMFlow.Lib.Graphs.inTree_link b ((YMFlow.Lib.SUChart.linkE b hb).symm e).1, ← YMFlow.Lib.SUChart.linkE_apply b hb, Equiv.apply_symm_apply]
    exact he
  · rfl

/-- A positive lower bound makes the symbol invertible. -/
theorem isUnit_of_lower {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) {c₀ : ℝ} (hc : 0 < c₀)
    (h : (M - (c₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) : IsUnit M := by
  have h1 : ((c₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast hc)
  have h2 := h1.add_posSemidef h
  rw [add_sub_cancel] at h2
  exact h2.isUnit

end YMFlow.Lib.Torus
