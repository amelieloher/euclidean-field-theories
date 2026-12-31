module

public import SigmaModel.Proofs.Drift.JetDefects.SquarePath
public import SigmaModel.Proofs.Drift.JetDefects.Coefficients
import SigmaModel.Proofs.Drift.MapFolding.SchurFold

/-!
# Matched finite actions for DriftFiniteJetDefects, L2238–2244 and L2424–2440
-/

public section

open Filter
open scoped Matrix Topology ENNReal

namespace SigmaModel.DriftJetDefects

noncomputable section

/-- The two local series, matched plane map, and finite winding certificate. -/
structure Comparison (d L s : ℕ) [NeZero L] [NeZero s] extends SquareInput d L s where
  hd : 0 < d
  hs : 3 ≤ s
  T' : DriftSeries d Lattice
  hT' : IsDriftJetLocal h T'
  M : ℝ → DriftTensors d Lattice
  α : ℝ
  ζ : ℝ
  E : ℝ
  c : ℝ
  hE : 0 < E
  hc : 0 < c
  hMatch : DriftMapMatches M T' α ζ
  hJet : DriftMapJetBound φ L T M E c

namespace Comparison

variable {d L s : ℕ} [NeZero L] [NeZero s] (D : Comparison d L s)

@[expose] def r := driftCoupling D.α D.ζ
@[expose] def W (t : ℝ) := (D.T'.eval (t / D.r t)).fold D.toSquareInput.P'
@[expose] def fine (m : ℕ) (t : ℝ) := driftFiniteMap D.toSquareInput.Q (D.toSquareInput.V t) t m
@[expose] def coarse (m : ℕ) (t : ℝ) : DriftTensor d (Site s s) m :=
  fun I w => D.r t * (D.W t).entry m I w
@[expose] def defect (m : ℕ) (t : ℝ) : DriftTensor d (Site s s) m :=
  fun I w => D.fine m t I w - D.coarse m t I w

theorem coarse_scalar_symmetric (t : ℝ) : (Matrix.of (D.W t).K).IsSymm :=
  fold_scalar_symmetric D.hh D.hT' _ _

theorem coarse_multilinear (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (t : ℝ) (I : Fin m → Site s s) :
    ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, D.coarse m t I w = A w := by
  rcases hm with rfl | rfl | rfl
  · let K := Matrix.of (D.W t).K
    have hsym (x y : Site s s) : K x y = K y x :=
      congrFun (congrFun (D.coarse_scalar_symmetric t).eq y) x
    obtain ⟨A, hA⟩ := derivative_multilinear (m := 2)
      (driftFiniteQuadratic (d := d) K) I
    refine ⟨D.r t • A, fun w => ?_⟩
    have he := DriftMapFold.quadratic_entry K hsym I w (d := d)
    change driftDerivative (driftFiniteQuadratic K) I w = _ at he
    change D.r t * (K (I 0) (I 1) * inner ℝ (w 0) (w 1)) = D.r t * A w
    rw [← he, hA]
  · obtain ⟨A, hA⟩ := fold_quartic_multilinear D.hh D.hT'
      D.toSquareInput.P' (t / D.r t) I
    refine ⟨D.r t • A, fun w => ?_⟩
    change D.r t * (D.W t).F I w = D.r t * A w
    exact congrArg (D.r t * ·) (hA w)
  · obtain ⟨A, hA⟩ := fold_sextic_multilinear D.hh D.hT'
      D.toSquareInput.P' (t / D.r t) I
    refine ⟨D.r t • A, fun w => ?_⟩
    change D.r t * (D.W t).G I w = D.r t * A w
    exact congrArg (D.r t * ·) (hA w)

theorem coarse_smooth (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    ContDiffAt ℝ 2 (fun t => D.coarse m t I w) 0 := by
  have hr : ContDiffAt ℝ 2 D.r 0 := by unfold r driftCoupling; fun_prop
  have hz : D.r 0 = 1 := by simp [r, driftCoupling]
  let u (t : ℝ) := t / D.r t
  have hu : ContDiffAt ℝ 2 u 0 := contDiffAt_id.div hr (by rw [hz]; norm_num)
  have hu₀ : u 0 = 0 := by simp [u]
  rcases hm with rfl | rfl | rfl
  · have hK := fold_scalar_smooth D.hh D.hT' D.toSquareInput.P' (I 0) (I 1) 2
    have hK' : ContDiffAt ℝ 2
        (fun t => ((D.T'.eval (u t)).fold D.toSquareInput.P').K (I 0) (I 1)) 0 :=
      (show ContDiffAt ℝ 2
        (fun t => ((D.T'.eval t).fold D.toSquareInput.P').K (I 0) (I 1)) (u 0) by
        rw [hu₀]
        exact hK).comp 0 hu
    exact hr.mul (hK'.mul contDiffAt_const)
  · have hF := fold_quartic_smooth D.hh D.hT' D.toSquareInput.P' I w 2
    have hF' := (show ContDiffAt ℝ 2
      (fun t => ((D.T'.eval t).fold D.toSquareInput.P').F I w) (u 0) by
      rw [hu₀]
      exact hF).comp 0 hu
    exact hr.mul hF'
  · change ContDiffAt ℝ 2 (fun t => D.r t * driftFoldTensor D.toSquareInput.P' D.T'.G I w) 0
    exact hr.mul contDiffAt_const

theorem fine_smooth (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    ContDiffAt ℝ 2 (fun t => D.fine m t I w) 0 :=
  D.toSquareInput.map_smooth m hm I w

theorem defect_slot_smooth (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → Site s s × Fin d) :
    ContDiffAt ℝ 2 (fun t => slotEntry (D.defect m t) I) 0 :=
  (D.fine_smooth m hm _ _).sub (D.coarse_smooth m hm _ _)

theorem coarse_matched (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : ℕ) (hj : j < 4 - m / 2) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    iteratedDeriv j (fun t => D.coarse m t I w) 0 =
      ((driftMapTimeJet D.M j).fold D.toSquareInput.P').entry m I w := by
  rcases hm with rfl | rfl | rfl
  · have hj' : j < 3 := by omega
    have hK := scalar_matched_fold D.hd D.hh D.hT' D.hMatch D.toSquareInput.P'
      j hj' (I 0) (I 1)
    let f (t : ℝ) := D.r t * (D.W t).K (I 0) (I 1)
    have hr : ContDiffAt ℝ j D.r 0 := by unfold r driftCoupling; fun_prop
    have hu : ContDiffAt ℝ j (fun t => t / D.r t) 0 :=
      contDiffAt_id.div hr (by simp [r, driftCoupling])
    have hks : ContDiffAt ℝ j
        (fun t => ((D.T'.eval t).fold D.toSquareInput.P').K (I 0) (I 1)) (0 / D.r 0) := by
      rw [zero_div]
      exact fold_scalar_smooth D.hh D.hT' D.toSquareInput.P' (I 0) (I 1) j
    have hf : ContDiffAt ℝ j f 0 := by
      change ContDiffAt ℝ j (fun t => D.r t *
        ((D.T'.eval (t / D.r t)).fold D.toSquareInput.P').K (I 0) (I 1)) 0
      have hz := hks.comp 0 hu
      exact hr.mul (by simpa only [Function.comp_def] using hz)
    have he : (fun t => D.coarse 2 t I w) = fun t => inner ℝ (w 0) (w 1) * f t := by
      funext t
      change D.r t * ((D.W t).K (I 0) (I 1) * inner ℝ (w 0) (w 1)) = _
      unfold f
      ring
    rw [he, iteratedDeriv_const_mul _ hf]
    change inner ℝ (w 0) (w 1) * iteratedDeriv j f 0 =
      ((driftMapTimeJet D.M j).fold D.toSquareInput.P').K (I 0) (I 1) *
        inner ℝ (w 0) (w 1)
    rw [hK]
    exact mul_comm _ _
  · exact (quartic_matched_fold D.hh D.hT' D.hMatch D.toSquareInput.P' j
      (by omega) I w).symm
  · have hj' : j = 0 := by omega
    subst j
    rw [iteratedDeriv_zero]
    change D.r 0 * (D.W 0).G I w = ((driftMapTimeJet D.M 0).fold D.toSquareInput.P').G I w
    rw [sextic_matched_fold D.hMatch]
    simp [r, W, driftCoupling]

theorem defect_entry_bound (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : ℕ) (hj : j < 4 - m / 2) (I : Fin m → Site s s × Fin d) :
    |iteratedDeriv j (fun t => slotEntry (D.defect m t) I) 0| ≤ D.E * Real.exp (-D.c * s) := by
  have hj' : j ≤ 2 := by rcases hm with rfl | rfl | rfl <;> omega
  have hj'' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj'
  change |iteratedDeriv j (fun t => D.fine m t (fun i => (I i).1)
    (fun i => EuclideanSpace.single (I i).2 1) - D.coarse m t (fun i => (I i).1)
    (fun i => EuclideanSpace.single (I i).2 1)) 0| ≤ _
  rw [iteratedDeriv_fun_sub ((D.fine_smooth m hm _ _).of_le hj'')
    ((D.coarse_smooth m hm _ _).of_le hj''), D.coarse_matched m hm j hj]
  have hb := (D.hJet.2.2.2 s D.hs).2 m hm j hj
  exact tensorNorm_entry _ _ (mul_nonneg D.hE.le (Real.exp_pos _).le) hb I

theorem leading_quadratic :
    (1 - D.toSquareInput.Q * (D.toSquareInput.H 0)⁻¹ * D.toSquareInput.Qᵀ) =
      Matrix.of ((D.T'.eval 0).fold D.toSquareInput.P').K := by
  let Q := D.toSquareInput.Q
  let S : Matrix (Site s s) (Site s s) ℝ :=
    1 - Q * (D.toSquareInput.H 0)⁻¹ * Qᵀ
  have hC : ((D.toSquareInput.H 0)⁻¹ : Matrix _ _ ℝ).PosSemidef :=
    D.toSquareInput.initial_precision.inv.posSemidef
  have hCt : ((D.toSquareInput.H 0)⁻¹)ᵀ = (D.toSquareInput.H 0)⁻¹ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.isHermitian.eq
  have hs : Sᵀ = S := by
    simp only [S, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hCt, Matrix.mul_assoc]
  have hsym (x y : Site s s) : S x y = S y x := congrFun (congrFun hs y) x
  let e : Amb d := EuclideanSpace.single ⟨0, D.hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  ext x y
  have hzero := (D.hJet.2.2.2 s D.hs).1 ![x,y] (fun _ => e)
  have hmap := DriftMapFold.zero_time_scalar_entry Q (D.toSquareInput.V 0) hsym
    ![x,y] (fun _ => e)
  change D.fine 2 0 ![x,y] (fun _ => e) = S x y * inner ℝ e e at hmap
  have hmatch := D.coarse_matched 2 (Or.inl rfl) 0 (by decide) ![x,y] (fun _ => e)
  change D.fine 2 0 ![x,y] (fun _ => e) = _ at hzero
  have hjet0 : driftMapTimeJet D.M 0 = D.M 0 := by
    cases e : D.M 0
    simp [driftMapTimeJet, iteratedDeriv_zero, e]
  rw [hjet0] at hmatch
  change D.fine 2 0 ![x,y] (fun _ => e) =
    ((D.M 0).fold D.toSquareInput.P').entry 2 ![x,y] (fun _ => e) at hzero
  rw [← hmatch, iteratedDeriv_zero] at hzero
  change D.fine 2 0 ![x,y] (fun _ => e) = D.r 0 *
    ((D.W 0).K x y * inner ℝ e e) at hzero
  have hh : S x y = (D.W 0).K x y := by
    simpa only [fine, r, driftCoupling, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      one_mul, real_inner_self_eq_norm_sq, he, one_pow, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hmap.symm.trans hzero
  change S x y = ((D.T'.eval 0).fold D.toSquareInput.P').K x y
  simpa only [W, zero_div] using hh

end Comparison

end

end SigmaModel.DriftJetDefects
