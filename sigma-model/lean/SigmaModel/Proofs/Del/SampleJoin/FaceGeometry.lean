module

public import SigmaModel.Proofs.Del.SampleJoin.SampleGeometry
public import SigmaModel.Proofs.Del.SampleJoin.ProfileScale

/-!
# Rounding a continuum centre to a face for DelSampleJoin

The displacement to the face is at most one mesh and the face coordinates
agree with the common nodal lift, P2:L4509.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

variable {R : ℕ} [NeZero R]

/-- In the common injective lift, a face centre is half a lattice spacing from
its upper-right site in each coordinate. -/
@[expose] noncomputable def facePoint (h : ℝ) (o p : Site R R) : E2 :=
  nodePoint h o p - h • faceSite (0, 0)

private theorem rounding_bound {h z : ℝ} (hh : 0 < h) :
    let i := ⌊z / h⌋ + 1
    |h * ((i : ℝ) - 1 / 2) - z| ≤ h / 2 := by
  dsimp only
  have hl := (le_div_iff₀ hh).mp (Int.floor_le (z / h))
  have hu := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z / h))
  push_cast
  exact abs_le.mpr ⟨by nlinarith only [hu], by nlinarith only [hl]⟩

theorem exists_facePoint_near {h : ℝ} (hh : 0 < h) (o : Site R R) (z : E2)
    (hside : 2 * (‖z‖ / h + 1) < R) : ∃ p, ‖facePoint h o p - z‖ ≤ h := by
  let i := ⌊z 0 / h⌋ + 1
  let j := ⌊z 1 / h⌋ + 1
  have hcoord (a : Fin 2) : |z a| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z a
  have hsmall (a : Fin 2) : 2 * (⌊z a / h⌋ + 1).natAbs < R := by
    have ha := rounding_bound (z := z a) hh
    dsimp only at ha
    have haf : |h * ((⌊z a / h⌋ + 1 : ℤ) : ℝ) - z a| ≤ h := by
      have e : h * ((⌊z a / h⌋ + 1 : ℤ) : ℝ) - z a =
          (h * (((⌊z a / h⌋ + 1 : ℤ) : ℝ) - 1 / 2) - z a) + h / 2 := by ring
      rw [e]
      have ht := abs_add_le
        (h * (((⌊z a / h⌋ + 1 : ℤ) : ℝ) - 1 / 2) - z a) (h / 2)
      rw [abs_of_pos (by positivity : 0 < h / 2)] at ht
      linarith only [ht, ha]
    have hm₂ : |h * ((⌊z a / h⌋ + 1 : ℤ) : ℝ)| ≤ h + ‖z‖ := by
      exact (by
        simpa only [sub_add_cancel] using abs_add_le (h * ((⌊z a / h⌋ + 1 : ℤ) : ℝ) - z a) (z a) :
          |h * ((⌊z a / h⌋ + 1 : ℤ) : ℝ)| ≤ _).trans (add_le_add haf (hcoord a))
    rw [abs_mul, abs_of_pos hh] at hm₂
    have hm₃ : |((⌊z a / h⌋ + 1 : ℤ) : ℝ)| ≤ ‖z‖ / h + 1 := by
      calc
        _ ≤ (‖z‖ + h) / h := (le_div_iff₀ hh).mpr (by linarith only [hm₂])
        _ = ‖z‖ / h + 1 := by rw [add_div, div_self hh.ne']
    have hn := (mul_le_mul_of_nonneg_left hm₃ (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hside
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hn
    exact_mod_cast hn
  refine ⟨o + ((i : ZMod R), (j : ZMod R)), ?_⟩
  have hlift :
      nodePoint h o (o + ((i : ZMod R), (j : ZMod R))) =
        h • WithLp.toLp 2 ![(i : ℝ), (j : ℝ)] := by
    simp only [nodePoint, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rw [MovesMixture.valMinAbs_cast_of_small (a := i) (hsmall 0),
      MovesMixture.valMinAbs_cast_of_small (a := j) (hsmall 1)]
  rw [facePoint, hlift]
  apply (sq_le_sq₀ (norm_nonneg _) hh.le).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, faceSite,
    Int.cast_zero, zero_add]
  have hi := rounding_bound (z := z 0) hh
  have hj := rounding_bound (z := z 1) hh
  dsimp only at hi hj
  have h₁ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hi
  have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hj
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁, h₂, sq_nonneg h]

private theorem wrap_sub_eq {u v o : ZMod R}
    (h : 2 * ((u - o).valMinAbs.natAbs + (v - o).valMinAbs.natAbs) < R) :
    (u - v).valMinAbs = (u - o).valMinAbs - (v - o).valMinAbs := by
  have he : (((u - o).valMinAbs - (v - o).valMinAbs : ℤ) : ZMod R) = u - v := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    abel
  have hn : 2 * ((u - o).valMinAbs - (v - o).valMinAbs).natAbs < R := by omega
  rw [← he, MovesMixture.valMinAbs_cast_of_small hn]

theorem nodePoint_sub_facePoint (h : ℝ) {o p x : Site R R}
    (hside : 2 * (siteDist x o + siteDist p o) < R) :
    nodePoint h o x - facePoint h o p = h • faceOffset p x := by
  have hside' := hside
  unfold siteDist at hside'
  have h₁ := wrap_sub_eq (u := x.1) (v := p.1) (o := o.1) (by omega)
  have h₂ := wrap_sub_eq (u := x.2) (v := p.2) (o := o.2) (by omega)
  ext i
  fin_cases i <;> simp [facePoint, nodePoint, faceOffset, faceSite, h₁, h₂] <;> ring

theorem testSquare_subset_ball {D s : ℝ} (p : Site R R) :
    testSquare D s p ⊆ ball p (Nat.ceil (20 * D * s) + 1) := by
  intro x hx
  simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have h₁ := hx 0
  have h₂ := hx 1
  simp only [faceOffset, faceSite, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h₁ h₂
  rw [JoinCutoff.mem_ball_iff]
  change max (x.1 - p.1).valMinAbs.natAbs (x.2 - p.2).valMinAbs.natAbs ≤ _
  rw [max_le_iff]
  constructor
  · have h : |((x.1 - p.1).valMinAbs : ℝ)| ≤ (Nat.ceil (20 * D * s) : ℝ) + 1 := by
      rw [abs_le] at h₁ ⊢
      exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact_mod_cast h
  · have h : |((x.2 - p.2).valMinAbs : ℝ)| ≤ (Nat.ceil (20 * D * s) : ℝ) + 1 := by
      rw [abs_le] at h₂ ⊢
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact_mod_cast h

end SigmaModel.DelSampleJoin
