module

public import YMFlow.M1.Proofs.Sbar.Bound3
public import YMFlow.Lib.OneStep.OneStep04

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem sdiam_key_le (p : PointSym × Finset (Link (Torus L))) (hp : p ∈ idx L α) :
    sdiam (key p) ≤ sdiam p.2 + 1 := by
  obtain ⟨⟨hr1, hr2⟩, hne⟩ := (mem_idx p).1 hp
  have h1 := sdiam_imageSet_le p.1 (liftSet p.2)
  have h2 := sdiam_liftSet_le hne hr2
  unfold key
  omega

/-- Step `H1` of the fibre sum: the weighted norm of `ē_Y` is controlled by the weighted norms of the
terms which add up to it, given the bound of the norm of `ē_Y`. -/
theorem H1_of (j : ℕ) (Y : Finset (Link ℤ)) (s : ℝ≥0∞)
    (hs : s ≤ ENNReal.ofReal (Lib.OneStep.fac L) *
      ∑ p ∈ (idx L α).filter (fun p => key p = Y), supDeriv (d.E p.2) p.2 j) :
    ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) * s ≤
      (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Lib.OneStep.fac L)) *
        ∑ p ∈ (idx L α).filter (fun p => key p = Y), gp d j p := by
  calc ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) * s
      ≤ ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) *
        (ENNReal.ofReal (Lib.OneStep.fac L) *
          ∑ p ∈ (idx L α).filter (fun p => key p = Y), supDeriv (d.E p.2) p.2 j) := by gcongr
    _ = ENNReal.ofReal (Lib.OneStep.fac L) * ∑ p ∈ (idx L α).filter (fun p => key p = Y),
          ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) * supDeriv (d.E p.2) p.2 j := by
        rw [mul_left_comm, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (Lib.OneStep.fac L) * ∑ p ∈ (idx L α).filter (fun p => key p = Y),
          (ENNReal.ofReal (Real.exp c) * gp d j p) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun p hp => ?_) _
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        have hw := weight_le d j (sdiam Y) (sdiam p.2) (by rw [← h2]; exact sdiam_key_le p h1)
        unfold gp
        rw [← mul_assoc]
        exact mul_le_mul_left hw _
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

theorem bound_Z (f : Link ℤ) (j : ℕ) (hj : j ≤ 6) :
    (∑' (x : Pt ℤ) (Y : Finset (Link ℤ)), if (f.1 - x, f.2) ∈ Y then
      ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) * supDeriv (eY d.E α Y) Y j
      else 0) ≤ ENNReal.ofReal (4 * Real.exp c * α ^ (-1 - c)) := by
  refine total_le d j hj (fun (x : Pt ℤ) (Y : Finset (Link ℤ)) => (f.1 - x, f.2) ∈ Y)
    (fun _ Y => ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) *
      supDeriv (eY d.E α Y) Y j) (fun x Y _ => H1_of d j Y _ (eY_supDeriv_le d Y j hj))
    (fun Y a => ?_)
  refine tsum_ite_le (fun x : Pt ℤ => (f.1 - x, f.2) ∈ Y) (Y.image fun l => f.1 - l.1) ?_ a |>.trans ?_
  · intro x hx
    exact Finset.mem_image.2 ⟨_, hx, by simp⟩
  · gcongr
    exact Finset.card_image_le

theorem bound_T (hL4 : 4 ≤ (L : ℕ)) (f : Link (Torus L)) (j : ℕ) (hj : j ≤ 6) :
    (∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), if f ∈ torusImage x Y then
      ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) *
        supDeriv (torusTerm (eY d.E α Y) x) (torusImage x Y) j
      else 0) ≤ ENNReal.ofReal (4 * Real.exp c * α ^ (-1 - c)) := by
  have hF : ∀ F : Pt (Torus L) → ℝ≥0∞, ∑ x, F x = ∑' x, F x := fun F => (tsum_fintype F).symm
  rw [hF]
  refine total_le d j hj (fun (x : Pt (Torus L)) (Y : Finset (Link ℤ)) => f ∈ torusImage x Y)
    (fun x Y => ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * d.τ ^ j) *
      supDeriv (torusTerm (eY d.E α Y) x) (torusImage x Y) j)
    (fun x Y _ => H1_of d j Y _ (eT_supDeriv_le d hL4 x Y j hj)) (fun Y a => ?_)
  refine tsum_ite_le (fun x : Pt (Torus L) => f ∈ torusImage x Y)
    (Y.image fun l => f.1 - proj L l.1) ?_ a |>.trans ?_
  · intro x hx
    obtain ⟨l, hl, hfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨l, hl, ?_⟩
    rw [← hfl]
    simp
  · gcongr
    exact Finset.card_image_le

end

end YMFlow.M1.Sbar
