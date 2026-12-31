module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.S1314.Compare.LowJumps

/-! The torus–lattice first-variation comparison (e.compare), paper lines 4474–4482 and 4539. -/

public section

open Set MeasureTheory

namespace Phi44.Proofs

open WalkComparison

private theorem delta_reduce {L R : ℕ} [NeZero L] (hR : R < L) {x : Site} (hx : x ∈ box R) :
    delta (toTorusSite L x) = delta x := by
  have he : toTorusSite L x = 0 ↔ x = 0 := by
    refine ⟨fun h => ?_, fun h => h ▸ Walk.toTorusSite_zero L⟩
    funext i
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) L).mp (congrFun h i)
    have hbound := (Walk.mem_box_iff R x).mp hx i
    have hd := Int.natAbs_dvd_natAbs.mpr hdiv
    by_contra hn
    have hn' : 0 < (x i).natAbs := by
      simpa only [Pi.zero_apply, Int.natAbs_pos] using hn
    have hh := Nat.le_of_dvd hn' (by simpa using hd : L ∣ (x i).natAbs)
    omega
  simp only [delta, he]

private theorem next_mem_box {R : ℕ} {x : Site} (hx : x ∈ box R) (d : Walk.Direction) :
    latticeNext x d ∈ box (R + 1) := by
  refine (Walk.mem_box_iff _ _).mpr fun i => ?_
  have hi := (Walk.mem_box_iff _ _).mp hx i
  have hstep : -(1 : ℤ) ≤ Walk.step d i ∧ Walk.step d i ≤ 1 := by
    rcases d with ⟨j, b⟩
    by_cases h : i = j <;> cases b <;> simp [Walk.step, unitVec, h]
  change -(↑(R + 1) : ℤ) ≤ x i + Walk.step d i ∧ x i + Walk.step d i ≤ ↑(R + 1)
  omega

/-- A backward expansion of length n starting in box R sees the same initial delta
on the torus and on the lattice when R + n < L. -/
private theorem short_term_reduce {L : ℕ} [NeZero L] (c : ℝ → TorusField L)
    (n R : ℕ) (hR : R + n < L) (x : Site) (hx : x ∈ box R) (s : ℝ) :
    jumpTerm (torusNext L) c delta n s (toTorusSite L x) =
      jumpTerm latticeNext (fun r y => c r (toTorusSite L y)) delta n s x := by
  induction n generalizing R x s with
  | zero =>
    simp only [jumpTerm, primitive, delta_reduce (show R < L by omega) hx]
  | succ n ih =>
    simp only [jumpTerm, jump, primitive]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    apply congrArg (fun z : ℝ => Real.exp (∫ s in (0 : ℝ)..r, c s (toTorusSite L x)) * z)
    apply Finset.sum_congr rfl
    intro d _
    have he : torusNext L (toTorusSite L x) d = toTorusSite L (latticeNext x d) :=
      (Walk.toTorusSite_add L x (Walk.step d)).symm
    rw [he, ih (R + 1) (by omega) _ (next_mem_box hx d) r]

private theorem strip_rescale {X Y : Type*} (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ)
    {t a S : ℝ} (x : X) (y : Y)
    (h : |rescale a u t x - rescale a v t y| ≤ Real.exp (8 * t) * S) :
    |u t x - v t y| ≤ Real.exp (a * t) * S := by
  simp only [rescale, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le] at h
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos ((a - 8) * t)).le
  rw [← mul_assoc, ← Real.exp_add, show (a - 8) * t + (8 - a) * t = 0 by ring,
    Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add,
    show (a - 8) * t + 8 * t = a * t by ring] at hmul
  exact hmul

/-- The pointwise torus–lattice form of (e.compare), conditional on the specified background inputs. -/
theorem torusLatticeWalkComparison_of (h1 : Phi44.LatticeWalkSeriesDomain.Stmt)
    (_h2 : Phi44.WalkBounds.Stmt) : Phi44.TorusLatticeWalkComparison.Stmt := by
  intro L _ ρ hL lam lam' V u V' u' hV hlo hu hV' hlo' hu' hg t ht
  let a := |lam| + |lam'|
  let c := kill a V
  let c' := kill a V'
  let lift (s : ℝ) (x : Site) := c s (toTorusSite L x)
  let D (s : ℝ) := ∑ y ∈ comparisonBall ρ, walkKernel s y * |V s (toTorusSite L y) - V' s y|
  have hD : ContinuousOn D (Ici 0) :=
    continuousOn_finsetSum _ fun y _ => (h1.1 y).mul ((hV _).sub (hV' y)).abs
  have hI : IntervalIntegrable D volume 0 t :=
    (hD.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  refine ⟨hI, fun x hx => ?_⟩
  have ha : -lam ≤ a := by dsimp [a]; linarith only [neg_le_abs lam, abs_nonneg lam']
  have ha' : -lam' ≤ a := by dsimp [a]; linarith only [neg_le_abs lam', abs_nonneg lam]
  have hc := kill_continuous (a := a) hV
  have hc' := kill_continuous (a := a) hV'
  have hn := kill_nonneg ha hlo
  have hn' := kill_nonneg ha' hlo'
  have hs₁ := torus_hasSum hV hlo ha hu ht (toTorusSite L x)
  have hs₂ := lattice_hasSum hV' hlo' ha' hu' ht (hg t ht) x
  have hi₁ : rescale a u 0 = delta := by
    funext y
    simp [rescale, hu.1, delta, Pi.single_apply]
  have hi₂ : rescale a u' 0 = delta := by
    funext y
    simp [rescale, hu'.1, delta, Pi.single_apply]
  have htail := ((h1.2 t ht).2.2 ρ).summable
  let U := ∑ k ∈ Finset.range ρ, jumpTerm latticeNext lift delta k t x
  let U' := ∑ k ∈ Finset.range ρ, jumpTerm latticeNext c' delta k t x
  have hU : (∑ k ∈ Finset.range ρ, jumpTerm (torusNext L) c delta k t (toTorusSite L x)) = U := by
    apply Finset.sum_congr rfl
    intro k hk
    have hK := Finset.mem_range.mp hk
    exact short_term_reduce c k ρ (by omega) x (Walk.mem_box_of_dist_le hx le_rfl) t
  have htail₁ : |rescale a u t (toTorusSite L x) - U| ≤ expTail t ρ := by
    have h := jumpTerm_tail (torusNext L) hc hn (u := rescale a u)
      (fun y => by rw [hi₁]; exact delta_mem y) ht (toTorusSite L x)
      (by rw [hi₁]; exact hs₁) ρ htail
    rwa [hi₁, hU] at h
  have htail₂ : |rescale a u' t x - U'| ≤ expTail t ρ := by
    have h := jumpTerm_tail latticeNext hc' hn' (u := rescale a u')
      (fun y => by rw [hi₂]; exact delta_mem y) ht x
      (by rw [hi₂]; exact hs₂) ρ htail
    rwa [hi₂] at h
  have hD_eq : (∫ s in (0 : ℝ)..t,
      ∑ y ∈ comparisonBall ρ, walkKernel s y * |lift s y - c' s y|) =
      ∫ s in (0 : ℝ)..t, D s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    apply Finset.sum_congr rfl
    intro y _
    simp only [lift, c, c', kill_eq hs.1, add_sub_add_left_eq_sub]
  have hshort := low_jump_compare ρ (fun y => hc (toTorusSite L y)) hc'
    (fun s hs y => hn s hs (toTorusSite L y)) hn' ht x hx
  rw [hD_eq] at hshort
  have hE : 1 ≤ Real.exp (8 * t) := Real.one_le_exp (by positivity)
  have hT : 0 ≤ expTail t ρ := by
    exact tsum_nonneg fun k => by split <;> positivity
  apply strip_rescale (a := a)
  calc
    _ ≤ |rescale a u t (toTorusSite L x) - U| + |U - U'| + |rescale a u' t x - U'| := by
      have h := abs_add_le (rescale a u t (toTorusSite L x) - U) (U - U')
      have h' := abs_sub (rescale a u t (toTorusSite L x) - U + (U - U')) (rescale a u' t x - U')
      rw [show rescale a u t (toTorusSite L x) - U + (U - U') - (rescale a u' t x - U') =
        rescale a u t (toTorusSite L x) - rescale a u' t x by ring] at h'
      linarith only [h, h']
    _ ≤ Real.exp (8 * t) * ((∫ s in (0 : ℝ)..t, D s) + 2 * expTail t ρ) := by
      have hb := mul_le_mul_of_nonneg_right hE hT
      linarith only [htail₁, htail₂, hshort, hb]

end Phi44.Proofs
