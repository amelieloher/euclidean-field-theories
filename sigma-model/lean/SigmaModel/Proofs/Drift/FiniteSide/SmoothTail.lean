module

public import SigmaModel.Proofs.Drift.FiniteSide.Smooth
public import SigmaModel.Proofs.Drift.FiniteSide.Support

/-!
# Summing the large smooth supports in `DriftFiniteSide`

L2671–L2676 uses the exponential load budget for supports which have
no small lift to the plane.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

/-- A torus support can be represented by a plane support in a ball of radius `w / 4`. -/
@[expose] def HasSmallLift (T : Periods G) (w : ℝ) (P : Finset G) : Prop :=
  ∃ Q : Finset Lattice, IsSmallSet w Q ∧ Q.image T.proj = P

omit [Fintype G] in
private theorem nonempty_of_no_smallLift (T : Periods G) (w : ℝ) (P : Finset G)
    (h : ¬ HasSmallLift T w P) : P.Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  subst P
  exact h ⟨∅, ⟨0, by simp⟩, by simp⟩

theorem smooth_large_jet_sum {T : Periods G} {F : TermFamily ℝ n G}
    {w u δ : ℝ} {M : ℕ} (hT : T.Long w) (hw : 4 ≤ w) (hM : 1 ≤ M) (hu : 0 < u)
    (hF : F.IsRegular T 8 M u 64 δ) (o y z : G) {e v : Amb n} (h : IsFrame e v) :
    (∑ p : Finset G × Finset (EdgeOf G),
      if HasSmallLift T w p.1 then 0
      else |angleHessian (termAngles (F o p.1 p.2) h) (Pi.single y 1) (Pi.single z 1)|) ≤
      (δ / u ^ 2) * Real.exp (-(4 * w / (M : ℝ))) := by
  obtain ⟨N, hN, hsum⟩ := hF.bound
  let L := (Finset.univ : Finset (Finset G × Finset (EdgeOf G))).filter
    (fun p => ¬ HasSmallLift T w p.1)
  let E := Real.exp (-(4 * w / (M : ℝ))) / u ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hload := (SmallSupport.proof G T w M hM hT hw).1
  have hM₀ : 0 < (M : ℝ) := by exact_mod_cast hM
  have hfilter (J : Finset G × Finset (EdgeOf G) → ℝ) :
      (∑ p, if HasSmallLift T w p.1 then 0 else J p) = ∑ p ∈ L, J p := by
    simp only [L, Finset.sum_filter, ite_not]
  rw [hfilter]
  calc
    _ ≤ ∑ p ∈ L, E * (Real.exp (64 * T.load M p.1) * N o p.1 p.2) := by
      apply Finset.sum_le_sum
      intro p hp
      have hP := (Finset.mem_filter.mp hp).2
      have hb := termAngles_hessian_bound hF hu o p.1 p.2 h (hN o p.1 p.2) y z
      have hn : 0 ≤ N o p.1 p.2 := by
        have h := (le_div_iff₀ (pow_pos hu 2)).mp ((abs_nonneg _).trans hb)
        simpa only [zero_mul] using h
      have hsize := hload p.1 (nonempty_of_no_smallLift T w p.1 hP) hP
      have hr : 4 * w / (M : ℝ) ≤ 64 * (T.load M p.1 : ℝ) := by
        rw [div_le_iff₀ hM₀]
        linarith only [hsize]
      refine hb.trans ?_
      rw [show E * (Real.exp (64 * T.load M p.1) * N o p.1 p.2) =
        N o p.1 p.2 / u ^ 2 * Real.exp (64 * T.load M p.1 - 4 * w / (M : ℝ)) by
        dsimp [E]
        rw [sub_eq_add_neg, Real.exp_add]
        ring]
      exact le_mul_of_one_le_right (div_nonneg hn (sq_nonneg _))
        (Real.one_le_exp (sub_nonneg.mpr hr))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hsum o L) hE).trans_eq (by dsimp [E]; ring)

end SigmaModel.DriftFiniteSide
