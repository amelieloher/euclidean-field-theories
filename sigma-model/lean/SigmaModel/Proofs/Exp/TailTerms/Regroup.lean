module

public import SigmaModel.Proofs.Exp.TailTerms.Jets

/-!
# Finite regrouping of kinetic tail jets (L1463–L1466, L1640)

At a fixed retained key the endpoints range over a finite set. Absolute
convergence of the scalar coefficient series justifies grouping before
differentiation.
-/

public section

namespace SigmaModel.ExpTail

open Classical Finset LocDerivative

variable {D I : Type}

@[expose] noncomputable def fibreCoeff (k : D → I) (c : D → ℝ) (i : I) : ℝ :=
  ∑' d, if k d = i then c d else 0

private theorem summable_fibre (k : D → I) (c : D → ℝ)
    (hc : Summable fun d => |c d|) (i : I) :
    Summable fun d => if k d = i then c d else 0 := by
  apply Summable.of_norm
  refine hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun d => ?_
  rw [Real.norm_eq_abs]
  split_ifs <;> simp

theorem regroup_coeff (K : Finset I) (k : D → I) (c : D → ℝ)
    (hc : Summable fun d => |c d|) (hk : ∀ d, k d ∉ K → c d = 0) (f : I → ℝ) :
    (∑' d, c d * f (k d)) = ∑ i ∈ K, fibreCoeff k c i * f i := by
  unfold fibreCoeff
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun i _ => (summable_fibre k c hc i).mul_right _)]
  apply tsum_congr
  intro d
  by_cases h : k d ∈ K
  · rw [Finset.sum_eq_single (k d)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun hn => (hn h).elim
  · rw [hk d h,zero_mul,Finset.sum_eq_zero]
    intro i hi
    simp

theorem fibre_abs_sum (K : Finset I) (k : D → I) (c : D → ℝ)
    (hc : Summable fun d => |c d|) :
    ∑ i ∈ K, |fibreCoeff k c i| ≤ ∑' d, |c d| := by
  have hs (i : I) : Summable fun d => if k d = i then |c d| else 0 :=
    hc.of_nonneg_of_le (fun _ => by split_ifs <;> simp) (fun _ => by split_ifs <;> simp)
  calc
    _ ≤ ∑ i ∈ K, ∑' d, if k d = i then |c d| else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold fibreCoeff
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (by
        simpa only [Real.norm_eq_abs, apply_ite abs, abs_zero] using hs i)).trans ?_
      apply le_of_eq
      apply tsum_congr
      intro d
      simp only [Real.norm_eq_abs, apply_ite abs, abs_zero]
    _ = ∑' d, ∑ i ∈ K, if k d = i then |c d| else 0 :=
      (Summable.tsum_finsetSum fun i _ => hs i).symm
    _ ≤ _ := (summable_sum fun i _ => hs i).tsum_le_tsum (fun d => by
      by_cases h : k d ∈ K
      · rw [Finset.sum_eq_single (k d)]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · exact fun hn => (hn h).elim
      · rw [Finset.sum_eq_zero]
        · exact abs_nonneg _
        · intro i hi
          have he : k d ≠ i := fun he => h (he.symm ▸ hi)
          simp [he]) hc

theorem finite_inner_smooth {G : Type} [AddCommGroup G] {m n : ℕ}
    (T : Periods G) (A : Fin m → G → Skew n) (V : Config G n)
    (K : Finset (EdgeOf G × EdgeOf G)) (c : EdgeOf G × EdgeOf G → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => ∑ p ∈ K, c p *
      inner ℝ (T.diff (rotateSpins A z V) p.1) (T.diff (rotateSpins A z V) p.2)) := by
  apply ContDiff.sum
  intro p _
  apply contDiff_const.mul
  apply ContDiff.inner ℝ <;> exact (tail_spin_smooth A V _).sub (tail_spin_smooth A V _)

theorem finite_inner_jet {G : Type} [AddCommGroup G] {m n : ℕ}
    (T : Periods G) (A : Fin m → G → Skew n) (V : Config G n)
    (K : Finset (EdgeOf G × EdgeOf G)) (c : EdgeOf G × EdgeOf G → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hu' : 8*u ≤ 1) (hm : m ≤ 8)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    JetBound 8 (fun z => ∑ p ∈ K, c p *
      inner ℝ (T.diff (rotateSpins A z V) p.1) (T.diff (rotateSpins A z V) p.2)) 0
      (4096 * ∑ p ∈ K, |c p|) 1 := by
  have hs (e : EdgeOf G) : ContDiff ℝ (⊤ : ℕ∞) (fun z => T.diff (rotateSpins A z V) e) :=
    (tail_spin_smooth A V _).sub (tail_spin_smooth A V _)
  have h (p : EdgeOf G × EdgeOf G) :=
    (tail_inner_jet T A V p.1 p.2 hu hu' hm hA).const_smul ((hs p.1).inner ℝ (hs p.2)) (c p)
  have ht := JetBound.sum (s := K) (fun p _ => h p)
    (fun p _ => ((hs p.1).inner ℝ (hs p.2)).const_smul (c p))
  convert ht using 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

end SigmaModel.ExpTail
