module

public import YMFlow.M1.Proofs.ManySteps.Expect
public import YMFlow.M1.Proofs.ManySteps.Part
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import YMFlow.Lib.Gaussian.Gaussian03

/-!
# A multilinear form applied to absolutely convergent series

`G(Σ_f a_1(f) u_1(f), …, Σ_f a_l(f) u_l(f)) = Σ_{f_1..f_l} Π a_s(f_s) G(u_1(f_1), …, u_l(f_l))`.
-/

@[expose] public section

noncomputable section

open YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

/-- The product of the sums is the sum over the tuples of the products. -/
theorem pi_prod_tsum {ι : Type} (l : ℕ) :
    ∀ (x : Fin l → ι → ℝ), (∀ s, Summable fun f => |x s f|) →
    Summable (fun fs : Fin l → ι => ∏ s, |x s (fs s)|) ∧
      ∏ s, ∑' f, x s f = ∑' fs : Fin l → ι, ∏ s, x s (fs s) := by
  induction l with
  | zero =>
    intro x _
    refine ⟨Summable.of_finite, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [tsum_eq_single (fun i => i.elim0)]
    intro b hb
    exact absurd (funext fun i => i.elim0) hb
  | succ n ih =>
    intro x hx
    obtain ⟨hs, he⟩ := ih (fun s => x s.succ) (fun s => hx s.succ)
    have hsum : Summable fun p : ι × (Fin n → ι) =>
        |x 0 p.1| * ∏ s : Fin n, |x s.succ (p.2 s)| :=
      Summable.mul_of_nonneg (f := fun f => |x 0 f|)
        (g := fun fs : Fin n → ι => ∏ s : Fin n, |x s.succ (fs s)|) (hx 0) hs
        (fun f => abs_nonneg (x 0 f))
        (fun fs => Finset.prod_nonneg fun s _ => abs_nonneg (x s.succ (fs s)))
    have hcons : ∀ p : ι × (Fin n → ι),
        ∏ s : Fin (n + 1), |x s ((Fin.consEquiv (fun _ : Fin (n + 1) => ι) p) s)| =
          |x 0 p.1| * ∏ s : Fin n, |x s.succ (p.2 s)| := by
      intro p
      simp [Fin.prod_univ_succ, Fin.consEquiv_apply]
    constructor
    · exact ((Fin.consEquiv (fun _ : Fin (n + 1) => ι)).summable_iff).1
        (hsum.congr fun p => (hcons p).symm)
    · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).tsum_eq]
      have hnorm : ∀ p : ι × (Fin n → ι),
          ∏ s : Fin (n + 1), x s ((Fin.consEquiv (fun _ : Fin (n + 1) => ι) p) s) =
            x 0 p.1 * ∏ s : Fin n, x s.succ (p.2 s) := by
        intro p
        simp [Fin.prod_univ_succ, Fin.consEquiv_apply]
      simp_rw [hnorm]
      rw [Fin.prod_univ_succ, he]
      have h1 : Summable fun f => ‖x 0 f‖ := (hx 0).congr fun f => (Real.norm_eq_abs _).symm
      have h2 : Summable fun fs : Fin n → ι => ‖∏ s : Fin n, x s.succ (fs s)‖ :=
        hs.congr fun fs => by rw [Real.norm_eq_abs, Finset.abs_prod]
      rw [tsum_mul_tsum_of_summable_norm h1 h2]

/-- A multilinear form applied to absolutely convergent series. -/
theorem multi_expand {ι : Type} {l : ℕ}
    (G : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (a : Fin l → ι → ℝ)
    (u : Fin l → ι → Lie N) (hs : ∀ s, Summable fun f => |a s f| * ‖u s f‖) :
    Summable (fun fs : Fin l → ι => ∏ s, (|a s (fs s)| * ‖u s (fs s)‖)) ∧
    G (fun s => ∑' f, a s f • u s f) =
      ∑' fs : Fin l → ι, (∏ s, a s (fs s)) * G (fun s => u s (fs s)) := by
  classical
  have hsu : ∀ s, Summable fun f => a s f • u s f := fun s =>
    Summable.of_norm (((hs s).congr fun f => by rw [norm_smul, Real.norm_eq_abs]))
  have hprod : Summable (fun fs : Fin l → ι => ∏ s, (|a s (fs s)| * ‖u s (fs s)‖)) := by
    have := (pi_prod_tsum l (fun s f => |a s f| * ‖u s f‖) (fun s => (hs s).congr fun f =>
      (abs_of_nonneg (by positivity)).symm)).1
    exact this.congr fun fs => by
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [abs_of_nonneg (by positivity)]
  refine ⟨hprod, ?_⟩
  -- the coordinates of the series
  let x : Fin l → LieIdx N → ι → ℝ := fun s c f => a s f * inner ℝ (lieBasis N c) (u s f)
  have hx : ∀ s c, Summable fun f => |x s c f| := by
    intro s c
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun f => ?_) (hs s)
    simp only [x, abs_mul]
    gcongr
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 c, one_mul]
  have hcoord : ∀ s c, inner ℝ (lieBasis N c) (∑' f, a s f • u s f) = ∑' f, x s c f := by
    intro s c
    have := (innerSL ℝ (lieBasis N c)).map_tsum (hsu s)
    simpa [x, inner_smul_right] using this
  rw [Lib.Gaussian.form_expand G]
  have hG : ∀ fs : Fin l → ι, G (fun s => u s (fs s)) = ∑ idx : Fin l → LieIdx N,
      (∏ s, inner ℝ (lieBasis N (idx s)) (u s (fs s))) * G (fun s => lieBasis N (idx s)) := fun fs => Lib.Gaussian.form_expand G _
  simp_rw [hcoord]
  have hps : ∀ idx : Fin l → LieIdx N, ∏ s, ∑' f, x s (idx s) f =
      ∑' fs : Fin l → ι, ∏ s, x s (idx s) (fs s) := fun idx =>
    (pi_prod_tsum l (fun s => x s (idx s)) (fun s => hx s (idx s))).2
  have hpsum : ∀ idx : Fin l → LieIdx N, Summable fun fs : Fin l → ι => ∏ s, x s (idx s) (fs s) :=
    fun idx => ((pi_prod_tsum l (fun s => x s (idx s)) (fun s => hx s (idx s))).1).of_norm_bounded
      (fun fs => by rw [Real.norm_eq_abs, Finset.abs_prod])
  simp_rw [hps]
  have hpsum' : ∀ idx : Fin l → LieIdx N, Summable fun fs : Fin l → ι =>
      (∏ s, x s (idx s) (fs s)) * G (fun s => lieBasis N (idx s)) := fun idx => (hpsum idx).mul_right _
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun idx _ => hpsum' idx]
  refine tsum_congr fun fs => ?_
  rw [hG fs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [x]
  rw [Finset.prod_mul_distrib]
  ring

end YMFlow.M1.ManySteps
