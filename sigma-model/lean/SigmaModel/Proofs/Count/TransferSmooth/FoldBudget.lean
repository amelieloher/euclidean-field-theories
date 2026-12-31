module

public import SigmaModel.Proofs.Count.TransferSmooth.SmoothCore
public import SigmaModel.Proofs.Count.TransferSmooth.RegularAlgebra

/-! # Absolute folded counterterm budgets (L7015–L7021). -/

public section

namespace SigmaModel.CountTransfer

open Classical

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- Absolute convergence and tested norm estimates for a folded plane family. -/
structure FoldBudget (T : Periods G) (F : TermFamily ℂ n Lattice) (r M : ℕ)
    (u p N : ℝ) : Prop where
  absolute : ∀ Y P E (q : Config G n), (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
    Summable (fun k : {k : Finset Lattice × Finset (EdgeOf Lattice) //
        k.1.image T.proj = P ∧ k.2.image T.projEdge = E} =>
      ‖F (T.lift Y) k.val.1 k.val.2 (fun x => q (T.proj x))‖)
  smooth : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
    ∀ m (Z : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => T.foldTerms F Y P E (rotateSpins Z z q)) 0
  budget : (T.foldTerms F).NormLe T r M u p N

private theorem tested_smooth_congr {T : Periods G} {r : ℕ} {u : ℝ}
    {F H : TermFamily ℂ n G} (hu : 0 < u)
    (he : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) → F Y P E q = H Y P E q)
    (hs : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F Y P E (rotateSpins Z z q)) 0) :
    ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => H Y P E (rotateSpins Z z q)) 0 := by
  intro Y P E q hq m Z
  apply (hs Y P E q hq m Z).congr_of_eventuallyEq
  filter_upwards [LogSmooth.rotate_good hu q hq m Z] with z hz
  exact (he Y P E _ hz).symm

private theorem normLe_test_congr {T : Periods G} {r M : ℕ} {u p N : ℝ}
    {F H : TermFamily ℂ n G} (hu : 0 < u)
    (he : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) → F Y P E q = H Y P E q)
    (hF : F.NormLe T r M u p N) : H.NormLe T r M u p N := by
  obtain ⟨B,hB,hb⟩ := hF
  exact ⟨B, fun Y P E => Tools.jetLe_congr_test hu (hB Y P E) (he Y P E), hb⟩

/-- Addition of tested jet budgets for smooth families. -/
theorem normLe_add {T : Periods G} {r M : ℕ} {u p N N' : ℝ}
    {F H : TermFamily ℂ n G} (hF : F.NormLe T r M u p N)
    (hH : H.NormLe T r M u p N')
    (hfs : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F Y P E (rotateSpins Z z q)) 0)
    (hhs : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => H Y P E (rotateSpins Z z q)) 0) :
    (F + H).NormLe T r M u p (N + N') := by
  obtain ⟨B,hB,hb⟩ := hF
  obtain ⟨D,hD,hd⟩ := hH
  refine ⟨fun Y P E => B Y P E + D Y P E, ?_, ?_⟩
  · intro Y P E
    exact Tools.jetLe_add (hB Y P E) (hD Y P E) (hfs Y P E) (hhs Y P E)
  · intro Y S
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hb Y S) (hd Y S)

/-- The folded budget of a regular plane family. -/
theorem FoldBudget.of_regular [Nonempty (Sph n)] {T : Periods G} {r M : ℕ}
    {u p N : ℝ} (hu : 0 < u) (hp : 0 ≤ p) {F : TermFamily ℂ n Lattice}
    (hF : F.IsRegular Periods.plane r M u p N) : FoldBudget T F r M u p N := by
  obtain ⟨hfold,habs⟩ := FoldTermBound.proof ℂ n G T r M u p N F hu hp hF
  exact ⟨habs,hfold.smooth,hfold.bound⟩

/-- Folding and addition agree on tested configurations, with the absolute-fibre hypotheses. -/
theorem FoldBudget.add_eq {T : Periods G} {r M : ℕ} {u p N N' : ℝ}
    {F H : TermFamily ℂ n Lattice} (hf : FoldBudget T F r M u p N)
    (hh : FoldBudget T H r M u p N') (Y : G) (P : Finset G) (E : Finset (EdgeOf G))
    (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4*u) :
    T.foldTerms (F + H) Y P E q = T.foldTerms F Y P E q + T.foldTerms H Y P E q :=
  (hf.absolute Y P E q hq).of_norm.tsum_add (hh.absolute Y P E q hq).of_norm

/-- Addition preserves the folded budget, without a locality premise on the summands. -/
theorem FoldBudget.add {T : Periods G} {r M : ℕ} {u p N N' : ℝ}
    {F H : TermFamily ℂ n Lattice} (hu : 0 < u)
    (hf : FoldBudget T F r M u p N) (hh : FoldBudget T H r M u p N') :
    FoldBudget T (F + H) r M u p (N + N') := by
  have he (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
      (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4*u) :
      (T.foldTerms F + T.foldTerms H) Y P E q = T.foldTerms (F + H) Y P E q :=
    (hf.add_eq hh Y P E q hq).symm
  refine ⟨?_, tested_smooth_congr hu he ?_, normLe_test_congr hu he ?_⟩
  · intro Y P E q hq
    exact ((hf.absolute Y P E q hq).add (hh.absolute Y P E q hq)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
  · exact fun Y P E q hq m Z => (hf.smooth Y P E q hq m Z).add (hh.smooth Y P E q hq m Z)
  · exact normLe_add hf.budget hh.budget hf.smooth hh.smooth

/-- Folding differences agrees with subtracting the folded values on the common tested graphs. -/
theorem FoldBudget.sub_eq {T : Periods G} {r M : ℕ} {u p N N' : ℝ}
    {F H : TermFamily ℂ n Lattice} (hf : FoldBudget T F r M u p N)
    (hh : FoldBudget T H r M u p N') (Y : G) (P : Finset G) (E : Finset (EdgeOf G))
    (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4*u) :
    T.foldTerms (F - H) Y P E q = T.foldTerms F Y P E q - T.foldTerms H Y P E q :=
  (hf.absolute Y P E q hq).of_norm.tsum_sub (hh.absolute Y P E q hq).of_norm

/-- The restored smooth difference is bounded by the raw and folded-counter differences. -/
theorem smoothOn_foldBudget {T : Periods G} {R S : Restoration ℂ n} {r : ℕ}
    {p A C N N' : ℝ} (hu : 0 < R.u) (hp : 0 ≤ p) (hM : R.M = S.M)
    {F H : TermFamily ℂ n G}
    (hF : F.IsLocal T r R.u) (hH : H.IsLocal T r R.u)
    (hd : (F - H).NormLe T r R.M R.u p A)
    (hR : FoldBudget T R.counter r R.M R.u p N)
    (hS : FoldBudget T S.counter r R.M R.u p N')
    (hc : FoldBudget T (R.counter - S.counter) r R.M R.u p C)
    [Nonempty (Sph n)] :
    (R.smoothOn T F - S.smoothOn T H).NormLe T r R.M R.u p
      ((1 + Real.exp (2*p)) * (A+C)) := by
  let K := (F - H) - T.foldTerms (R.counter - S.counter)
  have hraw := (local_sub hF hH).smooth
  have hb : K.NormLe T r R.M R.u p (A+C) := hd.sub_of_smooth hc.budget hraw hc.smooth
  have hs : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*R.u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => K Y P E (rotateSpins Z z q)) 0 :=
    fun Y P E q hq m Z => (hraw Y P E q hq m Z).sub (hc.smooth Y P E q hq m Z)
  apply normLe_test_congr hu ?_ (gather_normLe hu hp hb hs)
  intro Y P E q hq
  unfold Restoration.smoothOn
  rw [← hM, ← gather_sub]
  apply gather_congr_test (u := R.u) (T := T) (M := R.M) ?_ Y P E q hq
  intro Y' P' E' q' hq'
  dsimp only [K, Pi.sub_apply]
  rw [hR.sub_eq hS Y' P' E' q' hq']
  ring

end SigmaModel.CountTransfer

