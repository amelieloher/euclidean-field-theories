module

public import SigmaModel.Proofs.Step.RestoreBounds.Counter
public import SigmaModel.Proofs.Step.FoldGather.Gather
public import SigmaModel.Proofs.Step.FoldTerm.Proof
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! Folding the normalized bulk counter correction, L2114 and L2121–L2131. -/

public section

namespace SigmaModel.TermFamily

open Classical

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
  {T : Periods G} {u s N N' : ℝ} {F H : TermFamily 𝕜 n G}

/-- Addition of smooth families adds their anchored budgets. -/
theorem NormLe.add_of_smooth (hf : F.NormLe T r M u s N)
    (hh : H.NormLe T r M u s N')
    (sf : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (Z : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => F o P E (rotateSpins Z z q)) 0)
    (sh : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (Z : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => H o P E (rotateSpins Z z q)) 0) :
    (F + H).NormLe T r M u s (N + N') := by
  obtain ⟨B, hB, hb⟩ := hf
  obtain ⟨D, hD, hd⟩ := hh
  refine ⟨fun Y P E => B Y P E + D Y P E, ?_, ?_⟩
  · intro Y P E
    exact Tools.jetLe_add (hB Y P E) (hD Y P E) (sf Y P E) (sh Y P E)
  · intro Y S
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hb Y S) (hd Y S)

/-- Tested pointwise agreement transfers the anchored budget. -/
theorem NormLe.congr_test (hf : F.NormLe T r M u s N) (hu : 0 < u)
    (he : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) → F Y P E q = H Y P E q) :
    H.NormLe T r M u s N := by
  obtain ⟨B,hB,hb⟩ := hf
  exact ⟨B, fun Y P E => Tools.jetLe_congr_test hu (hB Y P E) (he Y P E), hb⟩

/-- A gathered tested key only uses tested subkeys. -/
theorem gather_congr_test
    (he : ∀ Y P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4*u) → F Y P E q = H Y P E q)
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4*u) :
    F.gather T M Y P E q = H.gather T M Y P E q := by
  unfold TermFamily.gather
  split_ifs with hin heq
  · apply Finset.sum_congr rfl
    intro P' hP'
    apply Finset.sum_congr rfl
    intro E' hE'
    apply he
    intro e h
    apply hq e
    rw [heq.2]
    exact Finset.mem_powerset.mp hE' h
  · rfl
  · exact he Y P E q hq

/-- Gathering is additive, including on keys outside the ball. -/
theorem gather_add (T : Periods G) (M : ℕ) (F H : TermFamily 𝕜 n G) :
    (F + H).gather T M = F.gather T M + H.gather T M := by
  funext Y P E q
  change (F + H).gather T M Y P E q = F.gather T M Y P E q + H.gather T M Y P E q
  unfold TermFamily.gather
  split_ifs
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
  · simp
  · rfl

end SigmaModel.TermFamily

namespace SigmaModel.RestoreBoundsAux

open Classical

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
    (R : Restoration 𝕜 n) (T : Periods G)

private theorem fold_difference_test [Nonempty (Sph n)] {s N N' : ℝ}
    {F H : TermFamily 𝕜 n Lattice}
    (hF : F.IsRegular Periods.plane r R.M R.u s N)
    (hH : H.IsRegular Periods.plane r R.M R.u s N') (hu : 0 < R.u) (hs : 0 ≤ s)
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4*R.u) :
    T.foldTerms (F - H) Y P E q = T.foldTerms F Y P E q - T.foldTerms H Y P E q := by
  have hf := (FoldTermBound.proof 𝕜 n G T r R.M R.u s N F hu hs hF).2 Y P E q hq
  have hh := (FoldTermBound.proof 𝕜 n G T r R.M R.u s N' H hu hs hH).2 Y P E q hq
  exact hf.of_norm.tsum_sub hh.of_norm

/-- A small gathered bulk correction and a small gathered torus error bound the restored
smooth family on that torus, with their budgets added. -/
theorem fold_counter_budget [Nonempty (Sph n)] {s Nnom Ntor Ndiff R₀ C : ℝ}
    (N : TermFamily 𝕜 n Lattice) (F : TermFamily 𝕜 n G)
    (hu : 0 < R.u) (hs : 0 ≤ s) (hT : T.Long (4 * (R.M : ℝ) + 4))
    (hnom : N.IsRegular Periods.plane r R.M R.u s Nnom)
    (hraw : F.IsRegular T r R.M R.u s Ntor)
    (hH : (N - R.counter).IsRegular Periods.plane r R.M R.u s Ndiff)
    (hHg : ((N - R.counter).gather Periods.plane R.M).IsRegular
      Periods.plane r R.M R.u s (C * R₀))
    (hG : ((F - T.foldTerms N).gather T R.M).NormLe T r R.M R.u s R₀) :
    (R.smoothOn T F).NormLe T r R.M R.u s ((1+C)*R₀) := by
  let H := N - R.counter
  let G₁ := (F - T.foldTerms N).gather T R.M
  let G₂ := T.foldTerms (H.gather Periods.plane R.M)
  have hh := (FoldTermBound.proof 𝕜 n G T r R.M R.u s _ _ hu hs hHg).1
  have hn := (FoldTermBound.proof 𝕜 n G T r R.M R.u s _ _ hu hs hnom).1
  have hGl := ((TermFamily.isRegular_iff _).mp hraw).2.1.sub
    ((TermFamily.isRegular_iff _).mp hn).2.1
  have hGsm := CountTransfer.gather_smooth (M := R.M) hGl.smooth
  have hf := hG.add_of_smooth hh.bound hGsm hh.smooth
  apply TermFamily.NormLe.congr_test (hf.mono_budget (by ring_nf; rfl)) hu
  intro Y P E q hq
  change G₁ Y P E q + G₂ Y P E q = (F - T.foldTerms R.counter).gather T R.M Y P E q
  have hfold := FoldGather.proof 𝕜 n G T r R.M R.u s Ndiff H hu hs hH hT Y P E q hq
  have hce : R.counter = N - H := by
    dsimp only [H]
    abel
  have ht (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n)
      (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4*R.u) :
      (F - T.foldTerms R.counter) Y P E V =
        ((F - T.foldTerms N) + T.foldTerms H) Y P E V := by
    rw [hce]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [fold_difference_test R T hnom hH hu hs Y P E V hV]
    ring
  have hg := TermFamily.gather_congr_test (M := R.M) ht Y P E q hq
  rw [TermFamily.gather_add] at hg
  change (F - T.foldTerms R.counter).gather T R.M Y P E q =
    G₁ Y P E q + (T.foldTerms H).gather T R.M Y P E q at hg
  rw [hg, hfold]

end SigmaModel.RestoreBoundsAux
