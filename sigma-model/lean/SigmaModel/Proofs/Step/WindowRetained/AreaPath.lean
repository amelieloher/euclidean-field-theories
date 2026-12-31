module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets

/-! The graph-chart Jacobian logarithm has a polynomial derivative budget on the
active chart, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open LiftFlatScore

/-- The unit-spin scalar product stays in a compact positive interval if the
chord is at most two thirds. -/
theorem area_path_jet : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (p q : D → Sph n) (a : D) (R : ℝ), 1 ≤ R →
      ‖(p a : Amb n) - q a‖ ≤ 2 / 3 →
      LiftFlatScore.JetAt 8 (fun t => (p t : Amb n)) a R →
      LiftFlatScore.JetAt 8 (fun t => (q t : Amb n)) a R →
      LiftFlatScore.JetAt 8 (fun t => Real.log (inner ℝ (p t : Amb n) (q t))) a
        (C * R ^ 16) := by
  obtain ⟨C,hC,hlog⟩ := Tools.jetAt_log 8 (K := Set.Icc (1 / 2 : ℝ) 1)
    isCompact_Icc (fun t ht => (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1)
  refine ⟨C * (2 : ℝ) ^ 64,one_le_mul_of_one_le_of_one_le hC (by norm_num),?_⟩
  intro D _ _ n p q a R hR hd hp hq
  have hval : inner ℝ (p a : Amb n) (q a) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    have hn : ‖(p a : Amb n) - q a‖ ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hn
    refine ⟨by nlinarith,?_⟩
    have h := real_inner_le_norm (p a : Amb n) (q a : Amb n)
    simpa [norm_eq_of_mem_sphere] using h
  have h := hlog (hp.inner hq) hval
  apply h.mono
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hR) hR)]
  rw [mul_pow, mul_pow, ← pow_mul]
  ring_nf
  rfl

end SigmaModel.WindowRetained
