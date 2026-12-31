module

public import SigmaModel.Proofs.Spin.Accumulation.Terminal
public import SigmaModel.Proofs.Spin.Accumulation.RunTelescope
public import SigmaModel.Proofs.Spin.Accumulation.Noise
public import SigmaModel.Proofs.Spin.Accumulation.Period

/-! The final squared norm in L3756–L3759. -/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory SpinPredictionBounds ObsTrace SpinSameAncestor
open scoped NNReal ENNReal

noncomputable section

theorem terminal_energy (n : ℕ) (hn : 3 ≤ n) (A R Krow : ℝ)
    (hA : 0 < A) (hR : 0 < R) (hKr : 0 < Krow) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : TraceTower) (_hR' : T.B = R)
    {j m : ℕ} {b B : ℕ → ℝ} {β M₀ M W : ℝ} {d : ℕ} {X : TorusChain}
    (D : SpinPredictionData n 1 T.grid b 0)
    (_s : PrefixScales n T.L j m b B β M₀)
    (_ht : SpinPredictionTests T.C B m A d D)
    (_hmom : SpinPredictionMoments T.C B m β 2 M A X D)
    (_hw : WeightBudget n j m b B (fun i x => D.amplitude i x/spinAmplitude n 1 β (B j)) A W)
    [IsProbabilityMeasure (X.locMarginal (n := n) T.grid b β (0+m))]
    (u : Lattice →₀ ℝ) (_hz : u.sum (fun _ a => a) = 0)
    (_hu : u.support ⊆ spinDescendants (T.L^j) 0 none)
    (_hrow : ∀ x ∈ u.support,
      StarLe T.a 0 (fun z => T.row 0 m x z-T.row 0 m 0 z) (Krow/B j)),
    levelEnergy D X β u (spinAmplitude n 1 β (B j)) m ≤ K*mass u^2/(B j)^2 := by
  obtain ⟨K,hK,H⟩ := common_test_difference n hn R hR
  let U := 8*A+K*Krow+2*A^2
  refine ⟨U^2,by dsimp [U]; positivity,?_⟩
  intro T hR' j m b B β M₀ M W d X D s ht hmom hw _ u hz hu hrow
  have hL : 2 ≤ T.L := by have := T.large; omega
  have hB := s.base_pos hn hL
  have hB₁ := s.mean.terminal.trans (s.mean.B_large hn hL s.depth)
  have hb := s.mean.b_pos (i := m) le_rfl
  have hg := noise_budget hB₁ (s.mean.noise m le_rfl).le (s.bi hn hL le_rfl)
    (M := 2) le_rfl
  let μ := X.locMarginal (n := n) T.grid b β (0+m)
  let w := spinAmplitude n 1 β (B j)
  let F := fun x => D.eval (X.per (0+m)) m x
  let t := baseline n B j m
  have htpos := baseline_pos s hn hL le_rfl
  have ht₁ := baseline_high s hn hL le_rfl s.depth
  have hF (x : Lattice) : SpinLpLe μ 2 (F x) A :=
    SpinLpLe.uniform (eval_measurable _ _ _ (ht m (by omega) x).2.2.2.1)
      (fun q => ((ht m (by omega) x).2.2.2.2.2.2.2 _).1)
  have hanc (x : Lattice) (hx : x ∈ u.support) : T.anc 0 m x = 0 :=
    ancestor_cell T.φ T.side_pos j (hu hx) m s.depth
  have hzero : T.anc 0 m 0 = 0 :=
    ancestor_cell T.φ T.side_pos j (zero_mem_cell _ (pow_pos T.side_pos _)) m s.depth
  have hdiff (x : Lattice) (hx : x ∈ u.support) :
      SpinLpLe μ 2 (F x-F 0) ((8*A+K*Krow)/B j) := by
    have he : ancestor T.grid 0 x m = ancestor T.grid 0 0 m := (hanc x hx).trans hzero.symm
    have hrow' : StarLe T.a (T.anc 0 m x) (fun z => T.row 0 m x z-T.row 0 m 0 z)
        (Krow/B j) := by rw [hanc x hx]; exact hrow x hx
    have h := H D hmom hA.le T.rate_pos (div_nonneg hKr.le hB.le)
      x 0 (by exact he) (T.chain_mass 0 m x) (T.chain_mass 0 m 0)
      (hR' ▸ T.rows 0 m x) (hR' ▸ T.rows 0 m 0) hrow'
    refine h.mono ?_
    simp only [Nat.zero_add]
    calc
      _ ≤ 2*A*(4/B j)+K*(Krow/B j) :=
        add_le_add (mul_le_mul_of_nonneg_left hg.1 (by positivity)) le_rfl
      _ = _ := by ring
  have hweight (x : Lattice) (hx : x ∈ u.support) : |D.amplitude m x/w-t| ≤ 2*A/B j :=
    (hw.difference m le_rfl x).trans (by
      apply div_le_div_of_nonneg_right _ hB.le
      nlinarith [mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 2*A by positivity)])
  have h := terminal_combination μ u (fun x => D.amplitude m x/w) F t A
    ((8*A+K*Krow)/B j) (2*A/B j) htpos.le ht₁ hA.le (by positivity) (by positivity)
    hz hweight (fun x _ => hF x) hdiff
  have he : SpinLpLe μ 2 (predSum D X u w m) (U*mass u/B j) :=
    h.mono (by dsimp [U]; ring_nf; exact le_rfl)
  have hmem : MemLp (predSum D X u w m) 2 μ := by
    exact lt_of_le_of_lt he.2 ENNReal.ofReal_lt_top
  have hnorm := (ENNReal.toReal_mono ENNReal.ofReal_ne_top he.2).trans_eq
    (ENNReal.toReal_ofReal (by positivity [mass_nonneg u]))
  have h := (integral_inner_bound hmem hmem).2
  simp only [real_inner_self_eq_norm_sq] at h
  unfold levelEnergy
  exact (le_abs_self _).trans (h.trans ((mul_le_mul hnorm hnorm ENNReal.toReal_nonneg
    (by positivity [mass_nonneg u])).trans_eq (by ring)))

end

end SigmaModel.SpinAccumulation
