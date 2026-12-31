module

public import SigmaModel.Proofs.Count.RunRecursion.Advance
public import SigmaModel.Proofs.Count.Mirror.Chains
public import SigmaModel.Proofs.Count.Mirror.Readings

/-! # Intrinsic scalar recovery on arbitrarily large square block tori (L6944, L7060). -/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel.CountRunRecursionAux.RunContext

variable {n : ℕ} (F : RunContext n)

private theorem square_prefix (i t : ℕ) [NeZero t] (hi : i + 1 ≤ F.s.N)
    (ht : 3 ≤ (t : ℝ))
    (hC : ∀ k ≤ i + 1, max F.C F.C₀ * F.s.M k ≤ (t : ℝ)) :
    letI : NeZero F.s.L := ⟨by have := F.hL; omega⟩
    let X := CountMirror.chain F.φ F.s.L t i (decide (F.g = .minus))
    let w := fun k => (towerSide F.s.L t i (k - 1) : ℝ)
    F.ChainPrefix X w (i + 1) := by
  dsimp only
  let _ : NeZero F.s.L := ⟨by have := F.hL; omega⟩
  let X := CountMirror.chain F.φ F.s.L t i (decide (F.g = .minus))
  let w := fun k => (towerSide F.s.L t i (k - 1) : ℝ)
  have hcomp : X.IsCompatible F.K.grid (i + 1) := by
    change X.IsCompatible F.T.formal.grid _
    rw [F.regular.2.1]
    rcases F.kind with hg | hg
    · simpa [X, hg] using CountMirror.chain_compatible F.φ F.s.L t i
    · simpa [X, hg] using CountMirror.chain_compatible_reflected F.φ F.s.L t i
  have hfirst : (inclinedGrid F.φ F.s.L).IsLawful := by
    have hg := (F.regular.2.2.2.adapted 0).regular.grid.lawful
    rw [F.regular.2.1] at hg
    rcases F.kind with he | he
    · simpa [he, CountGridKind.grid] using hg
    · have h' : (reflectedInclinedGrid F.φ F.s.L).IsLawful := by
        simpa [he, CountGridKind.grid] using hg
      -- The square presentation at level zero uses the plus grid even for the reflection.
      simpa [reflectedInclinedGrid, StepGrid.swapGrid, inclinedGrid] using h'.swapGrid
  have hlong0 : (X.per 0).Long t := by
    change ((CountMirror.chain F.φ F.s.L t i (decide (F.g = .minus))).per 0).Long t
    rcases F.kind with hg | hg
    · rw [hg]
      exact CountMirror.chain_long F.φ (w := t) (j := i) F.hL hfirst 0
    · have h := CountMirror.long_swap (CountMirror.chainEquiv F.φ F.s.L t i 0)
        (CountMirror.chain_proj F.φ F.s.L t i 0)
        (CountMirror.chain_long F.φ (w := t) (j := i) F.hL hfirst 0)
      rw [hg]
      exact h
  have hwt (k : ℕ) : (t : ℝ) ≤ w k := by
    change (t : ℝ) ≤ (towerSide F.s.L t i (k - 1) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_left t (pow_pos (by have := F.hL; omega) _)
  have hlong (k : ℕ) (hk : 0 < k) : (X.per k).Long (w k) := by
    cases k with
    | zero => omega
    | succ k =>
      change (Periods.square (towerSide F.s.L t i k) (towerSide F.s.L t i k)).Long _
      exact Periods.long_square _ _ _ le_rfl le_rfl
  refine ⟨⟨hi, hcomp, ?_⟩, fun k hk _ => hlong k hk,
    fun k _ _ => ht.trans (hwt k), ?_, ?_⟩
  · intro k hk
    have hbound := (mul_le_mul_of_nonneg_right (le_max_left F.C F.C₀)
      (Nat.cast_nonneg (α := ℝ) (F.s.M k))).trans (hC k hk)
    cases k with
    | zero => exact hlong0.mono hbound
    | succ k => exact (hlong (k + 1) (by omega)).mono (hbound.trans (hwt (k + 1)))
  · intro k _ hk
    exact ((mul_le_mul_of_nonneg_right (le_max_right F.C F.C₀)
      (Nat.cast_nonneg (α := ℝ) (F.s.M k))).trans (hC k hk)).trans (hwt k)
  · intro k hk hk'
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    change (F.s.L : ℝ) * (towerSide F.s.L t i (k + 1) : ℝ) ≤
      (towerSide F.s.L t i k : ℝ)
    exact_mod_cast (towerSide_eq_mul F.s.L t (show k < i by omega)).ge

private noncomputable def readBulk (i : ℕ) (D : BulkPart ℂ n) : BulkPart ℝ n :=
  { reBulk (F.nextZero i D) with vol := F.nextVolume i D }

private theorem output_regular {X : TorusChain} {w : ℕ → ℝ} {i : ℕ}
    {D : BulkPart ℂ n} {out : CountStepResult n (X.Grp (i + 1))}
    (h : F.Restored X w i D out) :
    (F.readBulk i D).IsRegular F.K.sym 8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64
      (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1)) ∧
    (X.per (i + 1)).IsRegularDensity F.K.geom (i + 1) F.K.sym (F.nextStrength i D).re
      (F.K.poly (i + 1)) (F.readBulk i D) 8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64
      (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1)) (w (i + 1))
      (X.observed F.K.grid F.b (X.gibbs F.β) (i + 1)) := by
  have hr := total_real_regular (v := F.nextVolume i D)
    (F.δ_pos (i + 1)).le (F.ω_pos (i + 1)).le h.valid h.real
  rw [h.bulk] at hr
  obtain ⟨hB, hs, hc, ha⟩ := hr
  refine ⟨hB, reTerms out.remainder.smooth, reWeights out.remainder.cover, hs, hc, ha,
    F.regular.2.2.2.guard (i + 1) (F.coeff _) (by rw [← h.strength]; exact h.strength_pos)
      (F.u_pos _), ?_⟩
  intro q
  apply Complex.ofReal_injective
  have ho := h.observed q
  rw [h.strength] at ho
  change _ = (((X.per (i + 1)).densityForm F.K.geom (i + 1) F.K.sym
    (F.nextStrength i D).re (F.s.u (i + 1)) (F.K.poly (i + 1)) (F.nextVolume i D)
    (reTerms out.remainder.smooth) (reWeights out.remainder.cover) q : ℝ) : ℂ)
  rw [ho, densityForm_re _ _ _ _ _ _ _ _ _ _ (smooth_real h.real) (cover_real h.real)]
  rw [densityForm_volume (X.per (i + 1)) F.K.geom (i + 1) F.K.sym
    (F.nextStrength i D).re (F.s.u (i + 1)) (F.K.poly (i + 1)) (F.nextVolume i D : ℂ)]
  unfold CountRemainder.density
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_exp]

private theorem square_output {i : ℕ} (hi : 0 < i) (hiN : i + 1 ≤ F.s.N)
    (D : BulkPart ℂ n)
    (hprev : ∀ X w, F.ChainPrefix X w i → ∃ a, F.State X w i a D)
    (t : ℕ) [NeZero t] (ht : 3 ≤ (t : ℝ))
    (hC : ∀ k ≤ i + 1, max F.C F.C₀ * F.s.M k ≤ (t : ℝ)) :
    ∃ f : Config (Site t t) n → ℝ,
      F.K.DensityAt F.s (i + 1) (F.b (i + 1)) (F.Y (i + 1)) (Periods.square t t) t f ∧
      (Periods.square t t).IsRegularDensity F.K.geom (i + 1) F.K.sym
        (F.nextStrength i D).re (F.K.poly (i + 1)) (F.readBulk i D)
        8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64 (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1)) t f ∧
      (F.readBulk i D).IsRegular F.K.sym 8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64
        (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1)) ∧
      0 < (F.nextStrength i D).re ∧ (F.nextStrength i D).im = 0 := by
  let _ : NeZero F.s.L := ⟨by have := F.hL; omega⟩
  let X := CountMirror.chain F.φ F.s.L t i (decide (F.g = .minus))
  let w := fun k => (towerSide F.s.L t i (k - 1) : ℝ)
  have hX : F.ChainPrefix X w (i + 1) := F.square_prefix i t hiN ht hC
  obtain ⟨a, ha⟩ := hprev X w (ChainPrefix.mono F hX (by omega))
  have hr := F.restore hi hX ha
  have hnew := (F.output_regular hr)
  have hold := (F.prefixes (i + 1) hiN).2 X hX.valid (i + 1) le_rfl (w (i + 1))
    (hX.long (i + 1) (by omega) le_rfl)
  have hp : 0 < (F.nextStrength i D).re := by rw [← hr.strength]; exact hr.strength_pos
  have hm : (F.nextStrength i D).im = 0 := by rw [← hr.strength]; exact hr.strength_real
  let f := X.observed (n := n) F.K.grid F.b (X.gibbs F.β) (i + 1)
  have hside : towerSide F.s.L t i i = t := by simp [towerSide]
  have help (u : ℕ) [NeZero u] (he : u = t) (f : Config (Site u u) n → ℝ)
      (ho : F.K.DensityAt F.s (i + 1) (F.b (i + 1)) (F.Y (i + 1))
        (Periods.square u u) u f)
      (hn : (Periods.square u u).IsRegularDensity F.K.geom (i + 1) F.K.sym
        (F.nextStrength i D).re (F.K.poly (i + 1)) (F.readBulk i D)
        8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64 (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1))
        u f) :
      ∃ f : Config (Site t t) n → ℝ,
        F.K.DensityAt F.s (i + 1) (F.b (i + 1)) (F.Y (i + 1)) (Periods.square t t) t f ∧
        (Periods.square t t).IsRegularDensity F.K.geom (i + 1) F.K.sym
          (F.nextStrength i D).re (F.K.poly (i + 1)) (F.readBulk i D)
          8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64 (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1)) t f ∧
        (F.readBulk i D).IsRegular F.K.sym 8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64
          (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1)) ∧
        0 < (F.nextStrength i D).re ∧ (F.nextStrength i D).im = 0 := by
    subst u
    exact ⟨f, ho, hn, hnew.1, hp, hm⟩
  exact help _ hside f hold hnew.2

theorem recover (hI : CountIntrinsic.Stmt) {i : ℕ} (hi : 0 < i) (hiN : i + 1 ≤ F.s.N)
    (D : BulkPart ℂ n)
    (hprev : ∀ X w, F.ChainPrefix X w i → ∃ a, F.State X w i a D) :
    F.nextStrength i D = (F.b (i + 1) : ℂ) ∧ F.nextVolume i D = (F.Y (i + 1)).vol := by
  classical
  let A := ∑ k ∈ Finset.range (i + 2), |max F.C F.C₀ * F.s.M k|
  have hW : ∀ᶠ t : ℕ in atTop, A ≤ (t + 3 : ℕ) := by
    filter_upwards [eventually_ge_atTop ⌈A⌉₊] with t ht
    exact (Nat.le_ceil A).trans (by exact_mod_cast (show ⌈A⌉₊ ≤ t + 3 by omega))
  have hex (t : ℕ) (ht : A ≤ (t + 3 : ℕ)) :=
    F.square_output hi hiN D (hprev := hprev) (t + 3) (by exact_mod_cast (by omega : 3 ≤ t + 3))
      (fun k hk => (le_abs_self _).trans ((Finset.single_le_sum
        (fun k _ => abs_nonneg (max F.C F.C₀ * F.s.M k))
        (Finset.mem_range.mpr (by omega : k < i + 2))).trans ht))
  have he := hW.mono fun t ht => hex t ht
  obtain ⟨t, f, hf, hf', hB, hpos, him⟩ := he.exists
  have hall (t : ℕ) : ∃ f : Config (Site (t + 3) (t + 3)) n → ℝ,
      A ≤ (t + 3 : ℕ) →
      F.K.DensityAt F.s (i + 1) (F.b (i + 1)) (F.Y (i + 1))
        (Periods.square (t + 3) (t + 3)) (t + 3) f ∧
      (Periods.square (t + 3) (t + 3)).IsRegularDensity F.K.geom (i + 1) F.K.sym
        (F.nextStrength i D).re (F.K.poly (i + 1)) (F.readBulk i D)
        8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64 (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1))
        (t + 3) f := by
    by_cases ht : A ≤ (t + 3 : ℕ)
    · obtain ⟨f, hf, hf', _, _, _⟩ := hex t ht
      refine ⟨f, fun _ => ⟨?_, ?_⟩⟩
      · simpa only [Nat.cast_add, Nat.cast_ofNat] using hf
      · simpa only [Nat.cast_add, Nat.cast_ofNat] using hf'
    · exact ⟨0, fun h => (ht h).elim⟩
  choose f hf using hall
  have hsym : F.g.sym = turnCodes := by rcases F.kind with h | h <;> rw [h] <;> rfl
  have hold := CountMirror.reading_limits hI F.hn hsym F.hCl F.regular F.hL F.hH
    (F.range (i + 1) hiN) ((F.prefixes (i + 1) hiN).1 (i + 1) le_rfl) (F.coeff _)
    f (hW.mono fun t ht => (hf t ht).1) F.frame
  have hB' : (F.readBulk i D).IsRegular turnCodes 8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64
      (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1)) := by
    simpa only [CountTower.rules, FormalTower.rules, F.sym] using hB
  have hnew : ∀ᶠ t in atTop,
      (Periods.square (t + 3) (t + 3)).IsRegularDensity
        (StepGeometry.ofRoots F.Cl.c₀ F.Cl.d F.Cl.R F.T.root) (i + 1) turnCodes
        (F.nextStrength i D).re (F.T.formal.poly (i + 1)) (F.readBulk i D)
        8 (F.s.M (i + 1)) (F.s.u (i + 1)) 64 (4 * F.s.δ (i + 1)) (4 * F.s.ω (i + 1))
        (t + 3) (f t) := by
    filter_upwards [hW] with t ht
    simpa only [CountTower.rules, FormalTower.rules, F.sym, F.regular.2.2.2.c₀_eq] using
      (hf t ht).2
  have hr := (F.regular.2.2.2.adapted (i + 1)).regular
  have hn := hI n F.hn F.Cl (F.T.form (i + 1)) F.T.root (i + 1) F.hCl hr.form hr.root
    _ F.σ F.C (F.coeff _) _ _ _ _ _ hB'.smooth.scale_pos hpos (F.u_pos _)
    (by have := F.δ_pos (i + 1); positivity)
    (by have := F.ω_pos (i + 1); positivity) _ hB' f hnew F.e F.v F.frame
  have hb := tendsto_nhds_unique hn.2 hold.2
  have hv := tendsto_nhds_unique hn.1 hold.1
  exact ⟨Complex.ext (by simpa using hb) (by simpa using him), hv⟩

theorem states (hI : CountIntrinsic.Stmt) (i : ℕ) (hi : 0 < i) (hiN : i ≤ F.s.N) :
    ∃ D, ∀ X w, F.ChainPrefix X w i → ∃ a, F.State X w i a D := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h0 : i = 0
    · subst i
      refine ⟨⟨0, fun o P E q => ((F.Y 1).smooth o P E q : ℂ),
        fun P E q => ((F.Y 1).cover P E q : ℂ)⟩, ?_⟩
      intro X w hX
      obtain ⟨a, e, ha, he⟩ := F.first_state hX
      exact ⟨a, he ▸ ha⟩
    · have hip : 0 < i := by omega
      obtain ⟨D, hD⟩ := ih hip (by omega)
      obtain ⟨hb, hv⟩ := F.recover hI hip hiN D hD
      refine ⟨F.nextZero i D, fun X w hX => ?_⟩
      obtain ⟨a, ha⟩ := hD X w (ChainPrefix.mono F hX (by omega))
      exact F.extend hip ha (F.restore hip hX ha) hb hv

end SigmaModel.CountRunRecursionAux.RunContext



