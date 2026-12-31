module

public import SigmaModel.Proofs.Compact.PassExtension.JetCalculus

/-! Uniform guard and cutoff jets for CompactPassJets, P2:L1166, L1510. -/

public section

namespace SigmaModel.CompactPass
open Compact LiftFlatScore

theorem uniform_cutoff (n : ℕ) (d : Tests) (hd : d.Valid) (A : ℝ) (_hA : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (D : RawData g n), D.d = d →
      ∀ (w : Joint g n), FieldJets D w A → ∀ j,
        JetAt 9 (fun z => D.cutoff j (fineSpin z) (coarseSpin z) (D.centreSpin z)) w B := by
  classical
  have hε := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hT := hd.2.2.2.2.2.2.2.1
  have hrate := hd.2.2.2.2.2.2.2.2.1
  obtain ⟨K, hK, hcut⟩ := uniform_comp
    (fun z : Amb n => ‖z‖ ^ p * (1 - d.chordCut.f ‖z‖))
    (cutoff_norm_smooth d hε n) (A + A)
  obtain ⟨W, hW, hwall⟩ := uniform_comp
    (fun z : Amb n => d.ξ ‖z‖) (wall_norm_smooth d hd n) (A + A)
  let N : ℕ := 2 * (2 * (d.rcut + 1) + 1) ^ 2
  obtain ⟨P, hP, hprof⟩ := uniform_comp d.cut.f d.cut.smooth ((1 / d.T) * (N * K))
  refine ⟨max W P, hW.trans (le_max_left _ _), ?_⟩
  intro g D hD w hs j
  subst d
  match j with
  | .inr (.inr (.inl Y)) =>
    let s := Finset.univ.filter (fun e : Bond g.coarse => bondDistance Y e ≤ D.d.rcut)
    have hcount : s.card ≤ N :=
      (bond_count s (ball Y (D.d.rcut + 1)) (fun e he => ball_of_dist
        (dist_to_bond_ends (by simpa [s] using he)).1)).trans
        (Nat.mul_le_mul_left _ (ball_card _ _))
    have hw (e : Bond g.coarse) : Real.exp (-D.d.rate * bondDistance Y e) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hrate.le) (by positivity))
    have hsum : ∑ e ∈ s, Real.exp (-D.d.rate * bondDistance Y e) ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ _ ∈ s, (1 : ℝ) := Finset.sum_le_sum fun e _ => hw e
        _ = s.card := by simp
        _ ≤ _ := by exact_mod_cast hcount
    have hj := weighted_sum_jet s (fun e => Real.exp (-D.d.rate * bondDistance Y e))
      (fun e z => ‖coarseSpin z e.1 - coarseSpin z e.tip‖ ^ p *
        (1 - D.d.chordCut.f ‖coarseSpin z e.1 - coarseSpin z e.tip‖))
      w K N (by linarith) (fun _ _ => Real.exp_nonneg _) hsum
      (fun e _ => hcut _ w ((hs.coarse e.1).sub (hs.coarse e.tip)))
    have hdiv := scale_jet hj (1 / D.d.T) (C := 1 / D.d.T)
      (by rw [abs_of_nonneg (by positivity)])
    have h := (hprof _ w hdiv).mono (le_max_right W P)
    simpa only [RawData.cutoff, Function.comp_def, smul_eq_mul,
      s, Finset.sum_filter, div_eq_mul_inv, one_div, one_mul, mul_one, mul_comm] using h
  | .inr (.inr (.inr x)) =>
    exact (hwall _ w ((hs.fine x).sub (hs.centre x))).mono (le_max_left _ _)
  | .inl _ | .inr (.inl _) =>
    exact (JetAt.const 9 (1 : ℝ) w).mono (by simpa using hW.trans (le_max_left W P))

theorem uniform_guard (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (φ : ℝ → ℝ),
      g.Legal → 10 ≤ g.L → IsBump φ →
      ∀ (w : Joint g n), (∀ x, JetAt 9 (fun z : Joint g n => fineSpin z x) w A) →
        (∀ Y, JetAt 9 (fun z : Joint g n => coarseSpin z Y) w A) →
        ∀ j, JetAt 9 (ambientGuard (φ := φ) cτ cm r j) w B := by
  classical
  obtain ⟨P, hP, hpen⟩ := uniform_comp (fun z : Amb n => cτ.f ‖z‖)
    (guard_chord_smooth hτ cτ n) (A + A)
  obtain ⟨Q, hQ, hmean⟩ := uniform_comp (fun z : Amb n => cm.f (1 - ‖z‖))
    (guard_mean_smooth cm n) A
  let N : ℕ := (2 * (r + 1) + 1) ^ 2
  let B₁ := (max 1 (2 * N : ℝ)) ^ 9 * P ^ (2 * N)
  let B₂ := (max 1 (N : ℝ)) ^ 9 * Q ^ N
  have hb₁ : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_max_left _ _)) (one_le_pow₀ hP)
  have hb₂ : 1 ≤ B₂ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_max_left _ _)) (one_le_pow₀ hQ)
  refine ⟨2 ^ 9 * B₁ * B₂, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hb₁) hb₂, ?_⟩
  intro g φ hg hL hφ w hf hc j
  let s := Finset.univ.filter
    (fun e : Bond g.coarse => e.1 ∈ g.guardPatch r j ∧ e.tip ∈ g.guardPatch r j)
  have hcount := guard_card g hg j r
  have hcount' : s.card ≤ 2 * N :=
    (bond_count s (g.guardPatch r j) (fun e he =>
      (Finset.mem_filter.mp he).2.1)).trans (Nat.mul_le_mul_left _ hcount)
  have h₁ : JetAt 9 (fun z : Joint g n =>
      ∏ e ∈ s, cτ.f ‖coarseSpin z e.1 - coarseSpin z e.tip‖) w B₁ := by
    have h := Tools.jetAt_finset_prod s (A := fun _ => P)
      (f := fun e z => cτ.f ‖coarseSpin z e.1 - coarseSpin z e.tip‖)
      (fun e _ => hpen _ w ((hc e.1).sub (hc e.tip)))
    apply h.mono
    rw [Finset.prod_const]
    dsimp [B₁]
    gcongr
    · exact_mod_cast hcount'
  have h₂ : JetAt 9 (fun z : Joint g n =>
      ∏ Y ∈ g.guardPatch r j, cm.f (1 - ‖ambientMean φ (fineSpin z) Y‖)) w B₂ := by
    have h := Tools.jetAt_finset_prod (g.guardPatch r j) (A := fun _ => Q)
      (f := fun Y z => cm.f (1 - ‖ambientMean φ (fineSpin z) Y‖))
      (fun Y _ => hmean _ w (mean_jet φ hg hL hφ w A (by linarith) hf Y))
    apply h.mono
    rw [Finset.prod_const]
    dsimp [B₂]
    gcongr
  have heq : ambientGuard (φ := φ) (n := n) cτ cm r j =
      (fun z => (∏ e ∈ s, cτ.f ‖coarseSpin z e.1 - coarseSpin z e.tip‖) *
        (∏ Y ∈ g.guardPatch r j, cm.f (1 - ‖ambientMean φ (fineSpin z) Y‖))) := by
    funext z
    simp [ambientGuard, s, Finset.prod_filter]
  rw [heq]
  exact h₁.mul h₂

end SigmaModel.CompactPass


