module

public import SigmaModel.Statements.Drift.Ordinary
import SigmaModel.Proofs.Obs.Law.OrdinaryStep
import SigmaModel.Proofs.Drift.SquarePrefix.Iteration
import SigmaModel.Proofs.Drift.SquarePrefix.Density
import SigmaModel.Proofs.Model.Free.FreeAverage

/-!
# SquarePrefix (L327–332, L762–772, L2141–2151, L2664–2666)

The abstract chain density agrees with the literal observations on square tori.
-/

public section

namespace SigmaModel.SquarePrefix

private theorem gibbs_heq {n a a' : ℕ} [NeZero a] [NeZero a'] (β : ℝ) (h : a = a') :
    HEq (fun q : Config (Site a a) n => Real.exp (-torusEnergy β q))
      (fun q : Config (Site a' a') n => Real.exp (-torusEnergy β q)) := by
  subst a'
  rfl

private theorem observe_gibbs_iter {n L a w : ℕ} [NeZero L] [NeZero a] [NeZero w]
    (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ) (hL : 8 ≤ L)
    {β : ℝ} (hβ : 0 < β) (ha : a = L * w) (ha3 : 3 ≤ a)
    (j : ℕ) (b : ℕ → ℝ) (hb : ∀ i ≤ j, 0 < b i)
    (hweight : 0 < ∑ k, rawWeight φ L k) :
    (ordinaryGrid φ L).observe (Periods.square a a) (Periods.square w w) (b j)
      (obsIter φ L a j b (fun q => Real.exp (-torusEnergy (n := n) β q))) =
    obsIter φ L w (j + 1) b (fun q => Real.exp (-torusEnergy β q)) := by
  subst a
  have hi := obsIter_gibbs_integrable hn hφ hL hβ ha3 j b (fun i hi => hb i hi.le)
  have hstep := funext fun V =>
    OrdinaryStep.proof n φ L w (b j) _ V (by omega) (hb j le_rfl) hweight hi
  refine hstep.trans ?_
  apply obsIter_last
  apply gibbs_heq
  rw [obsSide_eq, obsSide_eq, pow_succ]
  ring

/-- The observed Gibbs density on a compatible square chain is the literal iteration. -/
theorem squareChain_observed {n L : ℕ} [NeZero L] (hn : 3 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (hL : 8 ≤ L) {β : ℝ} (hβ : 0 < β)
    (b : ℕ → ℝ) (t : ℕ → ℕ) [∀ i, NeZero (t i)] :
    ∀ j, (∀ i < j, t i = L * t (i + 1)) → (∀ i ≤ j, 3 ≤ t i) →
      (∀ i < j, 0 < b i) →
      (rectChain t t).observed (fun _ => ordinaryGrid φ L) b
        ((rectChain t t).gibbs (n := n) β) j =
      obsIter φ L (t j) j b (fun q => Real.exp (-torusEnergy β q)) := by
  have hweight : 0 < ∑ k, rawWeight φ L k := by
    have hnon : 0 ≤ ∑ k, rawWeight φ L k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    by_contra! h
    have hz := le_antisymm h hnon
    have hs := (FreeAverage.proof φ hφ L hL).2.1
    simp [obsWeight, hz] at hs
  intro j
  induction j with
  | zero =>
    intro _ _ _
    funext q
    change Real.exp (-periodEnergy (Bg.reduceSite (t 0) (t 0)) β q) =
      Real.exp (-torusEnergy β q)
    rw [periodEnergy_reduceSite]
  | succ j ih =>
    intro ht hside hb
    simp only [TorusChain.observed]
    rw [ih (fun i hi => ht i (by omega)) (fun i hi => hside i (by omega))
      (fun i hi => hb i (by omega))]
    exact observe_gibbs_iter hn hφ hL hβ (ht j (by omega)) (hside j (by omega)) j b
      (fun i hi => hb i (by omega)) hweight

end SigmaModel.SquarePrefix

namespace SigmaModel

theorem SquarePrefix.proof : SquarePrefix.Stmt := by
  intro n hn φ hφ L _ hL K hgrid s C β b Y j hC hβ hb hM hj hpre w _ hw
  let t := towerSide L w j
  have had : (rectChain t t).IsAdmitted K.grid s C j := by
    rw [hgrid]
    exact rectChain_isAdmitted φ L w w j s C hj (fun i hi => ⟨hw i hi, hw i hi⟩)
  have hside (i : ℕ) (hi : i ≤ j) : 3 ≤ t i := by
    have hMi : (1 : ℝ) ≤ s.M i := by exact_mod_cast hM i hi
    have hr : (3 : ℝ) ≤ (L : ℝ) ^ (j - i) * w :=
      hC.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ C) hMi).trans (hw i hi))
    have ht : (3 : ℝ) ≤ (t i : ℝ) := by simpa [t, towerSide] using hr
    exact_mod_cast ht
  have heq := SquarePrefix.squareChain_observed hn hφ hL hβ b t j
    (fun i hi => towerSide_eq_mul L w hi) hside hb
  have hden := hpre.2 (rectChain t t) had j le_rfl (t j : ℝ)
    (Periods.long_square (t j) (t j) _ le_rfl le_rfl)
  change K.DensityAt s j (b j) (Y j) (Periods.square (t j) (t j)) (t j : ℝ)
    ((rectChain t t).observed K.grid b ((rectChain t t).gibbs β) j) at hden
  rw [hgrid, heq] at hden
  have hlast : t j = w := by simp [t, towerSide]
  have transfer (a : ℕ) [NeZero a] (ha : a = w) :
      K.DensityAt s j (b j) (Y j) (Periods.square a a) (a : ℝ)
        (obsIter φ L a j b (fun q => Real.exp (-torusEnergy β q))) →
      K.DensityAt s j (b j) (Y j) (Periods.square w w) (w : ℝ)
        (obsIter φ L w j b (fun q => Real.exp (-torusEnergy β q))) := by
    subst a
    exact id
  exact transfer (t j) hlast hden

end SigmaModel

