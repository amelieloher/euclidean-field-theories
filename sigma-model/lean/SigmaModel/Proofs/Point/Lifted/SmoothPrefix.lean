module

public import SigmaModel.Proofs.Cost.LiftOne.Period
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Drift.MapFolding.Winding

/-! Smooth finite-history lift coefficients for e.point.project (L7534–L7538, L7582–L7587).
The threshold ensures that the one-step smoothness theorem applies on the entire prefix. -/

public section

namespace SigmaModel.PointLifted

open CostLiftOne

/-- At a sufficiently large terminal stiffness and with the logarithmic period margin,
every offered lift below the retained observation is smooth. -/
theorem smooth_family {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {Fclass : FormClass}
    {K : StepRules} {A : ℝ} {σ : ℕ → ℕ → ℝ} (hrules : LocRegularRules K φ L Ag A σ)
    {d : ℕ → ℕ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    {P D H M₀ : ℝ} (hH : 2 ≤ H) (hM : 0 < M₀)
    (Jorder : ℕ) (Cjet : ℕ → ℝ) :
    ∃ B₁ : ℝ, 1 < B₁ ∧
      ∀ {Pper : ℝ}, 31 ≤ Pper →
      ∀ {s : StepScales n} {β : ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
        {κ : ℕ → Lattice → ℝ} {Cf : ℕ → Lattice → Lattice → ℝ}
        {Jhist j J : ℕ} {t : ℕ → ℕ} [∀ k, NeZero (t k)],
      B₁ ≤ B J →
      LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y t t Jhist j →
      LocMarginAt L s.N j J (t 0) (t 0) (B j) Pper →
      ∀ U : ℕ → LiftStepData n L,
      LiftProductFamily U K φ Ag Fclass σ A d c C Jorder j Cjet b κ Cf →
      ∀ k < j, LiftSmoothKernel ((U k).kernel (rectChain t t) k) := by
  obtain ⟨T, hT, hperiod⟩ := period_size n L hL M₀ hM.le
  obtain ⟨_, hsm⟩ := LiftOneSmooth.proof n hn L hL φ Ag Fclass σ A d c C 2
    hc hcC (by norm_num) 0
  obtain ⟨_, bs, _, hbs, hsm⟩ := hsm Jorder Cjet
  let B₁ := 2 + T + increment n L + 3 * M₀ + bs
  have hbs0 := (Real.exp_pos 1).trans hbs
  have hinc : 0 ≤ increment n L := le_max_left _ _
  refine ⟨B₁, by dsimp [B₁]; linarith, ?_⟩
  intro Pper hPper s β b B Y κ Cf Jhist j J t _ hB hhist hmar U hU k hk
  have hbig : 2 + T + increment n L + 3 * M₀ + bs ≤ B J := hB
  have hjJ := hmar.1
  have hjhist := hhist.2.2.2.2.1
  have scales := scaleBounds hn hL hH hhist.1 hmar.2.1 (by linarith : 1 ≤ B J)
  have hc' : (rectChain t t).IsCompatible (fun _ => ordinaryGrid φ L) Jhist := by
    rw [← hrules.2.1]
    exact hhist.2.1.compatible
  have hsize : Real.log (b k)^30 ≤ (t k : ℝ) := by
    apply (hperiod J j β b B scales hjJ.le (by linarith) Pper hPper
      hmar.2.2.2.2 k hk.le).trans
    have hside := rectangular_side hc' k (by omega)
    obtain ⟨u, hu⟩ := hmar.2.2.1
    have hmul : L^k * t k = L^k * (L^(J-k)*u) := by
      rw [← hside, hu, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ J)]
    have htu : t k = L^(J-k)*u := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hmul
    exact_mod_cast Nat.le_of_dvd (NeZero.pos (t k)) ⟨u, htu⟩
  obtain ⟨hmatch, hord, hupper, hloc, hspec⟩ := hU k hk
  obtain ⟨hR, hlev, hb, hbnext, _, _⟩ := hmatch
  have hgrid : (U k).grid = ordinaryGrid φ L := by
    rw [LiftStepData.grid, hR, hlev, hrules.2.1]
  have hBS : bs ≤ (U k).strength := by
    rw [hb]
    linarith [scales.b_lower (by omega : k ≤ J)]
  have hpatch : LiftPatchPeriod (U k) (rectChain t t) k := by
    refine ⟨by rw [hgrid]; exact hc' k (by omega), ?_⟩
    rw [hb]
    intro z hz hpz
    exact hsize.trans (DriftMapFold.square_long (t k) z hz hpz)
  have hratio := scales.ratio hM.le (by linarith) (by omega : k < J)
  exact (hsm (U k) hBS hord hloc hupper hspec
    (by rw [hb, hbnext]; linarith [hratio.1])
    (by rw [hb, hbnext]; exact hratio.2) (rectChain t t) k hpatch).1

end SigmaModel.PointLifted
