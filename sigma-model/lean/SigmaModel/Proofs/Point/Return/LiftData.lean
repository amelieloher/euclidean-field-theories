module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Cost.LiftOne.Period
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Drift.MapFolding.Winding
public import SigmaModel.Proofs.Tools.History.SmoothKernel

/-! # Smoothness and support of one-step lifts on the history (L7534–L7538, L7541). -/

public section

namespace SigmaModel.PointReturn

open CostLiftOne

/-- The range and smoothness bounds apply together to the same finite lift family. -/
theorem smooth_range_family {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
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
      ∀ k < j, LiftSmoothKernel ((U k).kernel (rectChain t t) k) ∧
        ∀ x y q V, (U k).kernel (rectChain t t) k q V x y ≠ 0 →
          (rectChain t t).liftParentDist (ordinaryGrid φ L) k x.1 y.1 ≤ Real.log (b k)^18 := by
  obtain ⟨T, hT, hperiod⟩ := period_size n L hL M₀ hM.le
  obtain ⟨br, hbr, hrange⟩ := LiftOneRange.proof n hn L hL φ Ag Fclass σ A d Cjet Jorder
  obtain ⟨_, hsm⟩ := LiftOneSmooth.proof n hn L hL φ Ag Fclass σ A d c C 2
    hc hcC (by norm_num) 0
  obtain ⟨_, bs, _, hbs, hsm⟩ := hsm Jorder Cjet
  let B₁ := 2 + T + increment n L + 3 * M₀ + bs + br
  have hbs0 := (Real.exp_pos 1).trans hbs
  have hbr0 := (Real.exp_pos 1).trans hbr
  have hinc : 0 ≤ increment n L := le_max_left _ _
  refine ⟨B₁, by dsimp [B₁]; linarith, ?_⟩
  intro Pper hPper s β b B Y κ Cf Jhist j J t _ hB hhist hmar U hU k hk
  have hbig : 2 + T + increment n L + 3 * M₀ + bs + br ≤ B J := hB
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
  have hBR : br ≤ (U k).strength := by
    rw [hb]
    linarith [scales.b_lower (by omega : k ≤ J)]
  have hpatch : LiftPatchPeriod (U k) (rectChain t t) k := by
    refine ⟨by rw [hgrid]; exact hc' k (by omega), ?_⟩
    rw [hb]
    intro z hz hpz
    exact hsize.trans (DriftMapFold.square_long (t k) z hz hpz)
  have hratio := scales.ratio hM.le (by linarith) (by omega : k < J)
  refine ⟨(hsm (U k) hBS hord hloc hupper hspec
    (by rw [hb, hbnext]; linarith [hratio.1])
    (by rw [hb, hbnext]; exact hratio.2) (rectChain t t) k hpatch).1, ?_⟩
  have hpos V : (liftGaussianCov (Real.log (U k).strength) (U k).upper
      ((U k).chart.precision V)).PosDef := by
    rw [hupper]
    exact (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
  intro x y q V hne
  by_contra! hfar
  exact hne ((hrange (U k) hBR hord hloc hpos (rectChain t t) k hpatch x y).1
    (by rwa [hgrid, hb]) q V)

/-- A smooth lift kernel has the joint-sum ambient extensions used in the weak adjoint. -/
theorem kernel_cOne {G H : Type} [Fintype G] [Fintype H] {n : ℕ}
    {U : LiftKernel G H n} (hU : LiftSmoothKernel U) :
    ∀ a d, ∃ V : ((G ⊕ H) → Amb n) → ℝ,
      SpinCOne V ∧ ∀ q₀ q₁, U q₀ q₁ a d =
        V (Sum.elim (fun x => (q₀ x : Amb n)) fun x => (q₁ x : Amb n)) := by
  intro a d
  obtain ⟨F, hF, he⟩ := Tools.smoothKernel_coeff_smooth hU a d
  let V := fun q : (G ⊕ H) → Amb n => F (fun x => q (.inl x), fun y => q (.inr y))
  have hV : ContDiff ℝ (⊤ : ENat) V := hF.comp
    ((contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _).prodMk
      (contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _))
  exact ⟨V, ⟨Set.univ, isOpen_univ, (hV.of_le (by simp)).contDiffOn, fun _ => trivial⟩,
    fun q₀ q₁ => (he q₀ q₁).symm⟩

end SigmaModel.PointReturn
