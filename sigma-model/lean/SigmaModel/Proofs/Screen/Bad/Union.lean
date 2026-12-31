module

public import SigmaModel.Statements.Screen.Grid
public import SigmaModel.Proofs.Cluster.Local.BadLocal
public import SigmaModel.Proofs.Cluster.Local.BadUnion
public import SigmaModel.Proofs.Cluster.Routing.ScreenHomotopy

/-!
# Screening the finite union
L6153–L6163, union bound for the relative motions of the grid.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenBad

open Bg

theorem box_data {a b t w S : ℕ} (hT : ScreeningTorus a b S t w) :
    IsScreenBox t w (10 * S) ∧ (t = 0 ∨ S ∣ t) ∧ (w = 0 ∨ S ∣ w) := by
  obtain ⟨hS, ha, hb, rfl, rfl⟩ := hT
  refine ⟨⟨by omega, Or.inr ?_, Or.inr ?_⟩, Or.inr (dvd_mul_left _ _),
    Or.inr (dvd_mul_left _ _)⟩
  all_goals
    have hta := Nat.mul_le_mul_right S ha
    have htb := Nat.mul_le_mul_right S hb
    omega

theorem log_spacing {L J k : ℕ} (hL : 2 ≤ L) :
    1 + Real.log ((screenSpacing L k (L ^ J) : ℝ) / (L ^ J : ℕ)) =
      1 + (k : ℝ) * Real.log L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  simp only [screenSpacing, Nat.cast_mul, Nat.cast_pow]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hL'.ne'), Real.log_pow]

private theorem ratio_eq {n a b t w S : ℕ} [NeZero t] [NeZero w] (hn : 3 ≤ n) (β : ℝ)
    (o : Site t w) (X : Finset (Site t w)) (old new : ScreenLabels (Site a b))
    (R : ℝ → Site t w → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR : ∀ x ∈ screenGrid o S Finset.univ, ∀ q,
      R 1 x q = Bg.quaternionSpin hn (screenRelativeArc o S old new x) q)
    (q : Config (Site t w) n) :
    screenLocalRatio hn β o S X q q old new =
      Real.log (screenGridDensity β X (screenGrid o S X) q (fun x => rotSpin (R 1 x) (q x))) -
      Real.log (screenGridDensity β X (screenGrid o S X) q ((screenGrid o S X).restrict q)) := by
  unfold screenLocalRatio
  dsimp only
  congr 3
  funext x
  have hx : (x : Site t w) ∈ screenGrid o S Finset.univ := by
    simp only [screenGrid, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp x.property).2
  simp only [Finset.restrict, screenChanged, x.property, ite_true]
  apply Subtype.ext
  have he := hR x hx (q x)
  have hnrm : ‖Bg.quaternionSpin hn (screenRelativeArc o S old new x) (q x)‖ = 1 := by
    rw [← he]
    simp
  simp only [screenSpinAction, hnrm, dite_true, rotSpin]
  exact he.symm

theorem union_bound (hgrid : ScreenGridRotation.Stmt) :
    ∀ (n L : ℕ) (hn : 3 ≤ n), 2 ≤ L → ∀ (K ε : ℝ), 0 < K → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J k : ℕ),
        IsScreenScaleData n L J K β B →
      let S := screenSpacing L k (L ^ J)
      ∀ (a b t w : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w],
        ScreeningTorus a b S t w →
      ∀ (o : Site t w) (v : Site a b) (η : Config (Site t w) n)
        (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
        let X := screenBox S (screenVertex o S v)
        μ.bind (condUpdate β X) = μ →
        let M := screenTraceBound L (L ^ J) J β B X μ
        M < ⊤ →
        μ {q | screenBadWitness hn β ε o S η q v} ≤
          ENNReal.ofReal (C * M.toReal / (1 + (k : ℝ) * Real.log L)) := by
  classical
  intro n L hn hL K ε hK hε
  obtain ⟨Kmot, hKmot, hhom⟩ := ScreenHomotopy.proof
  obtain ⟨C, hC, hrot⟩ := hgrid n L hn hL K Kmot (ε / 2) hK hKmot.le (by positivity)
  refine ⟨4 ^ 34 * C, by positivity, ?_⟩
  intro β B J k hdata S a b t w _ _ _ _ hT o v η μ _ X hμ M hM
  obtain ⟨hbox, ht, hw⟩ := box_data hT
  obtain ⟨hcard, hUnion⟩ := ScreenBadUnion.proof n a b t w S hn hT β ε o v
  let E (p : ScreenLabels (Site a b) × ScreenLabels (Site a b)) :=
    {q : Config (Site t w) n | ε / 2 < |screenLocalRatio hn β o S X q q p.1 p.2|}
  have hE (p) (hp : p ∈ screenLocalPairs v) :
      μ (E p) ≤ ENNReal.ofReal (C * M.toReal / (1 + (k : ℝ) * Real.log L)) := by
    have hoff : screenAgreesOff (screenUnitBall v) p.1 p.2 :=
      (Finset.mem_filter.mp hp).2.1
    obtain ⟨R, V, h0, _, _, h1, hsmooth, hderiv, hskew, hbd, hlip⟩ :=
      hhom n a b t w S hn hT o v p.1 p.2 hoff
    have h := hrot β B J hdata t w k hbox ht hw (screenVertex o S v) o R V
      (fun x _ => h0 x)
      (fun x _ => (hsmooth x).continuous.continuousOn)
      ⟨∅, fun τ hτ _ x hx => by
        have hd := (hsmooth x).differentiable (by simp) τ
        rw [← hderiv τ ⟨hτ.1.le, hτ.2.le⟩ x hx]
        exact hd.hasDerivAt⟩
      (fun τ _ x hx => hskew τ x hx) (fun τ _ x hx => hbd τ x hx)
      (fun τ hτ x hx y hy hxy => by
        simpa only [hxy, Nat.cast_one, mul_one] using hlip τ ⟨hτ.1.le, hτ.2.le⟩ x hx y hy)
      μ hμ hM
    simp only [log_spacing hL] at h
    have heq : E p = {q : Config (Site t w) n |
        ε / 2 < |Real.log (screenGridDensity β X (screenGrid o S X) q
          (fun x => rotSpin (R 1 x) (q x))) -
          Real.log (screenGridDensity β X (screenGrid o S X) q
            ((screenGrid o S X).restrict q))|} := by
      ext q
      change ε / 2 < |screenLocalRatio hn β o S X q q p.1 p.2| ↔ _
      rw [ratio_eq hn β o X _ _ R h1 q]
      rfl
    rw [heq]
    exact h.2
  have hbad := (ScreenBadLocal.proof n a b t w S hn hT β ε o v η).2.2.2.1
  have heq : {q | screenBadWitness hn β ε o S η q v} =
      ⋃ p ∈ screenLocalPairs v, E p := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · intro h
      obtain ⟨p, hp, he⟩ := (hUnion q q).mp ((hbad q q).mp h)
      exact ⟨p, hp, he⟩
    · rintro ⟨p, hp, he⟩
      exact (hbad q q).mpr ((hUnion q q).mpr ⟨p, hp, he⟩)
  rw [heq]
  calc
    μ (⋃ p ∈ screenLocalPairs v, E p) ≤ ∑ p ∈ screenLocalPairs v, μ (E p) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ screenLocalPairs v,
        ENNReal.ofReal (C * M.toReal / (1 + (k : ℝ) * Real.log L)) :=
      Finset.sum_le_sum hE
    _ ≤ ENNReal.ofReal (4 ^ 34 * C * M.toReal / (1 + (k : ℝ) * Real.log L)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((screenLocalPairs v).card : ℝ≥0∞) ≤ (4 : ℝ≥0∞) ^ 34 := by
        exact_mod_cast hcard
      calc
        _ ≤ (4 : ℝ≥0∞) ^ 34 * ENNReal.ofReal
            (C * M.toReal / (1 + (k : ℝ) * Real.log L)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by
          have hfour : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
          rw [← hfour, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring

end SigmaModel.ScreenBad
