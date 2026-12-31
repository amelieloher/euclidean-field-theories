module

public import Phi44Eps.Statements.S10.Comparison
import Phi44Eps.Proofs.S10.Compare.Build
import Phi44Eps.Proofs.S10.Compare.Chain
import Phi44Eps.Proofs.S10.Compare.Range
import Phi44Eps.Proofs.S10.Compare.Weighted
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# Proposition 10.5, Comparison

Paper `paper/phi44eps.tex`, lines 3472–3482 and 3694–3748. The proof uses the first situation of Theorem 9.10 as a hypothesis. The absolute constant is `θ = min(c/2, 1/100)` with the exponent `c` of that theorem.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

open Compare

namespace Compare

/-- The bounds of Proposition 10.5 for all situations with small `ε`. -/
private theorem exists_bounds {C : ℝ≥0∞} (hC : C ≠ ⊤) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) : ∃ A : ℝ, 0 ≤ A ∧ ∃ κ > (0 : ℝ), ∀ i : Setting C c K, i.D.ε < κ →
    Setting.nrm Duo.dist i ≤ ENNReal.ofReal A * (i.init + Setting.nrm Duo.dg i) ∧
      Setting.nrm (fun D R => ENNReal.ofReal |D.rest R|) i ≤ ENNReal.ofReal (A * i.D.ε ^ 2) * (i.init + Setting.nrm Duo.dg i) := by
  obtain ⟨A₀, hA₀, h0⟩ := Setting.exists_absorb (C := C) (c := c) (K := K) hC hc hK
  obtain ⟨A₁, hA₁, h1⟩ := Setting.dist_dom (C := C) (c := c) (K := K) hC hc hK
  obtain ⟨A₂, hA₂, h2⟩ := Setting.rest_dom (C := C) (c := c) (K := K) hC hc hK
  set B : ℝ≥0∞ := (A₁ + A₂) * (4 * A₀ + 1) with hB
  have hBt : B ≠ ⊤ := by finiteness
  have hκ : (0 : ℝ) < 2 * (A₀.toReal + 1) := by positivity
  refine ⟨B.toReal, ENNReal.toReal_nonneg, (2 * (A₀.toReal + 1))⁻¹, inv_pos.2 hκ, fun i hi => ?_⟩
  have hε := i.D.ε_pos
  have hsmall : A₀ * i.e ≤ 2⁻¹ := by
    have h3 : i.D.ε * (2 * (A₀.toReal + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hi.le hκ.le
      rwa [inv_mul_cancel₀ hκ.ne'] at this
    have h4 : A₀.toReal * i.D.ε ≤ 2⁻¹ := by nlinarith [ENNReal.toReal_nonneg (a := A₀)]
    calc A₀ * i.e = ENNReal.ofReal (A₀.toReal * i.D.ε) := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA₀]; rfl
      _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal h4
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hJ := h0 i hsmall
  have hB' {A : ℝ≥0∞} (hA : A ≤ A₁ + A₂) : A * i.J ≤ B * (i.init + Setting.nrm Duo.dg i) := by
    rw [hB, mul_assoc]
    exact mul_le_mul' hA hJ
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hBt, ENNReal.ofReal_pow hε.le]
  refine ⟨(h1 i).trans (hB' le_self_add), (h2 i).trans ?_⟩
  calc A₂ * (i.e ^ 2 * i.J) = i.e ^ 2 * (A₂ * i.J) := mul_left_comm _ _ _
    _ ≤ i.e ^ 2 * (B * (i.init + Setting.nrm Duo.dg i)) := mul_le_mul' le_rfl (hB' (le_add_of_nonneg_left zero_le))
    _ = _ := by rw [← mul_assoc, mul_comm (i.e ^ 2)]; rfl

end Compare

/-- **Proposition 10.5, Comparison** (`p.fix.compare`, line 3472), from the first situation of Theorem 9.10. -/
theorem lawComparison_of (h : Phi44Eps.LinearEquation.partTwoLaws.Stmt) : Phi44Eps.LawComparison.Stmt := by
  obtain ⟨U, hU, hunscale⟩ := exists_unscale
  filter_upwards [h, exists_lateIndex, criticalMassFlowCritical] with Cw ⟨c, hc, L, h1⟩ h2 ⟨_, h3⟩
  refine ⟨min (c / 2) (1 / 100), by positivity, min_le_right _ _, ?_⟩
  refine ((h1.and h2).and (h3.and (forStaticConstants_bounds Cw (δ₀ := 1 / 20) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1))).mono
    fun K _ ⟨⟨⟨ε₁, hε₁, H1⟩, hK, C₀, hC₀, ε₂, hε₂, H2⟩, ⟨ε₃, hε₃, H3⟩, ⟨_, hδ⟩, _⟩ => ?_
  have hCt : C₀ + U ≠ ⊤ := by finiteness
  obtain ⟨A, hA, κ, hκ, hbounds⟩ := exists_bounds hCt hc (le_max_right L 0)
  refine ⟨A, min (min (min ε₁ ε₂) (min ε₃ κ)) (1 / 10), by positivity, fun ε h0 hε g₁ g₂ lam₁ N₁ N₂ S hf hg₂ hS hN₁ hN₂ hw O w hweight => ?_⟩
  obtain ⟨⟨⟨e1, e2⟩, e3, eκ⟩, e10⟩ : ((ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < κ) ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hε
  obtain ⟨-, hf', hw', -⟩ := H3 ε h0.le e3 g₂ hg₂
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  obtain ⟨w1, s1⟩ := wait_le hK h0 (by linarith) hN₁
  obtain ⟨w2, s2⟩ := wait_le hK h0 (by linarith) hN₂
  have p1 := hK0.trans_le s1
  have p2 := hK0.trans_le s2
  have weak₁ {R : ℝ} (hR : R ∈ lengthWindow S) : WeakOn K ε g₁ lam₁ (Set.Icc K.Rstar (N₁ * R)) := fun r hr => hw r ⟨hr.1, window_lt p1 hR hr.2⟩
  have weak₂ {R : ℝ} : WeakOn K ε g₂ (criticalMass ε g₂) (Set.Icc K.Rstar R) := fun r hr => hw' r hr.1
  have start₁ {R : ℝ} (hR : R ∈ lengthWindow S) : N₁ ≤ N₁ * R := le_mul_of_one_le_right p1.le hR.1
  have start₂ {R : ℝ} (hR : R ∈ lengthWindow S) : N₂ ≤ N₂ * R := le_mul_of_one_le_right p2.le hR.1
  let D : Duo (C₀ + U) :=
    { ε := ε, g₁ := g₁, g₂ := g₂, lam₁ := lam₁, lam₂ := criticalMass ε g₂, N₁ := N₁, N₂ := N₂, S := S, O := O, ε_pos := h0, one_lt := hS, wait₁ := w1, wait₂ := w2
      late₁ := fun R hR => by
        obtain ⟨-, j, rfl, rfl, rfl, hj⟩ := H2 ε h0 e2 g₁ lam₁ hf (N₁ * R) (weak₁ hR) (hN₁.trans (start₁ hR))
        obtain ⟨i, i1, i2, i3, i4⟩ := j.enlarge (C' := C₀ + U) le_self_add
        exact ⟨i, i1, i2, i3, i4.trans hj⟩
      late₂ := fun R hR => by
        obtain ⟨-, j, j1, j2, j3, j4⟩ := H2 ε h0 e2 g₂ (criticalMass ε g₂) hf' (N₂ * R) weak₂ (hN₂.trans (start₂ hR))
        obtain ⟨i, i1, i2, i3, i4⟩ := j.enlarge (C' := C₀ + U) le_self_add
        exact ⟨i, i1.trans j1, i2.trans j2, i3.trans j3, i4.trans j4⟩
      mass₁ := fun R hR => (weak₁ hR (N₁ * R) ⟨s1.trans (start₁ hR), le_rfl⟩).mass.trans hδ
      mass₂ := fun R hR => (hw' (N₂ * R) (s2.trans (start₂ hR))).mass.trans hδ
      unscale := (hunscale ε h0.le e10.le).trans (le_add_of_nonneg_left zero_le) }
  have hsit : IsTwoLawSituation K ε ![N₁, N₂] ![g₁, g₂] ![lam₁, criticalMass ε g₂] 1 S := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    exacts [hf, hf', hK.trans s1, hK.trans s2, s1.trans_eq (mul_one _).symm, s2.trans_eq (mul_one _).symm, hw, fun r hr => hw' r hr.1]
  let i : Setting (C₀ + U) c (max L 0) :=
    { D := D, θ := min (c / 2) (1 / 100), w := w, weight := hweight, θ_le := min_le_right _ _, θ_le' := min_le_left _ _
      bounds := linear_enlarge one_pos (le_max_left L 0) (H1 ε h0.le e1 ![N₁, N₂] ![g₁, g₂] ![lam₁, criticalMass ε g₂] ![LinearIsometryEquiv.refl ℝ Space, O] 1 S hsit) }
  obtain ⟨b1, b2⟩ := hbounds i eκ
  have hdist (R : ℝ) (hR : R ∈ lengthWindow S) : lawDistance ε O g₁ lam₁ (N₁ * R) g₂ (criticalMass ε g₂) (N₂ * R) = D.dist R := D.dist_eq hR
  have hd1 := hdist 1 (one_mem_lengthWindow hS)
  have hdg : (weightedSup S w fun R => ENNReal.ofReal |runningCoupling ε g₁ lam₁ (N₁ * R) - runningCoupling ε g₂ (criticalMass ε g₂) (N₂ * R)|) = Setting.nrm Duo.dg i := by
    refine congrArg (weightedSup S w) (funext fun R => ?_)
    exact (Real.enorm_eq_ofReal_abs _).symm
  intro g g' β' dist bound
  have hbound : bound = i.init + Setting.nrm Duo.dg i := by
    change comparisonInitial ε S w (lawDistance ε O g₁ lam₁ (N₁ * 1) g₂ (criticalMass ε g₂) (N₂ * 1)) + _ = comparisonInitial ε S w (D.dist 1) + _
    rw [hd1, hdg]
  rw [hbound]
  exact ⟨(weightedSup_mono fun R hR => (hdist R hR).le).trans b1, D.rest, fun R hR => D.coupling_deriv hR, b2⟩

end Phi44Eps.Proofs
