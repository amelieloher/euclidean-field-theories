module

public import Phi44Eps.Statements.S10.Comparison
public import Phi44Eps.Proofs.S10.Unique.Barrier
import Phi44Eps.Proofs.S10.LateLaw.Distance
import Phi44Eps.Proofs.S10.LateLaw.Late
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# A law and the critical law in a long window

Paper `paper/phi44eps.tex`, lines 3518–3528, Step 1 of the proof of Proposition 10.1. The first law is weak on `[R_*, R_g s)`. It is seen at the length `R_g R` and compared with the critical law with `g = 1` at the length `R_1 R`. Then
`dist_R + |g - g̃| ≤ B (R^{-a} + R/s)` for `1 ≤ R < s`, where `a > 0` and `B` depend on `ε` and the static constants only.
-/

public section

open Filter Set
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedUnique

/-- `ε⁻²R_g' ≤ R_g` for small `ε` (e.fix.wait, line 3427). -/
theorem early_le_late {ε Rstar : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) (hR : 1 ≤ Rstar) (g : ℝ≥0∞) :
    ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g ≤ lateLength Rstar ε g := by
  have h := (waiting_lengths (θ := 1) h0 (by linarith) (by linarith) hR g).2
  have hpos : 0 ≤ earlyLateLength Rstar ε g := mul_nonneg (by linarith) (Real.exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hpos) h
  exact Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (by norm_num)

theorem lateLength_pos {ε Rstar : ℝ} (hR : 1 ≤ Rstar) (g : ℝ≥0∞) : 0 < lateLength Rstar ε g := mul_pos (one_pos.trans_le hR) (Real.exp_pos _)

theorem Rstar_le_lateLength {ε Rstar : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hR : 1 ≤ Rstar) (g : ℝ≥0∞) : Rstar ≤ lateLength Rstar ε g := by
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have h3 : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
  exact le_mul_of_one_le_right (zero_le_one.trans hR) (Real.one_le_exp (by positivity))

private theorem le_weightedSup {S : ℝ≥0∞} {w : ℝ → ℝ} (F : ℝ → ℝ≥0∞) {R : ℝ} (hR : R ∈ lengthWindow S) : ENNReal.ofReal (w R) * F R ≤ weightedSup S w F :=
  le_iSup₂ (f := fun R (_ : R ∈ lengthWindow S) => ENNReal.ofReal (w R) * F R) R hR

/-- A bound of a weighted supremum bounds the function by a multiple of `R^{-a} + R/s`. -/
private theorem le_of_weightedSup {a s : ℝ} (hs : 1 < s) {F : ℝ → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) (h : weightedSup (ENNReal.ofReal s) (windowWeight a s) F ≤ ENNReal.ofReal M) {R : ℝ}
    (h1 : 1 ≤ R) (h2 : R < s) : F R ≤ ENNReal.ofReal (M * spread a s R) := by
  have hs0 : 0 < s := one_pos.trans hs
  have hR0 : 0 < R := one_pos.trans_le h1
  have h3 := (le_weightedSup F ((mem_window hs0).2 ⟨h1, h2⟩)).trans h
  have h4 : 1 ≤ ENNReal.ofReal (windowWeight a s R) * ENNReal.ofReal (spread a s R) := by
    rw [← ENNReal.ofReal_mul (windowWeight_pos hs0 hR0).le]
    exact ENNReal.one_le_ofReal.2 (one_le_windowWeight_mul_spread hs0 hR0)
  calc F R ≤ (ENNReal.ofReal (windowWeight a s R) * ENNReal.ofReal (spread a s R)) * F R := le_mul_of_one_le_left zero_le h4
    _ = ENNReal.ofReal (windowWeight a s R) * F R * ENNReal.ofReal (spread a s R) := by ring
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (spread a s R) := mul_le_mul' h3 le_rfl
    _ = _ := (ENNReal.ofReal_mul hM).symm

/-- `𝓘 ≤ D + 2` for the weight of the window. -/
private theorem initial_le {ε a s D : ℝ} (hε : ε ^ 2 ≤ 1) (hs : 1 < s) (hD : 0 ≤ D) {d : ℝ≥0∞} (hd : d ≤ ENNReal.ofReal D) :
    comparisonInitial ε (ENNReal.ofReal s) (windowWeight a s) d ≤ ENNReal.ofReal (D + 2) := by
  have hs0 : 0 < s := one_pos.trans hs
  have h1 : weightedSup (ENNReal.ofReal s) (windowWeight a s) (fun R => ENNReal.ofReal R / ENNReal.ofReal s) ≤ ENNReal.ofReal 1 := by
    refine iSup₂_le fun R hR => ?_
    have hR0 : 0 < R := one_pos.trans_le ((mem_window hs0).1 hR).1
    beta_reduce
    rw [← ENNReal.ofReal_div_of_pos hs0, ← ENNReal.ofReal_mul (windowWeight_pos hs0 hR0).le]
    exact ENNReal.ofReal_le_ofReal (windowWeight_mul_div_le hs0 hR0)
  rw [comparisonInitial, windowWeight_one hs, ENNReal.ofReal_one, one_mul]
  refine (add_le_add (add_le_add hd (ENNReal.ofReal_le_ofReal hε)) h1).trans_eq ?_
  rw [← ENNReal.ofReal_add hD zero_le_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]
  congr 1
  ring

/-- The absorption step (line 3524), for the coupling difference `Δ` in the window. -/
private theorem absorb {ε a s C E L : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hE : 0 ≤ E) (hs : 1 < s) (hsmall : 4 * (C * ε ^ 2) ≤ a) {c Δ f : ℝ → ℝ}
    (hc : ∀ R, 1 ≤ R → R < s → c R ≤ -(2 * a)) (hD : ∀ R, 1 ≤ R → R < s → HasDerivAt Δ (R⁻¹ * (c R * Δ R + f R)) R)
    (hL : ∀ R, 1 ≤ R → R < s → |Δ R| ≤ L)
    (hf : weightedSup (ENNReal.ofReal s) (windowWeight a s) (fun R => ENNReal.ofReal |f R|) ≤
      ENNReal.ofReal (C * ε ^ 2) * (ENNReal.ofReal E + weightedSup (ENNReal.ofReal s) (windowWeight a s) fun R => ENNReal.ofReal |Δ R|)) :
    weightedSup (ENNReal.ofReal s) (windowWeight a s) (fun R => ENNReal.ofReal |Δ R|) ≤ ENNReal.ofReal (E + 4 * (L + 1)) := by
  have hs0 : 0 < s := one_pos.trans hs
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 1 le_rfl hs)
  set X := weightedSup (ENNReal.ofReal s) (windowWeight a s) fun R => ENNReal.ofReal |Δ R| with hX
  have hXt : X ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := s * L)) (iSup₂_le fun R hR => ?_)
    obtain ⟨h1, h2⟩ := (mem_window hs0).1 hR
    rw [ENNReal.ofReal_mul hs0.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (div_le_self hs0.le h1))) (ENNReal.ofReal_le_ofReal (hL R h1 h2))
  set x := X.toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  set M := C * ε ^ 2 * (E + x) with hM
  have hM0 : 0 ≤ M := by positivity
  have hf' : weightedSup (ENNReal.ofReal s) (windowWeight a s) (fun R => ENNReal.ofReal |f R|) ≤ ENNReal.ofReal M := by
    refine hf.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hXt, ← ENNReal.ofReal_add hE hx0, ← ENNReal.ofReal_mul (by positivity)]
  have hbound (R : ℝ) (h1 : 1 ≤ R) (h2 : R < s) : |f R| ≤ M * spread a s R :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 (spread_pos hs0 (one_pos.trans_le h1)).le)).1 (le_of_weightedSup hs hM0 hf' h1 h2)
  have key (R : ℝ) (h1 : 1 ≤ R) (h2 : R < s) := abs_le_spread ha hM0 hs0 hc hbound hD h1 h2
  set A := M / a + |Δ 1| + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  have hXA : X ≤ ENNReal.ofReal (2 * A) := by
    refine iSup₂_le fun R hR => ?_
    obtain ⟨h1, h2⟩ := (mem_window hs0).1 hR
    have hR0 : 0 < R := one_pos.trans_le h1
    have hw := (windowWeight_pos (a := a) hs0 hR0).le
    rw [← ENNReal.ofReal_mul hw]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (key R h1 h2) hw).trans ?_)
    have h3 := mul_le_mul_of_nonneg_left (windowWeight_mul_spread_le (a := a) hs0 hR0) hA0
    linarith
  have h3 : x ≤ 2 * A := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hXA).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have h4 : 4 * (M / a) ≤ E + x := by
    rw [← mul_div_assoc, div_le_iff₀ ha, hM]
    have := mul_le_mul_of_nonneg_right hsmall (add_nonneg hE hx0)
    linarith
  have h5 := hL 1 le_rfl hs
  rw [← ENNReal.ofReal_toReal hXt]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **A law and the critical law in a long window** (Step 1, lines 3518–3528). -/
theorem exists_window (h : LawComparison.Stmt) : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => 1 ≤ K.Rstar ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∃ a > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : ℝ≥0∞) (lam s : ℝ), IsFerroParam g (-lam) → 1 < s →
      WeakOn K ε g lam (lengthsFrom K.Rstar (ENNReal.ofReal (lateLength K.Rstar ε g * s))) → ∀ R : ℝ, 1 ≤ R → R < s →
        lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam (lateLength K.Rstar ε g * R) 1 (criticalMass ε 1) (lateLength K.Rstar ε 1 * R) ≤ ENNReal.ofReal (B * spread a s R) ∧
        |runningCoupling ε g lam (lateLength K.Rstar ε g * R) - runningCoupling ε 1 (criticalMass ε 1) (lateLength K.Rstar ε 1 * R)| ≤ B * spread a s R := by
  filter_upwards [h, lateLaw, lateLawDistance, criticalMassFlowCritical] with Cw ⟨θ, hθ, _, h1⟩ h2 h3 ⟨_, h4⟩
  refine ((((h1.and h2).and h3).and h4).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono
    fun K _ ⟨⟨⟨⟨⟨C₂, ε₁, hε₁, H1⟩, c, hc, C₁, ε₂, hε₂, H2⟩, D, ε₃, hε₃, H3⟩, ε₄, hε₄, H4⟩, _, _, hK⟩ => ⟨hK, ?_⟩
  set Q := max C₁ 1 with hQ
  have hQ1 : 1 ≤ Q := le_max_right _ _
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  set P := max C₂ 0 with hP
  have hP0 : 0 ≤ P := le_max_right _ _
  set c₃ := c / (8 * Q) with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (min (1 / 4) (1 / (2 * Q))) (min (min (c₃ / (4 * P + 1)) (θ / c₃)) (2 * c₃ / Q))), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩, e9⟩ :
      ((ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < ε₄) ∧ (ε < 1 / 4 ∧ ε < 1 / (2 * Q)) ∧ (ε < c₃ / (4 * P + 1) ∧ ε < θ / c₃) ∧ ε < 2 * c₃ / Q := by simpa only [lt_min_iff] using hlt
  rw [lt_div_iff₀ (by positivity)] at e6 e7 e8 e9
  set a := c₃ * ε with ha
  have ha0 : 0 < a := by positivity
  set E := max D 0 + 2 with hE
  have hE0 : 0 ≤ E := by positivity
  set T := E + (E + 4 * (2 * Q + 1)) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨a, ha0, (P + 1) * T, by positivity, fun g lam s hf hs hw R hR1 hRs => ?_⟩
  have hs0 : 0 < s := one_pos.trans hs
  obtain ⟨-, hf', hw', -⟩ := H4 ε h0.le e4 1 one_pos
  set N₁ := lateLength K.Rstar ε g with hN₁
  set N₂ := lateLength K.Rstar ε 1 with hN₂
  have hN₁0 : 0 < N₁ := lateLength_pos hK g
  have hN₂0 : 0 < N₂ := lateLength_pos hK 1
  have hE₁ := early_le_late h0 e5.le hK g
  have hE₂ := early_le_late h0 e5.le hK 1
  have hlt₁ {r : ℝ} (hr : r < s) : ENNReal.ofReal (N₁ * r) < ENNReal.ofReal (N₁ * s) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hN₁0 hs0)).2 (mul_lt_mul_of_pos_left hr hN₁0)
  have L1 (r : ℝ) (h1 : 1 ≤ r) (h2 : r < s) := H2 ε h0 e2 g lam hf _ hw (N₁ * r) (hE₁.trans (le_mul_of_one_le_right hN₁0.le h1)) (hlt₁ h2)
  have L2 (r : ℝ) (h1 : 1 ≤ r) := H2 ε h0 e2 1 _ hf' ⊤ (hw'.mono (lengthsFrom_top _).subset) (N₂ * r) (hE₂.trans (le_mul_of_one_le_right hN₂0.le h1)) ENNReal.ofReal_lt_top
  have hdist := H3 ε h0 e3 g 1 lam hf one_pos _ hw (N₁ * 1) (N₂ * 1) (hE₁.trans_eq (mul_one _).symm) (hlt₁ hs) (hE₂.trans_eq (mul_one _).symm) (LinearIsometryEquiv.refl ℝ Space)
  have hC₁Q : C₁ * ε ≤ Q * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le
  have hC₁Q2 : C₁ * ε ^ 2 ≤ Q * ε ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have haθ : a ≤ θ := by rw [ha, mul_comm]; exact e8.le
  have hprod : ENNReal.ofReal N₁ * ENNReal.ofReal s = ENNReal.ofReal (N₁ * s) := (ENNReal.ofReal_mul hN₁0.le).symm
  obtain ⟨hB, f, hfd, hfb⟩ := H1 ε h0 e1 g 1 lam N₁ N₂ (ENNReal.ofReal s) hf one_pos (ENNReal.one_lt_ofReal.2 hs) hE₁ hE₂ (by rw [hprod]; exact hw)
    (LinearIsometryEquiv.refl ℝ Space) (windowWeight a s) (isComparisonWeight_windowWeight ha0.le haθ hs)
  have hI : comparisonInitial ε (ENNReal.ofReal s) (windowWeight a s) (lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam (N₁ * 1) 1 (criticalMass ε 1) (N₂ * 1)) ≤ ENNReal.ofReal E :=
    initial_le (by nlinarith) hs (le_max_right _ _) (hdist.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hsup := absorb (ε := ε) (C := P) (E := E) (L := 2 * Q) (c := fun r => ε - runningBeta ε 1 (criticalMass ε 1) (N₂ * r) * (runningCoupling ε g lam (N₁ * r) + runningCoupling ε 1 (criticalMass ε 1) (N₂ * r)))
    ha0 hP0 hE0 hs ?_ ?_ (fun r h1 h2 => hfd r ((mem_window hs0).2 ⟨h1, h2⟩)) ?_ ?_
  · have hbd := add_le_add hI hsup
    rw [← ENNReal.ofReal_add hE0 (by positivity)] at hbd
    have hd := hB.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C₂ 0)) hbd).trans_eq (ENNReal.ofReal_mul hP0).symm)
    have hv := (spread_pos (a := a) hs0 (one_pos.trans_le hR1)).le
    refine ⟨(le_of_weightedSup hs (by positivity) hd hR1 hRs).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hv)), ?_⟩
    have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_of_weightedSup hs (by positivity) hsup hR1 hRs)
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ hv)
    have := mul_nonneg hP0 hT0
    linarith
  · have h5 : 4 * P * ε ≤ c₃ := by linarith
    have := mul_le_mul_of_nonneg_right h5 h0.le
    rw [ha]
    linarith
  · intro r h1 h2
    obtain ⟨⟨l1, -⟩, -⟩ := L1 r h1 h2
    obtain ⟨⟨m1, m2⟩, -, -, -, -, -, m3⟩ := L2 r h1
    have m4 := (abs_le.1 (m3 rfl).2).1
    set β := runningBeta ε 1 (criticalMass ε 1) (N₂ * r) with hβ
    set g₁ := runningCoupling ε g lam (N₁ * r) with hg₁
    set g₂ := runningCoupling ε 1 (criticalMass ε 1) (N₂ * r) with hg₂
    have hg₂0 : 0 < g₂ := (mul_pos hc h0).trans_le m1
    have h5 : ε / 2 ≤ β * g₂ := by nlinarith
    have hβ0 : 0 < β := pos_of_mul_pos_left ((half_pos h0).trans_le h5) hg₂0.le
    have h6 : 1 / 2 ≤ β * Q := by
      have h7 : β * g₂ ≤ β * (Q * ε) := mul_le_mul_of_nonneg_left (m2.trans hC₁Q) hβ0.le
      by_contra hcon
      have := mul_lt_mul_of_pos_right (not_le.1 hcon) h0
      linarith
    have h7 : 4 * a ≤ β * g₁ := by
      have h8 : β * (c * ε) ≤ β * g₁ := mul_le_mul_of_nonneg_left l1 hβ0.le
      have h9 : c = 8 * Q * c₃ := by rw [hc₃]; field_simp
      have h10 := mul_le_mul_of_nonneg_right h6 (mul_pos hc₃0 h0).le
      rw [h9] at h8
      rw [ha]
      linarith
    have h8 : Q * ε ^ 2 ≤ 2 * a := by
      have := mul_le_mul_of_nonneg_right e9.le h0.le
      rw [ha]
      linarith
    linarith
  · intro r h1 h2
    obtain ⟨⟨l1, l2⟩, -⟩ := L1 r h1 h2
    obtain ⟨⟨m1, m2⟩, -⟩ := L2 r h1
    have h5 := mul_pos hc h0
    have h6 : Q * ε ≤ Q := mul_le_of_le_one_right hQ0.le (by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact hfb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg _))) (add_le_add hI le_rfl))

end Phi44Eps.Proofs.FixedUnique
