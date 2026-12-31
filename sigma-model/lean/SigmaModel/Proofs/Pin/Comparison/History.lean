module

public import SigmaModel.Proofs.Pin.Comparison.Step
public import SigmaModel.Proofs.Pin.Inputs.Fibre
public import SigmaModel.Proofs.Pin.Transport.Transport
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Pin.Vertical.SupNorm

/-! Smooth coefficient moments and the mixed gradient estimate at L4643–L4659. -/

@[expose] public section

namespace SigmaModel.PinComparisonAux

open MeasureTheory
open scoped ENNReal Matrix

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L} {k : Fin (J + 1)}
  {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}

abbrev Planes (n : ℕ) := EuclideanSpace ℝ (Bg.RotPlane n)

def field (R : PinRun n L) (X : TorusChain) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (i : ℕ) (x : X.Grp i)
    (q : X.LocHistory J n) : Planes n :=
  liftAtSite (R.atLevel X k A i q).1 x

def transportField (R : PinRun n L) (X : TorusChain) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (i : Fin J) (x : X.Grp i)
    (q : X.LocHistory J n) : Planes n :=
  liftAtSite ((R.lift i).pinTransport R.transport X i (q i.castSucc) (q i.succ)
    (R.atLevel X k A (i.val + 1) q).1) x

def mixedField (R : PinRun n L) (X : TorusChain) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (i : ℕ)
    (e : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) (q : X.LocHistory J n) :=
  pinMixedGrad (X.per i) (R.atLevel X k A i q).2 e.1 e.2

def peak (R : PinRun n L) (X : TorusChain) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (p : ℝ) (i : ℕ) : ℝ≥0∞ :=
  max 1 ((Finset.Icc i k.val).sup fun l => pinSup (R.law X J) p (field R X k A l))

theorem peak_anti (p : ℝ) {i j : ℕ} (hij : i ≤ j) :
    peak R X k A p j ≤ peak R X k A p i := by
  unfold peak
  apply max_le_max le_rfl
  apply Finset.sup_le
  intro l hl
  exact Finset.le_sup (f := fun l => pinSup (R.law X J) p (field R X k A l)) (by
    obtain ⟨hl₁, hl₂⟩ := Finset.mem_Icc.mp hl
    exact Finset.mem_Icc.mpr ⟨hij.trans hl₁, hl₂⟩)

theorem field_le_peak (p : ℝ) (i : ℕ) (hi : i ≤ k.val) (x : X.Grp i) :
    eLpNorm (field R X k A i x) (ENNReal.ofReal p) (R.law X J) ≤ peak R X k A p i := by
  refine (entry_le_sup (field R X k A i) x).trans ?_
  exact (Finset.le_sup (f := fun l => pinSup (R.law X J) p (field R X k A l))
    (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)).trans (le_max_right _ _)

variable (Hs : PinInputs.SmoothData (X := X) R k)
  (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))

include Hs hA

theorem field_continuous (i : ℕ) (x : X.Grp i) :
    Continuous (field R X k A i x) := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun τ =>
    ((PinInputs.atLevel_smooth A Hs hA i).1 (x, τ)).history_continuous)

theorem transport_continuous (i : Fin J) (hi : i.val < k.val) (x : X.Grp i) :
    Continuous (transportField R X k A i x) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro τ
  exact (PinInputs.transport_smooth (R.lift i) X i R.transport Hs.transport
    (Hs.strength i hi) (PinInputs.atLevel_smooth A Hs hA (i.val + 1)).1
      (fun x => ⟨i.castSucc, x⟩) (fun y => ⟨i.succ, y⟩) (x, τ)).history_continuous

theorem mixed_continuous (i : ℕ) (e : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) :
    Continuous (mixedField R X k A i e) := by
  have hc (x y : X.Grp i) : Continuous (fun q => pinBlock (R.atLevel X k A i q).2 x y) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun τ =>
      ((PinInputs.atLevel_smooth A Hs hA i).2.1 (x, τ.1) (y, τ.2)).history_continuous)
  unfold mixedField pinMixedGrad
  exact (((hc _ _).sub (hc _ _)).sub (hc _ _)).add (hc _ _)

theorem field_memLp (p : ℝ) (i : ℕ) (x : X.Grp i) :
    MemLp (field R X k A i x) (ENNReal.ofReal p) (R.law X J) := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨Ag, hAg⟩ := Hs.steps
  let : IsProbabilityMeasure (R.law X J) :=
    (LocHistoryMarginals.proof n Hs.dimension R.grid Ag R.strength R.beta J X
      Hs.compatible hAg).1
  have hc := field_continuous Hs hA i x
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable B (ae_of_all _ fun q => hB q trivial)

omit Hs hA in
/-- The terminal transported tensor has zero double gradient. -/
theorem mixed_top (p : ℝ) :
    pinSup (R.law X J) p (mixedField R X k A k.val) = 0 := by
  have hzero (x y : X.Grp k) :
      pinBlock (0 : Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ) x y = 0 := by
    ext τ
    rfl
  unfold pinSup
  apply le_antisymm
  · apply Finset.sup_le
    intro e _
    have he : mixedField R X k A k.val e = 0 := by
      funext q
      simp only [mixedField, PinRun.atLevel_top, pinMixedGrad, hzero, sub_zero, add_zero]
      rfl
    rw [he, eLpNorm_zero]
  · exact bot_le

omit Hs hA in
/-- The outgoing mixed gradient at the next level has order epsilon squared,
including the terminal step. This uses the first estimate of L4650. -/
theorem next_mixed_bound (p Cp B : ℝ) (hCp : 0 ≤ Cp) (hB : 2 * Cp ≤ B)
    (i : Fin J) (hi : i.val < k.val) (hb : Real.exp 1 ≤ R.strength i)
    (hratio : R.strength i / 2 ≤ R.strength (i.val + 1))
    (hmix : ∀ (j : Fin J), j.val < k.val →
      ENNReal.ofReal (R.strength j) * pinSup (R.law X J) p (mixedField R X k A j.val) ≤
        ENNReal.ofReal Cp * peak R X k A p (j.val + 1)) :
    pinSup (R.law X J) p (mixedField R X k A (i.val + 1)) ≤
      ENNReal.ofReal B * ENNReal.ofReal (spinNoise (R.strength i) *
        Real.log (R.strength i)) ^ 2 * peak R X k A p (i.val + 1) := by
  by_cases ht : i.val + 1 = k.val
  · rw [ht, mixed_top]
    exact bot_le
  have hj : i.val + 1 < k.val := by omega
  let j : Fin J := ⟨i.val + 1, by omega⟩
  have hbpos : 0 < R.strength i := (Real.exp_pos _).trans_le hb
  have hb' : 0 < R.strength j := by dsimp [j]; linarith
  have hs : 1 ≤ Real.log (R.strength i) := (Real.le_log_iff_exp_le hbpos).mpr hb
  have he : 0 ≤ spinNoise (R.strength i) * Real.log (R.strength i) := by
    unfold spinNoise
    positivity
  have hscale : Cp / R.strength j ≤ B *
      (spinNoise (R.strength i) * Real.log (R.strength i)) ^ 2 := by
    have h₁ : Cp / R.strength j ≤ Cp / (R.strength i / 2) :=
      div_le_div_of_nonneg_left hCp (by positivity) hratio
    have h₂ : Cp / (R.strength i / 2) ≤ B / R.strength i := by
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hbpos.le
    refine h₁.trans (h₂.trans ?_)
    have hsq : spinNoise (R.strength i) ^ 2 = (R.strength i)⁻¹ := by
      rw [spinNoise, inv_pow, Real.sq_sqrt hbpos.le]
    rw [mul_pow, hsq]
    have hB₀ : 0 ≤ B := by linarith
    calc
      B / R.strength i ≤ B * ((R.strength i)⁻¹ * 1) := by
        rw [mul_one, div_eq_mul_inv]
      _ ≤ B * ((R.strength i)⁻¹ * Real.log (R.strength i) ^ 2) := by
        gcongr
        nlinarith
      _ = _ := by ring
  let G := pinSup (R.law X J) p (mixedField R X k A j.val)
  have hG : ENNReal.ofReal (R.strength j) * G ≤
      ENNReal.ofReal Cp * peak R X k A p (i.val + 1) :=
    (hmix j hj).trans (mul_le_mul_right (peak_anti p (by dsimp [j]; omega)) _)
  have hcancel : (ENNReal.ofReal (R.strength j))⁻¹ * ENNReal.ofReal (R.strength j) = 1 :=
    ENNReal.inv_mul_cancel (by simp [hb']) ENNReal.ofReal_ne_top
  change G ≤ _
  calc
    G = (ENNReal.ofReal (R.strength j))⁻¹ * (ENNReal.ofReal (R.strength j) * G) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (ENNReal.ofReal (R.strength j))⁻¹ *
        (ENNReal.ofReal Cp * peak R X k A p (i.val + 1)) := mul_le_mul_right hG _
    _ = ENNReal.ofReal (Cp / R.strength j) * peak R X k A p (i.val + 1) := by
      rw [ENNReal.ofReal_div_of_pos hb', div_eq_mul_inv]
      ring
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow he, ← ENNReal.ofReal_mul (by linarith : 0 ≤ B)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hscale) _

end

end SigmaModel.PinComparisonAux
