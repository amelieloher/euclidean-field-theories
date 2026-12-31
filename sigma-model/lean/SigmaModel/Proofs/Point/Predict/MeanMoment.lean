module

public import SigmaModel.Proofs.Mob.MeanCloseness.Geometry
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Spin.Prediction.Predictor
public import SigmaModel.Proofs.Spin.Grouped.Level
public import SigmaModel.Statements.Point.Prediction

/-! Tensor comparison on the prediction history, L7684–L7694.
The cell average and the terminal prediction are compared with the same harmonic. -/

public section

namespace SigmaModel.PointPredictAux

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem proj_centered (x : Lattice) : Bg.centeredSite ((Periods.square 0 0).proj x) = x := by
  funext i
  fin_cases i <;> rfl

theorem descendant_cell {d : ℕ} (z : Site 0 0) :
    (spinDescendants d (Bg.centeredSite z) none).image (Periods.square 0 0).proj =
      square (d • z) d := by
  rw [MobMeanProof.descendants_image]
  congr 1

theorem cell_ancestor {L j : ℕ} (hL : 0 < L) (φ : ℝ → ℝ) (z x : Site 0 0)
    (hx : x ∈ square ((L^j) • z) (L^j)) :
    ancestor (fun _ => ordinaryGrid φ L) 0 (Bg.centeredSite x) j = Bg.centeredSite z := by
  rw [← descendant_cell z] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  rw [proj_centered]
  exact SpinMeanProof.descendant_ancestor hL hy

private theorem projected_cell_sum {n l R d : ℕ} (z : Site 0 0)
    (q : Config (Site R R) n) :
    (∑ x ∈ spinDescendants d (Bg.centeredSite z) none,
      harmonic l (q ((Periods.square R R).proj x) : Amb n)) =
      ∑ x ∈ square (d • z) d, harmonic l (q (toTorus R x) : Amb n) := by
  rw [← descendant_cell z, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x _
    rfl
  · intro x hx y hy he
    rw [← proj_centered x, ← proj_centered y, he]

theorem harmonic_mean_read {n l j L : ℕ} [NeZero L]
    (t : ℕ) [NeZero t]
    (z : Site 0 0) (Z : ℝ) :
    let X := rectChain (towerSide L t j) (towerSide L t j)
    ∀ q : Config (X.Grp 0) n,
      spinMeanHarmonic l 0 (L^j) Z X (Bg.centeredSite z) none q =
        (((square ((L^j) • z) (L^j)).card : ℝ) * Z)⁻¹ •
          ∑ x ∈ square ((L^j) • z) (L^j),
            harmonic l (q (toTorus (towerSide L t j 0) x) : Amb n) := by
  intro X q
  unfold spinMeanHarmonic spinCellMean
  dsimp only
  rw [smul_smul, ← mul_inv, mul_comm Z,
    SpinMeanProof.descendants_card, ScreenPairScore.square_card (Or.inl rfl) (Or.inl rfl)]
  simp only [Option.isNone_none, ite_true]
  congr 1
  exact projected_cell_sum z q

/-- Jensen for bounded vector-valued terminal predictions and a microscopic test. -/
theorem forward_difference {n l j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {Ag : ℕ → ℝ} {β : ℝ}
    (hn : 2 ≤ n) (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (U : Config (X.Grp 0) n → Tensor n l)
    (F : Config (X.Grp j) n → Tensor n l) (hF : Continuous F)
    (α : ℝ) (h : MemLp (fun h : X.LocHistory j n => U (h 0) - α • F (h (Fin.last j)))
      8 (X.locHistoryLaw g b β j)) :
    eLpNorm (fun q => U q - α • WithLp.toLp 2
      (fun I => X.liftHat (J := j) g b (fun h => F (h (Fin.last j)) I) q))
      8 (X.locMarginal g b β 0) ≤
      eLpNorm (fun h : X.LocHistory j n => U (h 0) - α • F (h (Fin.last j)))
        8 (X.locHistoryLaw g b β j) := by
  obtain ⟨κ, hκ, he, hmap⟩ := Tools.liftFutureLaw_kernel (J := j) X g b Ag hn β hr
  let μ := X.locMarginal (n := n) g b β 0
  let : IsMarkovKernel κ := hκ
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ TorusChain.locMarginal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (LocHistoryProof.density_zero (n := n) X g b β (by omega)).2.2⟩
  let E (z : Config (X.Grp 0) n × (∀ k : Fin j, Config (X.Grp (k.val+1)) n)) :
      X.LocHistory j n := Fin.cases z.1 z.2
  have hE : Continuous E := by
    apply continuous_pi
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  let H (h : X.LocHistory j n) := U (h 0) - α • F (h (Fin.last j))
  have hpres : MeasurePreserving E (μ ⊗ₘ κ) (X.locHistoryLaw g b β j) :=
    ⟨hE.measurable, hmap⟩
  have hmem : MemLp (H ∘ E) 8 (μ ⊗ₘ κ) := h.comp_measurePreserving hpres
  have hjens := (Tools.compProd_jensen μ κ 8 (by norm_num) (H ∘ E)
    (by simpa using hmem)).2.2
  have heq (q : Config (X.Grp 0) n) :
      (∫ v, (H ∘ E) (q,v) ∂κ q) =
        U q - α • WithLp.toLp 2
          (fun I => X.liftHat (J := j) g b (fun h => F (h (Fin.last j)) I) q) := by
    let f v := F ((Fin.cases q v : X.LocHistory j n) (Fin.last j))
    have hf : Continuous f := hF.comp ((continuous_apply _).comp
      (hE.comp (continuous_const.prodMk continuous_id)))
    have hi : Integrable f (κ q) := hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    change (∫ v, U q - α • f v ∂κ q) = _
    have ha : Integrable (fun v => α • f v) (κ q) := hi.smul α
    have he' : (∫ v, U q - α • f v ∂κ q) =
        (∫ v, U q ∂κ q) - ∫ v, α • f v ∂κ q :=
      integral_sub (integrable_const (U q)) ha
    rw [he', integral_const, integral_smul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    congr 2
    apply PiLp.ext
    intro I
    have hI := (EuclideanSpace.proj (𝕜 := ℝ) I).integral_comp_comm hi
    change (∫ v, f v ∂κ q) I =
      X.liftHat (J := j) g b (fun h => F (h (Fin.last j)) I) q
    refine hI.symm.trans ?_
    rw [he q]
    rfl
  simp_rw [heq] at hjens
  have hh : eLpNorm (H ∘ E) 8 (μ ⊗ₘ κ) = eLpNorm H 8 (X.locHistoryLaw g b β j) :=
    eLpNorm_comp_measurePreserving h.aestronglyMeasurable hpres
  rw [ENNReal.ofReal_ofNat] at hjens
  exact hjens.trans_eq hh

/-- Moment of a normalized mean minus the conditional forward predictor,
using only the terminal moment and the pointwise amplitude estimate. -/
theorem mean_difference {n l j : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {Ag : ℕ → ℝ} {β Cm Cp M : ℝ} {G : ℕ → Lattice → Lattice → ℝ} {Kp : ℕ}
    (hn : 3 ≤ n) (hc : X.IsCompatible g j)
    (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (hB0 : B 0 = β) (hB : 1 ≤ B j) (hb : B j / 2 ≤ b j)
    (hCm : 0 ≤ Cm) (hCp : 0 ≤ Cp)
    (D : SpinPredictionData n l g b 0)
    (htest : SpinPredictionTests G B j Cp Kp D)
    (hmom : SpinPredictionMoments G B j β 8 M Cp X D)
    (U : Config (X.Grp 0) n → Tensor n l) (x : Lattice)
    (hmean : SpinLpLe (X.locHistoryLaw (n := n) g b β j) 8
      (fun h => U (h 0) - harmonic l (h (Fin.last j) ((X.per j).proj (ancestor g 0 x j))))
      (Cm * spinNoise (b j))) :
    eLpNorm (fun q => U q - pointPred X D β (B j) j x q)
      8 (X.locMarginal g b β 0) ≤ ENNReal.ofReal ((2*(Cm+Cp)+Cp^2)/(B j).sqrt) := by
  let μ := X.locHistoryLaw (n := n) g b β j
  let α := D.amplitude j x / spinAmplitude n l β (B j)
  let F := D.eval (X.per j) j x
  let E (q : Config (X.Grp j) n) := harmonic l (q ((X.per j).proj (ancestor g 0 x j)) : Amb n)
  have ht := htest j (by omega) x
  have hf : Continuous F := (SpinPredictionBounds.continuous_config ht.2.2.2.1).comp
    (continuous_pi fun k => continuous_apply ((X.per j).proj k.1))
  have hF (q : Config (X.Grp j) n) : ‖F q‖ ≤ Cp := ht.2.2.2.2.2.2.2 _ |>.1
  have hα : |α-1| ≤ Cp / B j := by
    simpa only [α, Nat.zero_add, hB0] using ht.2.2.2.2.2.1
  have hm : SpinLpLe (X.locMarginal g b β j) 8 (F-E) (Cp * spinNoise (b j)) := by
    have h := (hmom j (by omega) x).1
    rw [Nat.zero_add] at h
    exact h
  have hμ : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g Ag b β j X hc hr).1
  have hmap := Tools.history_level_measurePreserving (β := β) hn hc hr (Fin.last j)
  have hFpull := hm.pullback hmap
  let Fh (q : X.LocHistory j n) := F (q (Fin.last j))
  let Eh (q : X.LocHistory j n) := E (q (Fin.last j))
  have hh : SpinLpLe μ 8 (Fh-Eh) (Cp * spinNoise (b j)) := hFpull
  have hnorm : SpinLpLe μ 8 (fun q => (α-1) • Fh q) (Cp^2/B j) := by
    have hFc : Continuous Fh := hf.comp (continuous_apply (Fin.last j))
    have hs : StronglyMeasurable (fun q => (α-1) • Fh q) := by
      change StronglyMeasurable ((α-1) • Fh)
      exact hFc.stronglyMeasurable.const_smul _
    apply SpinLpLe.uniform hs
    intro q
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (Cp / B j) * Cp := mul_le_mul hα (hF _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum := (hmean.sub (by norm_num) hh (by unfold spinNoise; positivity)
    (by unfold spinNoise; positivity)).sub (by norm_num) hnorm
    (by unfold spinNoise; positivity) (by positivity)
  have heq : ((fun h : X.LocHistory j n => U (h 0) -
      harmonic l (h (Fin.last j) ((X.per j).proj (ancestor g 0 x j)))) -
      (Fh-Eh)) - (fun q => (α-1) • Fh q) =
      fun h => U (h 0) - α • F (h (Fin.last j)) := by
    funext h
    simp only [Pi.sub_apply, Fh, Eh, E, sub_smul, one_smul]
    abel
  rw [heq] at hsum
  have hmem : MemLp (fun h : X.LocHistory j n => U (h 0) - α • F (h (Fin.last j)))
      8 μ := by
    apply memLp_iff.mpr
    simpa only [ENNReal.coe_ofNat] using hsum.2.trans_lt ENNReal.ofReal_lt_top
  have h := forward_difference (by omega : 2 ≤ n) hr U F hf α hmem
  have hbpos : 0 < b j := by linarith
  have hBpos : 0 < B j := by linarith
  have hnse : spinNoise (b j) ≤ 2 / (B j).sqrt := by
    unfold spinNoise
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hbpos) (Real.sqrt_pos.mpr hBpos)]
    have h₁ := Real.sq_sqrt hbpos.le
    have h₂ := Real.sq_sqrt hBpos.le
    nlinarith [sq_nonneg (2 * (b j).sqrt - (B j).sqrt),
      Real.sqrt_nonneg (b j), Real.sqrt_nonneg (B j)]
  have hroot : (B j).sqrt ≤ B j := by
    nlinarith [Real.sq_sqrt hBpos.le, Real.sqrt_nonneg (B j)]
  refine h.trans (hsum.2.trans (ENNReal.ofReal_le_ofReal ?_))
  have h₁ := mul_le_mul_of_nonneg_left hnse hCm
  have h₂ := mul_le_mul_of_nonneg_left hnse hCp
  have h₃ := div_le_div_of_nonneg_left (sq_nonneg Cp) (Real.sqrt_pos.mpr hBpos) hroot
  rw [add_div, mul_add, add_div]
  convert add_le_add (add_le_add h₁ h₂) h₃ using 1
  ring

end SigmaModel.PointPredictAux
