module

public import SigmaModel.Proofs.Pin.Growth.Inputs

/-! Assembly of the local growth inputs on one regular prefix, L4674–L4682. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix NNReal

namespace SigmaModel.PinGrowthProof

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
  {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}
  {p : ℝ} {Cfree : ℕ → Lattice → Lattice → ℝ} {rate B M S : ℝ}

/-- Geometrical and scalar estimates independent of the starting field. -/
structure RunGeometry (R : PinRun n L) (X : TorusChain) (J m : ℕ)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (bB : ℕ → ℝ) (rate B S : ℝ) : Prop where
  reg : ∃ Ag : ℕ → ℝ, ∀ j < J, (R.grid j).IsRegular Ag ∧ 0 < R.strength j
  scale : ∀ j ≤ m, 1 ≤ R.strength j
  matchStrength : ∀ j < m, (R.lift j).strength = R.strength j
  next : ∀ j < m, R.strength j/2 ≤ R.strength (j+1)
  major : ∀ j < m, PinTransportMajorized (R.lift j) R.order X j R.transport rate B
  patch : ∀ j < m, PinPatchCoefficients (R.lift j) R.order X j
  rows : ∀ i d, i+d ≤ m → ∀ x, ∑ y, |X.liftPred R.grid Cfree i d x y| ≤ B
  gradRows : ∀ i < m, ∃ P : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+1))) ℝ,
    X.liftGradPred R.grid Cfree i 1 = P * Matrix.of (gradKer (X.per (i+1)).step) ∧
      ∀ e, ∑ y, |P e y| ≤ 1/2
  tail : ∀ i < m, ∀ x, ∑ y, |clippedPred (R := R) (X := X) i x y -
      X.liftPred R.grid Cfree i 1 x y| ≤ spinNoise (R.strength i)^2
  ratio : ∀ i j, i ≤ j → j ≤ m → 1 ≤ bB i / bB j
  bRatio : ∀ i ≤ m, bB i ≤ 2 * R.strength i
  budget : ∀ i j, i ≤ j → j ≤ m → ∑ l ∈ Finset.Ico i j, spinNoise (R.strength l)^2 ≤
    S*(1+Real.log (bB i / bB j))

/-- The mixed moment input is stated in terms of the actual outgoing fields. -/
structure RawMoments (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (bB : ℕ → ℝ) (p rate Cmix Clag : ℝ) : Prop where
  rot : ∀ i ≤ k.val, ∀ x, MemLp (fields R X k A i x) (ENNReal.ofReal p) (R.law X J)
  mix : ∀ (i : Fin J), i.val < k.val →
    let μ := R.law X J
    let H := fieldPeak (μ := μ) (p := p) (fields R X k A) k (i.val+1)
    (∀ x y, MemLp (fun q => pinBlock (R.atLevel X k A i q).2 x y) (ENNReal.ofReal p) μ) ∧
    ENNReal.ofReal (R.strength i) *
      (pinSup μ p (tensorGrad (R := R) (X := X) (k := k) (A := A) i) +
        pinSup μ p (fun (z : X.Grp i × X.Grp i) q => pinBlock (R.tensor X k A i q) z.1 z.2)) ≤
      ENNReal.ofReal Cmix * H ∧
    pinSup μ p (fun (z : X.Grp i × X.Grp i) q =>
      pinBlock (R.atLevel X k A i q).2 z.1 z.2) ≤
      ENNReal.ofReal (Cmix*(1+Real.log (bB i / bB k))) * H
  lag : ∀ (i : Fin J), i.val < k.val → ∀ x y (r : ℕ), 1 ≤ r → r ≤ 2 →
    let z := fun q => chord (R := R) (X := X) rate i x q ^ r •
      fields R X k A (i.val+1) y q
    MemLp z (ENNReal.ofReal p) (R.law X J) ∧
      eLpNorm z (ENNReal.ofReal p) (R.law X J) ≤ ENNReal.ofReal Clag *
        fieldPeak (μ := R.law X J) (p := p) (fields R X k A) k (i.val+1)

theorem to_growth_inputs {bB : ℕ → ℝ} {m : ℕ} {Cm Cl : ℝ}
    (G : RunGeometry R X J m Cfree bB rate B S)
    (U : RawMoments R X k A bB p rate Cm Cl) (hn : 3 ≤ n) (hk : k.val ≤ m)
    (hCm : 0 ≤ Cm) (hM : 2*Cm ≤ M) (hCl : Cl ≤ M) :
    GrowthInputs R X k A Cfree bB p rate B M S := by
  let μ := R.law X J
  let f := fields R X k A
  have hPeak (i : ℕ) : fieldPeak (μ := μ) (p := p) f k i ≠ ⊤ :=
    fieldPeak_ne_top f k U.rot i
  have hCmM : Cm ≤ M := by linarith
  have hMn : 0 ≤ M := hCm.trans hCmM
  have hTmem (i : ℕ) (hi : i ≤ k.val) (x y : X.Grp i) :
      MemLp (fun q => pinBlock (R.atLevel X k A i q).2 x y) (ENNReal.ofReal p) μ := by
    rcases eq_or_lt_of_le hi with rfl | hi'
    · simp only [PinRun.atLevel_top, pinBlock, Matrix.zero_apply]
      have he : (WithLp.toLp 2 (fun _ : Bg.RotPlane n × Bg.RotPlane n => (0:ℝ))) =
          (0 : EuclideanSpace ℝ (Bg.RotPlane n × Bg.RotPlane n)) := rfl
      rw [he]
      simp
    · exact (U.mix ⟨i,by omega⟩ hi').1 x y
  have hMixed (i : ℕ) (hi : i < k.val) : pinSup μ p
      (tensorGrad (R := R) (X := X) (k := k) (A := A) (i+1)) ≤
        ENNReal.ofReal (M*spinNoise (R.strength i)^2*
          peak (R := R) (X := X) (k := k) (A := A) (p := p) (i+1)) := by
    by_cases h : i+1 = k.val
    · rw [h, terminal_mixed]
      simp [pinSup]
    · let j : Fin J := ⟨i+1, by omega⟩
      have hj : j.val < k.val := by dsimp [j]; omega
      have hraw := (U.mix j hj).2.1
      have hle : ENNReal.ofReal (R.strength (i+1)) *
          pinSup μ p (tensorGrad (R := R) (X := X) (k := k) (A := A) (i+1)) ≤
            ENNReal.ofReal Cm * fieldPeak (μ := μ) (p := p) f k (i+2) :=
        le_trans (mul_le_mul_right (le_add_right le_rfl) _) hraw
      have hmono : fieldPeak (μ := μ) (p := p) f k (i+2) ≤ fieldPeak
          (μ := μ) (p := p) f k (i+1) := by
        unfold fieldPeak
        exact max_le_max le_rfl (Finset.sup_mono (Finset.Icc_subset_Icc_left (by omega)))
      exact next_mixed_bound (by linarith [G.scale i (hi.le.trans hk)])
        (by linarith [G.scale (i+1) (by omega)]) (G.next i (hi.trans_le hk))
        hCm hM hmono (hPeak _) hle
  refine ⟨⟨U.rot,hTmem,recursion_alternates (R := R) (X := X) (k := k) (A := A)
    (fun i hi => G.patch i (hi.trans_le hk)),
    ?_,fun i hi => G.major i (hi.trans_le hk),?_,fun i hi =>
      ⟨G.matchStrength i (hi.trans_le hk), G.scale i (hi.le.trans hk)⟩,
    ?_,hMixed,fun i hi => G.rows i 1 (by omega),fun i hi => G.tail i (hi.trans_le hk)⟩,
    fun i d hi => G.rows i d (hi.trans hk),fun i hi => G.gradRows i (hi.trans_le hk),
    fun i hi => G.ratio i k hi hk,fun i hi => G.bRatio i (hi.le.trans hk),
    fun i hi => G.budget i k hi hk,?_⟩
  · obtain ⟨Ag,hr⟩ := G.reg
    exact fun i _ => conditional_smooth (R := R) X hn hr i
  · intro i hi x q
    have hb : 1 ≤ (R.lift i).strength := by
      rw [G.matchStrength i (hi.trans_le hk)]
      exact G.scale i (hi.le.trans hk)
    unfold chord
    apply le_min (Real.log_nonneg hb)
    unfold TorusChain.liftChordWeight TorusChain.liftFineChord TorusChain.liftParentChord
    positivity
  · intro i hi x r hr hr' y
    obtain ⟨hm,hl⟩ := U.lag i hi x y r hr hr'
    refine ⟨hm, hl.trans ?_⟩
    rw [← ENNReal.ofReal_toReal (hPeak (i.val+1)), ENNReal.ofReal_mul hMn]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCl) _
  · intro i hi
    obtain ⟨_, hU, hT⟩ := U.mix i hi
    refine ⟨?_, ?_⟩
    · exact (le_trans (mul_le_mul_right (le_add_left le_rfl) _) hU).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCmM) _)
    · exact hT.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCmM (by
          have := Real.log_nonneg (G.ratio i k hi.le hk)
          linarith))) _)

end SigmaModel.PinGrowthProof
