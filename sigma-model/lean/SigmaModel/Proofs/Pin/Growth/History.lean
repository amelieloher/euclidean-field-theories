module

public import SigmaModel.Proofs.Pin.Growth.SquareMoments
public import SigmaModel.Proofs.Pin.Growth.FieldGrowth
public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Pin.Transport.Transport
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Applying the refined square comparison to the explicit recursion, L4674–L4682. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix NNReal

namespace SigmaModel.PinGrowthProof

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
  {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}
  {p : ℝ}

noncomputable def fields (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (i : ℕ) (x : X.Grp i) (q : X.LocHistory J n) :=
  liftAtSite (R.atLevel X k A i q).1 x

noncomputable def gradient (i : ℕ) : ℝ :=
  (pinSup (R.law X J) p (liftSpatialGrad (X.per i).step (fields R X k A i))).toReal

noncomputable def peak (i : ℕ) : ℝ :=
  (fieldPeak (μ := R.law X J) (p := p) (fields R X k A) k i).toReal

noncomputable def tensorGrad (i : ℕ) (ef : EdgeOf (X.Grp i) × EdgeOf (X.Grp i))
    (q : X.LocHistory J n) :=
  pinMixedGrad (X.per i) (R.atLevel X k A i q).2 ef.1 ef.2

noncomputable def clippedPred (i : ℕ) :=
  foldKernel (X.per i).lift (X.per (i+1)).proj
    (liftTruncatedPred (R.lift i).grid (R.lift i).covariance (Real.log (R.lift i).strength))

noncomputable def chord (rate : ℝ) (i : Fin J) (x : X.Grp i) (q : X.LocHistory J n) :=
  min (Real.log (R.lift i).strength)
    (X.liftChordWeight (R.lift i).grid (R.lift i).strength (R.lift i).nextStrength rate i x
      (q i.castSucc) (q i.succ))

/-- The moment and pointwise inputs to the second square comparison, on a fixed run. -/
structure HistoryInputs (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (p rate B M : ℝ) : Prop where
  rotMem : ∀ i ≤ k.val, ∀ x, MemLp (fields R X k A i x) (ENNReal.ofReal p) (R.law X J)
  tensorMem : ∀ i ≤ k.val, ∀ x y, MemLp (fun q => pinBlock (R.atLevel X k A i q).2 x y)
    (ENNReal.ofReal p) (R.law X J)
  alternating : ∀ i ≤ k.val, ∀ q, PinAlternating (R.atLevel X k A i q).2
  smooth : ∀ (i : Fin J), i.val < k.val → ∀ V,
    PinSmooth (X.pinConditionalAction (n := n) R.grid R.strength R.beta i V)
  major : ∀ (i : Fin J), i.val < k.val →
    PinTransportMajorized (R.lift i) R.order X i R.transport rate B
  chordNonneg : ∀ (i : Fin J), i.val < k.val → ∀ x q,
    0 ≤ chord (R := R) (X := X) rate i x q
  strength : ∀ i < k.val, (R.lift i).strength = R.strength i ∧ 1 ≤ R.strength i
  lag : ∀ (i : Fin J), i.val < k.val → ∀ x r, 1 ≤ r → r ≤ 2 → ∀ y,
    let z := fun q => chord (R := R) (X := X) rate i x q ^ (r : ℕ) •
      fields R X k A (i.val+1) y q
    MemLp z (ENNReal.ofReal p) (R.law X J) ∧ eLpNorm z (ENNReal.ofReal p) (R.law X J) ≤
      ENNReal.ofReal (M * peak (R := R) (X := X) (k := k) (A := A) (p := p) (i.val+1))
  mixed : ∀ i < k.val, pinSup (R.law X J) p (tensorGrad (R := R) (X := X)
      (k := k) (A := A) (i+1)) ≤ ENNReal.ofReal (M * spinNoise (R.strength i)^2 *
        peak (R := R) (X := X) (k := k) (A := A) (p := p) (i+1))
  row : ∀ i < k.val, ∀ x, ∑ y, |X.liftPred R.grid Cfree i 1 x y| ≤ B
  tail : ∀ i < k.val, ∀ x, ∑ y, |clippedPred (R := R) (X := X) i x y -
      X.liftPred R.grid Cfree i 1 x y| ≤ spinNoise (R.strength i)^2

variable {Cfree : ℕ → Lattice → Lattice → ℝ} {rate B M : ℝ}
  (H : HistoryInputs R X k A Cfree p rate B M)

include H

theorem HistoryInputs.gradMem {i : ℕ} (hi : i ≤ k.val) (e : EdgeOf (X.Grp i)) :
    MemLp (liftSpatialGrad (X.per i).step (fields R X k A i) e)
      (ENNReal.ofReal p) (R.law X J) :=
  (H.rotMem i hi _).sub (H.rotMem i hi _)

theorem HistoryInputs.mixedMem {i : ℕ} (hi : i ≤ k.val)
    (ef : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) :
    MemLp (tensorGrad (R := R) (X := X) (k := k) (A := A) i ef)
      (ENNReal.ofReal p) (R.law X J) := by
  exact (((H.tensorMem i hi _ _).sub (H.tensorMem i hi _ _)).sub
    (H.tensorMem i hi _ _)).add (H.tensorMem i hi _ _)

/-- Refined error moments on a single history step. -/
theorem history_square (hp : 2 ≤ p) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (i : Fin J) (hi : i.val < k.val) :
    let K₁ := B*M+1+2*B*M
    let K₂ := 2*B*M*(2*(B+K₁)+2*B*M)+B*M^2+1+B
    let f := fields R X k A
    let g := spinNoise (R.strength i)
    let H₀ := peak (R := R) (X := X) (k := k) (A := A) (p := p) (i.val+1)
    let D₀ := gradient (R := R) (X := X) (k := k) (A := A) (p := p) (i.val+1)
    pinSup (R.law X J) p (fun x q => f i x q -
      ∑ y, X.liftPred R.grid Cfree i 1 x y • f (i.val+1) y q) ≤
      ENNReal.ofReal (K₁*g*H₀) ∧
    pinSup (R.law X J) (p/2) (fun x q => ‖f i x q‖^2 -
      ∑ y, X.liftPred R.grid Cfree i 1 x y * ‖f (i.val+1) y q‖^2) ≤
      ENNReal.ofReal (K₂*(D₀^2+g^2*H₀^2)) := by
  classical
  intro K₁ K₂ f g H₀ D₀
  obtain ⟨W,W₁,W₂,hw,hw₁,hw₂,hm⟩ := H.major i hi
  have hHi : ENNReal.ofReal H₀ = fieldPeak (μ := R.law X J) (p := p) f k (i.val+1) :=
    ENNReal.ofReal_toReal (fieldPeak_ne_top f k H.rotMem _)
  have hDi : ENNReal.ofReal D₀ = pinSup (R.law X J) p
      (liftSpatialGrad (X.per (i.val+1)).step (f (i.val+1))) :=
    ENNReal.ofReal_toReal (sup_ne_top (H.gradMem (by omega)))
  have hg0 : 0 ≤ g := (SpinPredictionBounds.noise_pos (by linarith [(H.strength i hi).2])).le
  have hg1 : g ≤ 1 := by
    dsimp [g, spinNoise]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (H.strength i hi).2)
  have hsite (x : X.Grp i) :=
    transport_row_comparison (μ := R.law X J) hp (f i x)
      (fun q => liftAtSite ((R.lift i).pinTransport R.transport X i
        (q i.castSucc) (q i.succ) (R.atLevel X k A (i.val+1) q).1) x)
      (f (i.val+1)) (liftSpatialGrad (X.per (i.val+1)).step (f (i.val+1)))
      (tensorGrad (R := R) (X := X) (k := k) (A := A) (i.val+1))
      (chord (R := R) (X := X) rate i x)
      (clippedPred (R := R) (X := X) i x) (X.liftPred R.grid Cfree i 1 x)
      (fun y => (W x y : ℝ)) (fun e => (W₁ x e : ℝ)) (fun ef => (W₂ x ef.1 ef.2 : ℝ))
      g B M H₀ D₀ hg0 hg1 hB hM ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (H.chordNonneg i hi x) (fun _ => NNReal.coe_nonneg _) (fun _ => NNReal.coe_nonneg _)
      (fun _ => NNReal.coe_nonneg _) ⟨hw x, hw₁ x, by simpa [Fintype.sum_prod_type] using hw₂ x⟩
      (H.row i hi x) (H.tail i hi x) (H.rotMem i hi.le x).aestronglyMeasurable
      (fun y => (H.rotMem _ (by omega) y).aestronglyMeasurable)
      (fun y => (H.gradMem (by omega) y).aestronglyMeasurable)
      (fun ef => (H.mixedMem (by omega) ef).aestronglyMeasurable)
      (fun r hr hr' y => ⟨(H.lag i hi x r hr hr' y).1.aestronglyMeasurable,
        (H.lag i hi x r hr hr' y).2⟩)
      (fun y => by rw [hHi]; exact (lp_le_sup _ y).trans (field_le_peak f k le_rfl (by omega)))
      (fun e => by rw [hDi]; exact lp_le_sup _ e)
      (fun ef => (lp_le_sup _ ef).trans (H.mixed i hi))
  have hpt (x : X.Grp i) (q : X.LocHistory J n) := hm
    (q i.castSucc) (q i.succ) (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
    (R.atLevel X k A (i.val+1) q) (H.smooth i hi _) (H.alternating _ (by omega) q) x
  have hrun (x : X.Grp i) := hsite x (fun q => by
    have ht := hpt x q
    dsimp only at ht
    rw [← PinRun.atLevel_step X R k A i hi q, (H.strength i hi).1] at ht
    simpa only [f, g, clippedPred, fields, chord, tensorGrad, liftSpatialGrad,
      Fintype.sum_prod_type, (H.strength i hi).1] using ht)
  exact ⟨Finset.sup_le (fun x _ => (hrun x).1), Finset.sup_le (fun x _ => (hrun x).2)⟩

end SigmaModel.PinGrowthProof
