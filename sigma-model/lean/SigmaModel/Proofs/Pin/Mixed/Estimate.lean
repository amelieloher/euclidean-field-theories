module

public import SigmaModel.Proofs.Pin.Mixed.Numerical

/-! Assemble the blockwise mixed moments on one history, L4643–L4652. -/

public section

namespace SigmaModel.PinMixed

open MeasureTheory Bg
open scoped ENNReal

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}
variable {μ : Measure (X.LocHistory J n)} {p : ℝ}

/-- Quantitative one-step inputs, with all structural constants fixed on the prefix. -/
structure BoundInputs (X : TorusChain) (R : PinRun n L) (k : Fin (J+1))
    (φ : ℝ → ℝ) (ρ H₀ K : ℝ) : Prop where
  regular : StepInputs X R k
  compatible : X.IsCompatible (fun _ => ordinaryGrid φ L) k.val
  grid : ∀ i < k.val, (R.lift i).grid = ordinaryGrid φ L
  strength : ∀ i < k.val, (R.lift i).strength = R.strength i
  localMajor : ∀ i < k.val, PinLocalMajorized (R.lift i) R.order X i K
  gradient : ∀ i < k.val, LiftStepMajorized X (R.lift i).grid i ((R.lift i).kernel X i) ρ H₀
  positive : ∀ i ≤ k.val, 1 ≤ R.strength i
  ratio : ∀ i < k.val, R.strength i / R.strength (i+1) *
    (ρ^2+4*K/R.strength i) ≤ (1+ρ^2)/2

theorem estimates [IsFiniteMeasure μ] {S : Set (X.Grp k)} (hA : PinStart X k S A)
    {φ : ℝ → ℝ} {ρ H₀ K V Cp : ℝ} (hL : 0 < L) (hp : 1 ≤ p)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH₀ : 0 ≤ H₀) (hK : 0 ≤ K)
    (h : BoundInputs X R k φ ρ H₀ K) (B : ℕ → ℝ)
    (hlog : ∀ i < k.val, 0 ≤ Real.log (B i / B k))
    (hrecip : ∀ i < k.val, (∑ l ∈ Finset.Ico i k.val, (R.strength l)⁻¹) ≤
      V*(1+Real.log (B i / B k)))
    (hCp : K+(1+K)*(8*K/(1-ρ^2)) ≤ Cp)
    (hCp' : (Fintype.card (RotPlane n × RotPlane n) : ℝ) *
      ((Fintype.card (RotPlane n) + 1) * (1+2*H₀/(1-ρ)))^2 *
        (K+(1+K)*(8*K/(1-ρ^2))) * V ≤ Cp) :
    ∀ (i : Fin J), i.val < k.val →
      let H := max 1 ((Finset.Icc (i.val + 1) k.val).sup fun l =>
        pinSup μ p (fun x q => liftAtSite (R.atLevel X k A l q).1 x))
      (∀ x y, MemLp (fun q => pinBlock (R.atLevel X k A i q).2 x y) (ENNReal.ofReal p) μ) ∧
      ENNReal.ofReal (R.strength i) *
        (pinSup μ p (fun (e : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) q =>
            pinMixedGrad (X.per i) (R.atLevel X k A i q).2 e.1 e.2) +
          pinSup μ p (fun (z : X.Grp i × X.Grp i) q => pinBlock (R.tensor X k A i q) z.1 z.2)) ≤
        ENNReal.ofReal Cp * H ∧
      pinSup μ p (fun (z : X.Grp i × X.Grp i) q => pinBlock (R.atLevel X k A i q).2 z.1 z.2) ≤
        ENNReal.ofReal (Cp * (1 + Real.log (B i / B k))) * H := by
  let C := K+(1+K)*(8*K/(1-ρ^2))
  let r : ℝ := (Fintype.card (RotPlane n) + 1) * (1+2*H₀/(1-ρ))
  have hρ₂ : ρ^2 < 1 := by nlinarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hb (i : ℕ) (hi : i ≤ k.val) : 0 < R.strength i := zero_lt_one.trans_le (h.positive i hi)
  have hm : MomentInputs X R k A μ p := moment_inputs h.regular hA
  have hAlt := recursion_regular h.regular hA
  have hCbound (i : ℕ) (hi : i < k.val) :=
    created_bound hm hp hK (hAlt (i+1) (by omega)).2 hi (hb i hi.le)
      (h.strength i hi) (h.localMajor i hi)
  have hGbound (i : ℕ) (hi : i < k.val) :=
    grad_bound hm hp hρ hi (h.gradient i hi)
  have hmix := mixed_bound hm hρ hρ' hK h.positive h.ratio hCbound hGbound
  have hrows (i l : ℕ) (hil : i ≤ l) (hl : l ≤ k.val) :=
    product_rows (R := R) hL hρ hρ' hH₀ h.compatible
      (fun j hj => by rw [← h.grid j hj]; exact h.gradient j hj) i l hil hl
  intro i hi
  dsimp only
  refine ⟨hm.total i hi.le, ?_, ?_⟩
  · have hG := ofReal_supReal (fun (ef : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) =>
      hm.grad i hi.le ef.1 ef.2)
    have hT := ofReal_supReal (fun (xy : X.Grp i × X.Grp i) => hm.created i hi xy.1 xy.2)
    have he : (fun (xy : X.Grp i × X.Grp i) q => pinBlock (R.tensor X k A i q) xy.1 xy.2) =
        fun xy q => pinBlock (newTensor (R := R) (k := k) (A := A) i q) xy.1 xy.2 := by
      funext xy q
      unfold newTensor
      rw [dite_eq_left i.isLt]
    rw [he, ← hG, ← hT, ← ENNReal.ofReal_add (supReal_nonneg _) (supReal_nonneg _),
      ← ENNReal.ofReal_mul (hb i hi.le).le,
      ← ENNReal.ofReal_toReal (later_ne_top hm (i.val+1)),
      ← ENNReal.ofReal_mul (hC.trans hCp)]
    apply ENNReal.ofReal_le_ofReal
    exact (hmix i hi).trans (mul_le_mul_of_nonneg_right hCp (later_nonneg _))
  · have htotal := total_bound hm h.regular hp hr hi
      (fun l hl => hrows i l (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2.le)
    have hsum := summed_bound hm hC hb hmix htotal (hrecip i hi)
    have ht := ofReal_supReal (fun (xy : X.Grp i × X.Grp i) => hm.total i hi.le xy.1 xy.2)
    rw [← ht, ← ENNReal.ofReal_toReal (later_ne_top hm (i.val+1)),
      ← ENNReal.ofReal_mul (mul_nonneg (hC.trans hCp) (by linarith [hlog i hi]))]
    apply ENNReal.ofReal_le_ofReal
    exact hsum.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCp' (by linarith [hlog i hi])) (later_nonneg _))

end SigmaModel.PinMixed
