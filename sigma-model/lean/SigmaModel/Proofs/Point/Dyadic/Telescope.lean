module

public import SigmaModel.Proofs.Point.Dyadic.Group
public import SigmaModel.Proofs.Point.Dyadic.History
public import SigmaModel.Proofs.Cost.LabelOne.Hat
public import SigmaModel.Defs.Point.Prediction

/-! The weighted prediction telescope and its forward average, L7631–L7634. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.PointDyadic

noncomputable section

variable {n l J j : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ}

/-- A scalar coordinate of a test at a level of a fixed history. -/
def historyValue (D : SpinPredictionData n l g b 0) (m : ℕ) (x : Lattice)
    (a : Fin l → Fin n) (h : X.LocHistory J n) : ℝ :=
  if hm : m ≤ J then D.eval (X.per m) m x (h ⟨m, by omega⟩) a else 0

theorem historyValue_continuous (D : SpinPredictionData n l g b 0)
    (m : ℕ) (x : Lattice) (a : Fin l → Fin n) (hc : SpinCOne (D.test m x)) :
    Continuous (historyValue (X := X) (J := J) D m x a) := by
  unfold historyValue
  split
  · exact (PiLp.continuous_apply 2 _ a).comp
      ((SpinPredictionBounds.continuous_config hc).comp
        ((continuous_pi fun _ => continuous_apply _).comp (continuous_apply _)))
  · exact continuous_const

theorem amplitude_telescope (D : SpinPredictionData n l g b 0) (x : Lattice)
    (v : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range j, D.amplitude i x * (v i - D.factor i x*v (i+1))) =
      v 0 - D.amplitude j x * v j := by
  have h (i : ℕ) : D.amplitude i x * (v i - D.factor i x*v (i+1)) =
      D.amplitude i x * v i - D.amplitude (i+1) x * v (i+1) := by
    rw [SpinPredictionData.amplitude, SpinPredictionData.amplitude, Finset.prod_range_succ]
    ring
  simp_rw [h]
  rw [Finset.sum_range_sub']
  simp [SpinPredictionData.amplitude]

theorem history_telescope (D : SpinPredictionData n l g b 0)
    (x : Lattice) (a : Fin l → Fin n) (hj : j ≤ J) (h : X.LocHistory J n)
    (S : ℝ) :
    (∑ i : Fin j, (D.amplitude i x/S) * difference (X := X) D i x a
      (h ⟨i, by omega⟩, h ⟨i+1, by omega⟩)) =
      S⁻¹ * historyValue D 0 x a h - D.amplitude j x/S * historyValue D j x a h := by
  let v := fun m => historyValue D m x a h
  have he (i : Fin j) : difference (X := X) D i x a
      (h ⟨i, by omega⟩, h ⟨i+1, by omega⟩) = v i - D.factor i x*v (i+1) := by
    simp only [difference, v, historyValue, dite_eq_left (show (i:ℕ) ≤ J by omega),
      dite_eq_left (show (i:ℕ)+1 ≤ J by omega), PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [he]
  have hh : (∑ i : Fin j, D.amplitude i x / S * (v i - D.factor i x * v (i+1))) =
      S⁻¹ * ∑ i : Fin j, D.amplitude i x * (v i - D.factor i x * v (i+1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hh, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    D.amplitude i x * (v i - D.factor i x * v (i+1))), amplitude_telescope]
  change _ = S⁻¹ * v 0 - D.amplitude j x/S*v j
  ring

theorem initial_value {G : ℕ → Lattice → Lattice → ℝ} {B : ℕ → ℝ} {A : ℝ} {d : ℕ}
    (D : SpinPredictionData n l g b 0) (ht : SpinPredictionTests G B j A d D)
    (x : Lattice) (a : Fin l → Fin n) (h : X.LocHistory J n) :
    historyValue D 0 x a h = harmonic l (h 0 ((X.per 0).proj x) : Amb n) a := by
  let S := spinPredWindow g b 0 0 x
  have hx : x ∈ S := spinWindow_centre x _
  have htest := (ht 0 (Nat.zero_le _) x).2.2.1 rfl
    (spinRestrict (X.per 0) S (h 0)) ⟨x,hx⟩ rfl
  simpa [historyValue, SpinPredictionData.eval, spinRestrict, S] using
    congrArg (fun z : Tensor n l => z a) htest

/-- Averaging a finite sum of integrable functions commutes with the sum. -/
theorem hat_sum {I : Type} [Fintype I] {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 2 ≤ n) (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (F : I → X.LocHistory J n → ℝ)
    (hF : ∀ i, Integrable (F i) (X.locHistoryLaw g b β J)) :
    X.liftHat g b (fun h => ∑ i, F i h) =ᵐ[X.locMarginal g b β 0]
      fun q => ∑ i, X.liftHat g b (F i) q := by
  filter_upwards [CostLabelOne.liftHat_sum_mul g b Ag β hn hr F (fun _ _ => 1) hF]
    with q hq
  simpa only [mul_one] using hq

/-- Averaging a terminal value through the longer comparison history gives
the coordinate used by the literal point prediction. -/
theorem terminal_average {β B : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n)
    (hc : X.IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (hj : j ≤ J) (D : SpinPredictionData n l g b 0)
    (x : Lattice) (hx : SpinCOne (D.test j x)) (a : Fin l → Fin n) :
    (fun q => D.amplitude j x / spinAmplitude n l β B *
      X.liftHat g b (historyValue (J := J) D j x a) q) =ᵐ[X.locMarginal g b β 0]
        fun q => pointPred X D β B j x q a := by
  let f := historyValue (X := X) (J := j) D j x a
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β j) :=
    (LocHistoryMarginals.proof n hn g Ag b β j X (fun k hk => hc k (by omega))
      (fun k hk => hr k (by omega))).1
  have hf : Integrable f (X.locHistoryLaw g b β j) :=
    (historyValue_continuous D j x a hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := liftHat_prefix hn hc hr hj f hf
  filter_upwards [h] with q hq
  have he : (fun h : X.LocHistory J n => f (fun k => h (Fin.castLE (by omega) k))) =
      historyValue (J := J) D j x a := by
    funext h
    simp [f, historyValue, hj]
  rw [he] at hq
  change D.amplitude j x / spinAmplitude n l β B *
    X.liftHat g b (historyValue (J := J) D j x a) q = _
  rw [hq]
  have hf' : f = fun h => D.eval (X.per j) j x (h ⟨j, Nat.lt_succ_self j⟩) a := by
    funext h
    unfold f historyValue
    rw [dite_eq_left le_rfl]
  rw [hf']
  rfl

/-- A forward-averaged sum of the grouped defect components is the difference of
the normalized microscopic harmonic and the local point prediction. -/
theorem averaged_telescope {I : Type} [Fintype I] {β B₀ : ℝ} {Ag : ℕ → ℝ}
    {G : ℕ → Lattice → Lattice → ℝ} {B : ℕ → ℝ} {A : ℝ} {d : ℕ}
    (hn : 3 ≤ n) (hc : X.IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (hj : j ≤ J) (D : SpinPredictionData n l g b 0)
    (ht : SpinPredictionTests G B j A d D)
    (x : I → Lattice) (c : I → ℝ) (a : Fin l → Fin n)
    (F : Fin j × Bool → X.LocHistory J n → ℝ)
    (hF : ∀ k, Integrable (F k) (X.locHistoryLaw g b β J))
    (he : ∀ (i : Fin j) (h : X.LocHistory J n), F (i,false) h + F (i,true) h =
      ∑ z, (c z * (D.amplitude i (x z) / spinAmplitude n l β B₀)) *
        difference (X := X) D i (x z) a (h ⟨i, by omega⟩, h ⟨i+1, by omega⟩)) :
    ∀ᵐ q ∂X.locMarginal g b β 0,
      (∑ z, c z * ((spinAmplitude n l β B₀)⁻¹ *
        harmonic l (q ((X.per 0).proj (x z)) : Amb n) a - pointPred X D β B₀ j (x z) q a)) =
          ∑ k, X.liftHat g b (F k) q := by
  classical
  let S := spinAmplitude n l β B₀
  let V (z : I) (h : X.LocHistory J n) :=
    c z * (S⁻¹ * historyValue D 0 (x z) a h -
      D.amplitude j (x z)/S * historyValue D j (x z) a h)
  have hc0 (z : I) : SpinCOne (D.test 0 (x z)) := (ht 0 (Nat.zero_le _) _).2.2.2.1
  have hcj (z : I) : SpinCOne (D.test j (x z)) := (ht j (by omega) _).2.2.2.1
  have hV (z : I) : Integrable (V z) (X.locHistoryLaw g b β J) := by
    let : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β J) :=
      (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
    have h0 := historyValue_continuous (X := X) (J := J) D 0 (x z) a (hc0 z)
    have hj' := historyValue_continuous (X := X) (J := J) D j (x z) a (hcj z)
    have hcont : Continuous (V z) := by unfold V; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVeq : (fun h => ∑ k, F k h) = fun h => ∑ z, V z h := by
    funext h
    rw [Fintype.sum_prod_type]
    have hB : ∀ i : Fin j, (∑ k : Bool, F (i,k) h) = F (i,false) h + F (i,true) h := by
      intro i
      simp [add_comm]
    simp_rw [hB, he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have htel := history_telescope D (x z) a hj h S
    rw [show V z h = c z * (S⁻¹ * historyValue D 0 (x z) a h -
      D.amplitude j (x z)/S * historyValue D j (x z) a h) from rfl, ← htel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum := hat_sum (n := n) (X := X) (g := g) (b := b) (β := β) (by omega) hr F hF
  rw [hVeq] at hsum
  have hsumV := hat_sum (n := n) (X := X) (g := g) (b := b) (β := β) (by omega) hr V hV
  have hval (z : I) : ∀ᵐ q ∂X.locMarginal g b β 0,
      X.liftHat g b (V z) q = c z * (S⁻¹ *
        harmonic l (q ((X.per 0).proj (x z)) : Amb n) a - pointPred X D β B₀ j (x z) q a) := by
    let t := historyValue (X := X) (J := J) D j (x z) a
    let : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β J) :=
      (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
    have htL : Integrable t (X.locHistoryLaw g b β J) :=
      (historyValue_continuous D j (x z) a (hcj z)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have htSec := (Tools.liftHat_integrable X g b Ag (by omega : 2 ≤ n) β hr t htL).1
    have hterm := terminal_average (β := β) (B := B₀) hn hc hr hj D (x z) (hcj z) a
    filter_upwards [htSec, hterm] with q hq htq
    let : IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q) :=
      Tools.liftFutureLaw_probability X g b Ag (by omega : 2 ≤ n) hr q
    have h0 (V : ∀ k : Fin J, Config (X.Grp (k.val+1)) n) :
        historyValue D 0 (x z) a (Fin.cases q V) =
          harmonic l (q ((X.per 0).proj (x z)) : Amb n) a :=
      initial_value D ht _ _ _
    unfold TorusChain.liftHat
    simp only [V, h0]
    rw [integral_const_mul, integral_sub (integrable_const _) (hq.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    change c z * (_ - D.amplitude j (x z)/S * X.liftHat g b t q) = _
    rw [show D.amplitude j (x z)/S * X.liftHat g b t q =
      pointPred X D β B₀ j (x z) q a from htq]
  filter_upwards [hsum, hsumV, ae_all_iff.2 hval] with q hq hq' hz
  rw [← hq, hq']
  exact Finset.sum_congr rfl fun z _ => (hz z).symm

end

end SigmaModel.PointDyadic
