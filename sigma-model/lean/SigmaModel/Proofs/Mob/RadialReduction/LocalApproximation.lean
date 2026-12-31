module

public import SigmaModel.Proofs.Mob.RadialReduction.PrefixAdmission
public import SigmaModel.Proofs.Mob.RadialReduction.MeanControl
public import SigmaModel.Proofs.Mob.RadialReduction.PeriodContext

/-! L5188–L5191. Lift the two estimates from the reference prefix to an arbitrary final period. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- The radial polynomial estimate needs only the two moment estimates on the
truncated rectangle at depth i. -/
theorem local_approximation_of_prefix {n L i l j r : ℕ} [NeZero L] (hn : 3 ≤ n)
    (hli : l ≤ i) (hij : i ≤ j) {φ : ℝ → ℝ} {g : ℕ → StepGrid}
    (hg : g = fun _ => ordinaryGrid φ L) (b B : ℕ → ℝ) (β : ℝ)
    (s : StepScales n) (A Pper : ℝ) (Ag : ℕ → ℝ)
    (p p' : ℝ≥0) (Z Zl A' δ η E : ℝ) (hZ : 0 < Z) (hZl : 0 < Zl) (hA' : 0 ≤ A')
    (hη : 0 ≤ η) (hratio : Zl/Z ≤ 2)
    (a : Fin (r+1) → ℝ) (Ψ : Amb n → Amb n) (T : SpinPredictionData n 1 g b 0)
    (hT : ∀ x, SpinCOne (T.test l x))
    (hbound : ∀ x (q : Config (spinPredWindow g b 0 l x) n),
      ‖T.test l x (Bg.ambientConfig q)‖ ≤ A')
    (hweight : ∀ x, 0 ≤ T.amplitude l x/Z ∧ T.amplitude l x/Z ≤ 4)
    (hlen : ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t i) (towerSide L w i)
      X.IsAdmitted g s A i →
      MobRectWindow L s.N i (towerSide L t i 0) (towerSide L w i 0) (B i) Pper →
      ∀ y : Lattice, eLpNorm (fun q : X.LocHistory i n =>
        ‖spinMeanVector 0 (L^i) Z X y none (q 0)‖-1) (p':ℝ≥0∞)
        (X.locHistoryLaw g b β i) ≤ ENNReal.ofReal δ)
    (href : ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t i) (towerSide L w i)
      X.IsAdmitted g s A i →
      MobRectWindow L s.N i (towerSide L t i 0) (towerSide L w i 0) (B i) Pper →
      ∀ y : Lattice, eLpNorm (fun q : X.LocHistory i n =>
        spinMeanVector 0 (L^i) Zl X y none (q 0) -
        referenceMean (D := L^i) T Zl X y hli q) (p':ℝ≥0∞)
        (X.locHistoryLaw g b β i) ≤ ENNReal.ofReal (η/2))
    (hpoly : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f v : Ω → Amb n), StronglyMeasurable f → StronglyMeasurable v →
      (∀ q, ‖v q‖ ≤ 4*A') →
      SpinLpLe μ p' (fun q => ‖f q‖-1) δ →
      SpinLpLe μ p' (fun q => ‖f q-v q‖) η →
      SpinLpLe μ p (fun q => Ψ (f q) -
        ∑ jdeg : Fin (r+1), a jdeg • radialContract n jdeg.val
          (tensorPow (2*jdeg.val+1) (v q))) E)
    {periods : Set TuplePeriod}
    (hperiod : ∀ t ∈ periods, i ≤ t.k ∧
      ∃ (t₀ w₀ : ℕ) (ht : NeZero t₀) (hw : NeZero w₀),
        letI := ht
        letI := hw
        t.X = rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k) ∧
        t.X.IsAdmitted (fun _ => ordinaryGrid φ L) s A t.k ∧
        (∀ u < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b u) ∧
        MobRectWindow L s.N t.k (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0) (B t.k) Pper ∧
        LocMargin L s.N i (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0) (B i) Pper) :
    ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (y : Lattice),
      SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
        (fun q => Ψ (spinMeanVector 0 (L^i) Z t.X y none (q 0)) -
          ∑ jdeg : Fin (r+1), a jdeg • radialContract n jdeg.val
            (tensorPow (2*jdeg.val+1) (referenceMean (D := L^i) (l := l) T Z t.X y
              (by omega) q))) E := by
  intro t ht hj y
  rcases t with ⟨X,k,cells⟩
  obtain ⟨hik,t₀,w₀,hT₀,hW₀,hX,had,hreg,hwindow,hmargin⟩ := hperiod ⟨X,k,cells⟩ ht
  change X = rectChain (towerSide L t₀ k) (towerSide L w₀ k) at hX
  subst X
  let _ := hT₀
  let _ := hW₀
  let X := rectChain (towerSide L t₀ k) (towerSide L w₀ k)
  let μ := X.locHistoryLaw (n := n) g b β k
  have hcomp : X.IsCompatible g k := by rw [hg]; exact had.compatible
  have hreg' : ∀ u < k, (g u).IsRegular Ag ∧ 0 < b u := by rw [hg]; exact hreg
  let _ : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g Ag b β k X hcomp hreg').1
  let t' := L^(k-i)*t₀
  let w' := L^(k-i)*w₀
  let _ : NeZero t' := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne t₀)⟩
  let _ : NeZero w' := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne w₀)⟩
  have hpa := prefix_admission hik t₀ w₀ had hwindow hmargin
  have had' : (rectChain (towerSide L t' i) (towerSide L w' i)).IsAdmitted g s A i := by
    rw [hg]
    exact hpa.1
  have hlen' := prefix_length_estimate hn hik t₀ w₀ hcomp hreg' p' δ Z y
    (hlen t' w' had' hpa.2 y)
  have href' := referenceMean_prefix_error hn hli hik t₀ w₀ hcomp hreg' p' hZ hZl
    (div_nonneg hη (by norm_num)) hratio y T hT (href t' w' had' hpa.2 y)
  let f := fun q : X.LocHistory k n => spinMeanVector 0 (L^i) Z X y none (q 0)
  let v := referenceMean (D := L^i) T Z X y (hli.trans hik)
  have hf : StronglyMeasurable f := by
    apply Continuous.stronglyMeasurable
    unfold f spinMeanVector spinCellMean
    dsimp only
    fun_prop
  have hv := referenceMean_measurable (D := L^i) T Z X y (hli.trans hik) hT
  have hvb := referenceMean_bound (D := L^i) T hA' hZ X y (hli.trans hik) hweight hbound
  have hh := hpoly μ f v hf hv hvb hlen' (by convert href' using 1; ring)
  rw [show (fun _ => ordinaryGrid φ L) = g from hg.symm]
  exact hh

end SigmaModel.MobRadialReduction
