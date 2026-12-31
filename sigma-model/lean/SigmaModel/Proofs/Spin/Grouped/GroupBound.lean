module

public import SigmaModel.Proofs.Spin.Grouped.Level
public import SigmaModel.Proofs.Spin.Grouped.ScalarGroup
public import SigmaModel.Proofs.Spin.Prediction.Defect

/-! Tensor and longitudinal estimates of a grouped defect, L3562–L3567. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

open Bg

theorem LocalBounds.zero_axis {G V : Type} [Fintype G] [DecidableEq G]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V] {n l : ℕ}
    {D : LocalData G V n l} {μ : Measure (Config G n × V)}
    {π : V → Measure (Config G n)} {p : ℝ≥0}
    {Z : V → Tensor n l} {u d u₀ d₀ : G → ℝ} {e : ℝ}
    (h : LocalBounds D μ π p Z u d u₀ d₀ e) :
    LocalBounds D μ π p (fun _ => 0) u d (fun _ => 0) (fun _ => 0) e := by
  refine ⟨h.cOne,h.value,h.field,h.weak,h.error,h.pointField,h.pointDeriv, ?_, ?_⟩
  · intro y
    simp [spinFieldProject, SpinLpLe, stronglyMeasurable_const]
  · intro y
    have hzero (q : Config G n × V) :
        (spinSiteDeriv (fun v => inner ℝ (D.F v) (0 : Tensor n l)) q.1 y).toReal = 0 := by
      simp [spinSiteDeriv]
    simpa only [hzero] using (show SpinLpLe μ p (fun _ : Config G n × V => (0 : ℝ)) 0
      from ⟨stronglyMeasurable_const, by simp⟩)

/-- Pull a bound under the history law up to the input/future joint law. -/
theorem lp_of_pullback {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] {μ : Measure Ω} {ν : Measure Ω'} {r : Ω → Ω'}
    {f : Ω' → E} {p : ℝ≥0} {C : ℝ}
    (hr : MeasurePreserving r μ ν) (hf : StronglyMeasurable f)
    (h : SpinLpLe μ p (f ∘ r) C) : SpinLpLe ν p f C := by
  exact ⟨hf, (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hr).symm.le.trans h.2⟩

theorem grouped_level (n l : ℕ) (hn : 3 ≤ n) (_hl : 1 ≤ l)
    (p : ℝ≥0) (hp : 2 ≤ p) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {k j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β M : ℝ}
      {Cfree : ℕ → Lattice → Lattice → ℝ} {d : ℕ} {Agrid : ℕ → ℝ}
      (X : TorusChain) (D : SpinPredictionData n l g b k) (m : ℕ) (hm : k+m < j),
      X.IsCompatible g j → (∀ i < j, (g i).IsRegular Agrid ∧ 0 < b i) →
      SpinPredictionTests Cfree B j A d D →
      (∀ x, SpinLocalErrors D β X m x p M A) →
      ∀ c : Lattice →₀ ℝ,
      let i := stepIndex m hm
      let μ := futureLaw (n := n) X g b β i
      let Γ := spinAncestorMass (X.per i) g k m c
      let r := spinNoise (b i)
      let a := r * Real.sqrt (∑ y, Γ y ^ 2)
      let e := (b i) ^ (-M) * c.sum (fun _ t => |t|)
      let Δ := fun q : Config (X.Grp i) n × Future (n := n) X i =>
        c.sum fun x a => a • D.defect X m x q.1 (q.2 ⟨i.succ,le_rfl⟩)
      SpinLpLe μ p Δ (C*(a+e)) ∧
      ∀ (E : Future (n := n) X i → Tensor n l) (h : ℝ),
        Continuous E → (∀ v, ‖E v‖ ≤ 1) → r ≤ h → 0 ≤ h →
        (∀ x ∈ c.support, SpinLpLe μ p
          (fun q => E q.2 - parentAxis (n := n) (l := l) (g := g) (k := k) X m hm x q.2) h) →
        SpinLpLe μ p (fun q => inner ℝ (Δ q) (E q.2)) (C*(h*a+e)) := by
  classical
  obtain ⟨R,hR,hRs⟩ := weight_sum
  obtain ⟨C₀,hC₀,hscalar⟩ := scalar_group p hp
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  let N : ℝ := Fintype.card (Fin l → Fin n)
  have hN : 1 ≤ N := by
    have : Nonempty (Fin l → Fin n) := ⟨fun _ => ⟨0,by omega⟩⟩
    have h : 1 ≤ Fintype.card (Fin l → Fin n) := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card (Fin l → Fin n) : ℝ)
    exact_mod_cast h
  let S := A*(1+N+R)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let C := (N+1)*C₀*(1+S*R+A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro k j g b B β M Cfree d Agrid X D m hm hcomp hr hTests hLocal c i μ Γ r a e Δ
  have hbi : 0 < b i := (hr _ hm).2
  have hrp : 0 < r := by dsimp [r, spinNoise]; positivity
  have he : 0 ≤ e := by
    dsimp [e]
    apply mul_nonneg (Real.rpow_nonneg hbi.le _)
    exact Finset.sum_nonneg fun x _ => abs_nonneg _
  let : IsProbabilityMeasure μ := futureLaw_probability X g b β i hn hcomp hr
  let π := fun v : Future (n := n) X i => X.locBelow g b β i (v ⟨i.succ,le_rfl⟩)
  let o := fun x => (X.per i).proj (ancestor g k x m)
  let K := fun y z => weight ((X.per i).dist y z)
  have hK (y z : X.Grp i) : 0 ≤ K y z := weight_nonneg (Tools.dist_nonneg _ _ _)
  have hrow (y : X.Grp i) : ∑ z, K y z ≤ R := by
    simpa only [tsum_fintype] using (hRs (X.per i) y).2
  have hcol (z : X.Grp i) : ∑ y, K y z ≤ R := by
    simp_rw [K, Tools.dist_symm (X.per i) _ z]
    exact hrow z
  let Z := fun x => parentAxis (n := n) (l := l) (g := g) (k := k) X m hm x
  choose data hEq hData using fun x => level_local D X m hm hn hA hR
    (fun o => hRs Periods.plane o) hcomp hr hTests x (hLocal x)
  have hEq' (q : Config (X.Grp i) n × Future (n := n) X i) :
      Δ q = ∑ x ∈ c.support, c x • (data x).defect (ambientConfig q.1,q.2) := by
    dsimp [Δ,Finsupp.sum]
    simp_rw [hEq]
    rfl
  have hcont : Continuous Δ := by
    rw [funext hEq']
    apply continuous_finsetSum
    intro x _
    change Continuous (fun q : Config (X.Grp i) n × Future (n := n) X i =>
      c x • ((data x).F (ambientConfig q.1) - (data x).Q q.2))
    exact (continuous_const (y := c x)).smul
      (((SpinPredictionBounds.continuous_config (hData x).cOne).comp continuous_fst).sub
        ((hData x).value.comp continuous_snd))
  have hΓ : Γ = fun y => ∑ x ∈ c.support, if o x = y then |c x| else 0 := rfl
  have hsqrt : 0 ≤ Real.sqrt (∑ y, Γ y^2) := Real.sqrt_nonneg _
  have hsum (E : Future (n := n) X i → Tensor n l) :
      (fun q => inner ℝ (Δ q) (E q.2)) =
      fun q => ∑ x ∈ c.support,
        c x * inner ℝ ((data x).defect (ambientConfig q.1,q.2)) (E q.2) := by
    funext q
    rw [hEq',sum_inner]
    simp only [real_inner_smul_left]
  have estimate (E : Future (n := n) X i → Tensor n l)
      (Z' : Lattice → Future (n := n) X i → Tensor n l)
      (hE : Continuous E) (hunit : ∀ v, ‖E v‖ ≤ 1) (s t h : ℝ)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hsh : s ≤ h) (hth : t ≤ h)
      (hlocal : ∀ x, LocalBounds (data x) μ π p (Z' x)
        (fun y => A*r^2*K y (o x)) (fun y => A*R*K y (o x))
        (fun y => A*r^2*s*K y (o x)) (fun y => A*s*K y (o x)) (A*(b i)^(-M)))
      (hEZ : ∀ x ∈ c.support, SpinLpLe μ p (fun q => E q.2 - Z' x q.2) t) :
      SpinLpLe μ p (fun q => inner ℝ (Δ q) (E q.2))
        (C₀*(S*R*h*a + A*e)) := by
    have hh := hscalar μ π (futureLaw_fubini X g b β i hn hcomp hr)
      c.support (⇑c) o K R (by linarith) hK hrow hcol data Z' E hE hunit
      (A*r^2) (A*R) (A*r^2*s) (A*s) (A*(b i)^(-M)) t
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ht (fun x _ => hlocal x) hEZ
    rw [← hsum E] at hh
    refine ⟨hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [← hΓ]
    apply mul_le_mul_of_nonneg_left _ hC₀.le
    have hpos : 0 ≤ h := ht.trans hth
    have h₁ : A*r^2*s + N*(A*r^2)*t ≤ S*r^2*h := by
      dsimp [S]
      nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg r)) (sub_nonneg.mpr hsh),
        mul_nonneg (mul_nonneg (mul_nonneg hA (sq_nonneg r)) (by linarith : 0 ≤ N))
          (sub_nonneg.mpr hth), mul_nonneg (mul_nonneg (mul_nonneg hA (sq_nonneg r))
          (by linarith : 0 ≤ R)) hpos]
    have h₂ : A*s + A*R*t ≤ S*h := by
      dsimp [S]
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hsh),
        mul_nonneg (mul_nonneg hA (by linarith : 0 ≤ R)) (sub_nonneg.mpr hth),
        mul_nonneg (mul_nonneg hA (by linarith : 0 ≤ N)) hpos]
    have hroot : Real.sqrt ((A*r^2*s+N*(A*r^2)*t)*(A*s+A*R*t)) ≤ S*r*h := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
      ring
    have herr : A*(b i)^(-M) * ∑ x ∈ c.support, |c x| = A*e := by
      dsimp [e,Finsupp.sum]
      ring
    change Real.sqrt ((A*r^2*s+N*(A*r^2)*t)*(A*s+A*R*t)) *
      (R*Real.sqrt (∑ y, Γ y^2)) + A*(b i)^(-M)*(∑ x ∈ c.support, |c x|) ≤ _
    rw [herr]
    refine (add_le_add_left (mul_le_mul_of_nonneg_right hroot (by positivity)) _).trans_eq ?_
    dsimp [a]
    ring
  refine ⟨?_,?_⟩
  · have hcoord : ∀ I : Fin l → Fin n,
        SpinLpLe μ p (fun q => Δ q I) (C₀*(S*R*a+A*e)) := by
      intro I
      let E : Future (n := n) X i → Tensor n l := fun _ => EuclideanSpace.single I 1
      have hunit (v : Future (n := n) X i) : ‖E v‖ ≤ 1 := by simp [E]
      have hz (x) : LocalBounds (data x) μ π p (fun _ => 0)
          (fun y => A*r^2*K y (o x)) (fun y => A*R*K y (o x))
          (fun y => A*r^2*0*K y (o x)) (fun y => A*0*K y (o x)) (A*(b i)^(-M)) := by
        simpa only [mul_zero, zero_mul] using (hData x).zero_axis
      have hh := estimate E (fun _ _ => 0) continuous_const hunit 0 1 1
        (by norm_num) (by norm_num) (by norm_num) le_rfl hz
        (fun x hx => lp_bound (by fun_prop) zero_le_one hp' (fun q => by simpa using hunit q.2))
      simpa [E, EuclideanSpace.inner_single_right] using hh
    have hv := SpinPredictionBounds.tensor_lp_coordinates μ p hp' Δ hcont.stronglyMeasurable
      (C₀*(S*R*a+A*e)) (by dsimp [a]; positivity) hcoord
    refine ⟨hv.1,hv.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    change N*(C₀*(S*R*a+A*e)) ≤ C*(a+e)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg hC₀.le (by linarith : 0 ≤ N))
      (mul_nonneg (add_nonneg zero_le_one hA) ha),
      mul_nonneg (mul_nonneg hC₀.le (by linarith : 0 ≤ N))
      (mul_nonneg (by positivity : 0 ≤ 1+S*R) he),
      mul_nonneg hC₀.le (mul_nonneg (by positivity : 0 ≤ 1+S*R+A) (add_nonneg ha he))]
  · intro E h hE hunit hrh hh hEZ
    have hlocal (x) : LocalBounds (data x) μ π p (Z x)
        (fun y => A*r^2*K y (o x)) (fun y => A*R*K y (o x))
        (fun y => A*r^2*r*K y (o x)) (fun y => A*r*K y (o x)) (A*(b i)^(-M)) := by
      convert hData x using 2
      ring
    have h' := estimate E Z hE hunit r h h hrp.le hh hrh le_rfl hlocal hEZ
    refine ⟨h'.1,h'.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    dsimp [C]
    have ha : 0 ≤ h*a := by dsimp [a]; positivity
    nlinarith [mul_nonneg (mul_nonneg hC₀.le (by linarith : 0 ≤ N))
      (mul_nonneg (by positivity : 0 ≤ 1+S*R+A) (add_nonneg ha he)),
      mul_nonneg hC₀.le (mul_nonneg (add_nonneg zero_le_one hA) ha),
      mul_nonneg hC₀.le (mul_nonneg (by positivity : 0 ≤ 1+S*R) he)]

end SigmaModel.SpinGrouped

