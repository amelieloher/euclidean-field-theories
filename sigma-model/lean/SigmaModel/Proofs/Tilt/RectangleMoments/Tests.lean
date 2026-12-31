module

public import SigmaModel.Statements.Tilt.RectangleMoments
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Polynomial tests and projected windows for TiltRectangleMoments, P2:L5333–5344,L5351. -/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

open Compact Stiff Cal Tilt

noncomputable def linearPower {I : Type*} [Fintype I] (u : I → ℝ) (a : ℕ) :
    MvPolynomial I ℝ :=
  (∑ x, MvPolynomial.C (u x) * MvPolynomial.X x) ^ a

theorem eval_linearPower {I : Type*} [Fintype I] (u g : I → ℝ) (a : ℕ) :
    MvPolynomial.eval g (linearPower u a) = (∑ x, u x * g x) ^ a := by
  simp [linearPower, map_sum]

theorem linearPower_homogeneous {I : Type*} [Fintype I] (u : I → ℝ) (a : ℕ) :
    (linearPower u a).IsHomogeneous a := by
  have h : (∑ x, MvPolynomial.C (u x) * MvPolynomial.X x).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ =>
      (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  simpa [linearPower] using h.pow a

theorem depth_levelAt (s : Schedule) (j : ℕ) (hj : j ≤ s.J) :
    Cal.depth (Cal.levelAt s j hj) = j := by
  unfold Cal.depth Cal.levelAt
  dsimp
  omega

private noncomputable def offsetBound (A : Finset (Site 0 0)) : ℕ :=
  A.sup (fun a => max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs)

private theorem offset_mem (A : Finset (Site 0 0)) (a : A) : a.val ∈ offsetBox (offsetBound A) := by
  have h : max a.val.1.valMinAbs.natAbs a.val.2.valMinAbs.natAbs ≤ offsetBound A :=
    Finset.le_sup (f := fun a => max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs) a.2
  have eq : ((Int.cast a.val.1.valMinAbs : ZMod 0),
      (Int.cast a.val.2.valMinAbs : ZMod 0)) = a.val :=
    Prod.ext (ZMod.coe_valMinAbs a.val.1) (ZMod.coe_valMinAbs a.val.2)
  rw [← eq]
  apply (PathBoxes.mem_offsetBox_iff _ _ _).mpr
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  change (- (offsetBound A : ℤ) ≤ a.val.1.valMinAbs ∧ a.val.1.valMinAbs ≤ offsetBound A) ∧
    (- (offsetBound A : ℤ) ≤ a.val.2.valMinAbs ∧ a.val.2.valMinAbs ≤ offsetBound A)
  omega

private theorem projected_dist {s : Schedule} (hs : s.Valid) (A : Finset (Site 0 0))
    (j : ℕ) (hj : j ≤ s.J) (x : s.LevelSite true (Fin.last s.J)) (a : A) :
    siteDist (Cal.ancestor s true (Cal.levelAt s j hj) (Fin.last s.J) (placed s.L j x a)) x ≤
      2 * offsetBound A := by
  simpa only [show s.J - (Cal.levelAt s j hj).val = j from depth_levelAt s j hj] using
    TiltPathGain.ancestor_placed_dist s hs (Cal.levelAt s j hj) x (offset_mem A a)

private theorem windows_for_centres {s : Schedule} (hs : s.Valid) (A : Finset (Site 0 0))
    {t n : ℕ} (f : Fin t → A) (j : ℕ) (hj : j ≤ s.J)
    (anchor : Fin n → s.LevelSite true (Fin.last s.J)) (hinj : Function.Injective anchor) :
    WindowBounds hs true (fun _ : Fin t => Cal.levelAt s j hj)
      (fun i a => placed s.L j (anchor i) (f a))
      (4 * offsetBound A) ((4 * offsetBound A + 1)^2) := by
  classical
  have := s.levelNeZero hs true (Fin.last s.J)
  have near (i : Fin n) {y} (hy : y ∈ windowAtEnd (fun _ : Fin t => Cal.levelAt s j hj)
      (fun a => placed s.L j (anchor i) (f a))) : siteDist y (anchor i) ≤ 2 * offsetBound A := by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact projected_dist hs A j hj _ _
  unfold WindowBounds
  constructor
  · intro i
    unfold Hist.setDiameter
    refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
    have h1 := near i hx
    have h2 := near i hy
    have h3 := Bg.PathGeometry.dist_triangle x (anchor i) y
    rw [Bg.PathGeometry.dist_comm (anchor i) y] at h3
    omega
  · intro y
    let S := Finset.univ.filter fun i : Fin n => y ∈ windowAtEnd
      (fun _ : Fin t => Cal.levelAt s j hj) (fun a => placed s.L j (anchor i) (f a))
    change S.card ≤ _
    have hcard := Finset.card_le_card_of_injOn (s := S)
      (t := Compact.ball y (2 * offsetBound A)) anchor
      (fun i hi => CompactReplacementWeights.mem_ball_of_dist (near i (Finset.mem_filter.mp hi).2))
      hinj.injOn
    exact hcard.trans ((CompactReplacementWeights.card_ball_le y _).trans_eq (by ring))

/-- Posterior moment comparison on an arbitrary finite set of distinct centres.
The thresholds depend on the depth and the test. -/
@[expose] def TestComparison (r : Rules) (H : ℝ) (j : ℕ) (A : Finset (Site 0 0))
    (u : (n : ℕ) → A × Fin n → ℝ) (a k : ℕ) (e : ℝ) : Prop :=
  ∃ (N : ℕ) (β₀ ε : ℝ), 0 < N ∧ H ≤ β₀ ∧ 0 < ε ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
    ∀ (E : Reference D true), E.Valid r →
    ∀ (hj : j ≤ s.J) (hk : k ≤ s.J) (B : Finset (s.LevelSite true (Fin.last s.J))),
      N ≤ B.card →
    ∀ (T : Measure (Run s true)), IsProbabilityMeasure T → T ≪ E.P →
      klDiv T E.P ≤ ENNReal.ofReal (ε * B.card) →
      ∑ x ∈ B, |(∫ z, vertexTest E (Cal.levelAt s k hk) j hj A (u s.n) x
          (z.ωApp (Cal.levelAt s k hk)) ^ a ∂T) -
        ∫ z, runTest hs j hj A (u s.n) x z ^ a ∂E.T0 T| ≤ e * B.card

theorem tests_from_cal (cal : CalTestsLimit.Stmt) :
    Cal.ForLargeRules fun r =>
      ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (j : ℕ) (A : Finset (Site 0 0))
        (u : (n : ℕ) → A × Fin n → ℝ) (a : ℕ) (e : ℝ), 0 < e →
        ∃ k₀, ∀ k ≥ k₀, TestComparison r H j A u a k e := by
  classical
  apply Tilt.calRules_mono _ cal
  intro r _ h
  obtain ⟨H₀, hH₀, hcal⟩ := h
  refine ⟨H₀, hH₀, fun H hH j A u a e he => ?_⟩
  have cal := hcal H hH
  let f := (Fintype.equivFinOfCardEq (by simp : Fintype.card A = A.card)).symm
  let pol := linearPower (fun (a : Fin A.card × Fin r.n) => u r.n (f a.1, a.2)) a
  obtain ⟨k₀, -, hcal⟩ := cal A.card (fun _ => j) pol (4 * offsetBound A)
    ((4 * offsetBound A + 1)^2) e he
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨N, β₀, ε, hN, hβ, hε, hc⟩ := hcal k hk₀
  refine ⟨N, β₀, ε, hN, hβ, hε, ?_⟩
  intro s hs D hH hβs E hE hj hk B hB T hT hTP hKL
  let en := (Fintype.equivFinOfCardEq (by simp : Fintype.card B = B.card)).symm
  let anchor (i : Fin B.card) := (en i).val
  have hinj : Function.Injective anchor := Subtype.val_injective.comp en.injective
  have hn : s.n = r.n := hE.1.1
  have h := hc s hs D hH hβs hn E hE _ (depth_levelAt s k hk)
    (fun _ => Cal.levelAt s j hj) (fun _ => depth_levelAt s j hj) B.card hB
    (fun i l => placed s.L j (anchor i) (f l))
    (windows_for_centres hs A f j hj anchor hinj) T hT hTP hKL
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast hN.trans_le hB
  have h' := (div_le_iff₀ hcard).mp h
  have heval (g : A × Fin s.n → ℝ) :
      MvPolynomial.eval (fun x => g (f x.1, Fin.cast hn.symm x.2)) pol =
        (∑ x, u s.n x * g x) ^ a := by
    dsimp [pol]
    rw [eval_linearPower]
    congr 1
    have hsums (n n' : ℕ) (hnn : n = n') (G : A × Fin n → ℝ) :
        ∑ x : Fin A.card × Fin n', u n' (f x.1, x.2) * G (f x.1, Fin.cast hnn.symm x.2) =
          ∑ x, u n x * G x := by
      subst n'
      exact (f.prodCongr (Equiv.refl (Fin n))).sum_comp (fun x : A × Fin n => u n x * G x)
    exact hsums _ _ hn g
  let gap (x : s.LevelSite true (Fin.last s.J)) :=
    |(∫ z, vertexTest E (Cal.levelAt s k hk) j hj A (u s.n) x
        (z.ωApp (Cal.levelAt s k hk)) ^ a ∂T) -
      ∫ z, runTest hs j hj A (u s.n) x z ^ a ∂E.T0 T|
  have hsum : ∑ i, gap (anchor i) ≤ e * B.card := by
    convert h' using 1
    apply Finset.sum_congr rfl
    intro i _
    unfold gap
    congr 1
    congr 1
    · apply integral_congr_ae
      exact .of_forall fun z => (heval (fun x => E.Y (Cal.levelAt s k hk)
        (Cal.levelAt s j hj) (z.M E.samplers (Cal.levelAt s k hk))
        (placed s.L j (anchor i) x.1) x.2)).symm
    · apply integral_congr_ae
      exact .of_forall fun z => (heval (fun x => z.X hs (Cal.levelAt s j hj)
        (placed s.L j (anchor i) x.1) x.2)).symm
  change ∑ x ∈ B, gap x ≤ _
  rw [← Finset.sum_attach]
  exact (en.sum_comp fun x => gap x.val).symm.trans_le hsum

end SigmaModel.TiltRectangleMoments
