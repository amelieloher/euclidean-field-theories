module

public import SigmaModel.Proofs.Spin.Grouped.Local
public import SigmaModel.Proofs.Spin.Grouped.EnergySum

/-! Combining scalar projected defects and the spatial square sum, L3593–L3602. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

open Bg

theorem scalar_group (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    open Classical in
    ∀ {G V I : Type} [Fintype G] [TopologicalSpace V] [CompactSpace V]
      [MeasurableSpace V] [OpensMeasurableSpace V] {n l : ℕ}
      (μ : Measure (Config G n × V)) [IsProbabilityMeasure μ]
      (π : V → Measure (Config G n)),
    (∀ h : Config G n × V → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q,v) ∂π v) ∂μ.map Prod.snd) →
    ∀ (s : Finset I) (c : I → ℝ) (o : I → G) (K : G → G → ℝ) (R : ℝ),
    0 ≤ R → (∀ y z, 0 ≤ K y z) → (∀ y, ∑ z, K y z ≤ R) → (∀ z, ∑ y, K y z ≤ R) →
    ∀ (D : I → LocalData G V n l) (Z : I → V → Tensor n l) (E : V → Tensor n l),
    Continuous E → (∀ v, ‖E v‖ ≤ 1) →
    ∀ (u d u₀ d₀ e t : ℝ), 0 ≤ u → 0 ≤ d → 0 ≤ u₀ → 0 ≤ d₀ → 0 ≤ e → 0 ≤ t →
    (∀ x ∈ s, LocalBounds (D x) μ π p (Z x)
      (fun y => u * K y (o x)) (fun y => d * K y (o x))
      (fun y => u₀ * K y (o x)) (fun y => d₀ * K y (o x)) e) →
    (∀ x ∈ s, SpinLpLe μ p (fun q => E q.2 - Z x q.2) t) →
    let Γ := fun y => ∑ x ∈ s, if o x = y then |c x| else 0
    SpinLpLe μ p (fun q => ∑ x ∈ s, c x * inner ℝ ((D x).defect (ambientConfig q.1,q.2)) (E q.2))
      (C * (Real.sqrt ((u₀ + Fintype.card (Fin l → Fin n) * u * t) * (d₀+d*t)) *
        (R * Real.sqrt (∑ y, Γ y^2)) + e * ∑ x ∈ s, |c x|)) := by
  classical
  obtain ⟨C,hC,hEnergy⟩ := energy_sum p hp
  refine ⟨C,hC,?_⟩
  intro G V I _ _ _ _ _ n l μ _ π hFub s c o K R hR hK hr hc D Z E hE hunit
    u d u₀ d₀ e t hu hd hu₀ hd₀ he ht hD hEZ Γ
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  let F := fun x q v => c x * inner ℝ ((D x).defect (q,v)) (E v)
  let U := fun x q y => c x • spinFieldProject ((D x).U q) (E q.2) y
  let err := fun x q => c x * inner ℝ ((D x).err q) (E q.2)
  let A := u₀ + Fintype.card (Fin l → Fin n) * u * t
  let B := d₀ + d*t
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let a := fun x y => |c x| * A * K y (o x)
  let b := fun x y => |c x| * B * K y (o x)
  let e' := fun x => |c x| * e
  have hloc (x : I) (hx : x ∈ s) := local_project (D x) μ π p hp' (Z x) E hE hunit
    (fun y => u*K y (o x)) (fun y => d*K y (o x))
    (fun y => u₀*K y (o x)) (fun y => d₀*K y (o x)) e t (c x) he ht
    (fun y => ⟨mul_nonneg hu (hK _ _), mul_nonneg hd (hK _ _),
      mul_nonneg hu₀ (hK _ _), mul_nonneg hd₀ (hK _ _)⟩) (hD x hx) (hEZ x hx)
  have hsites (x : I) (hx : x ∈ s) (y : G) : 0 ≤ a x y ∧ 0 ≤ b x y ∧
      SpinLpLe μ p (fun q => U x q y) (a x y) ∧
      SpinLpLe μ p (fun q => (spinSiteDeriv (fun v => F x v q.2) q.1 y).toReal) (b x y) := by
    obtain ⟨h₁,h₂⟩ := (hloc x hx).2.2.2.2.2.2 y
    refine ⟨mul_nonneg (mul_nonneg (abs_nonneg _) hA) (hK _ _),
      mul_nonneg (mul_nonneg (abs_nonneg _) hB) (hK _ _), ?_, ?_⟩
    · convert h₁ using 1
      dsimp [a,A]
      ring
    · convert h₂ using 1
      dsimp [b,B]
      ring
  have henergy := hEnergy μ π hFub s F U err a b e'
    (fun x hx => (hloc x hx).1) (fun x hx => (hloc x hx).2.1)
    (fun x hx => (hloc x hx).2.2.1) (fun x hx => (hloc x hx).2.2.2.1)
    (fun x hx => (hloc x hx).2.2.2.2.1)
    (fun x hx => ⟨mul_nonneg (abs_nonneg _) he,(hloc x hx).2.2.2.2.2.1⟩) hsites
  refine ⟨?_, henergy.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hf (x : I) (hx : x ∈ s) :
        Continuous (fun q : Config G n × V => F x (ambientConfig q.1) q.2) :=
      continuous_const.mul (((SpinPredictionBounds.continuous_config (hD x hx).cOne).comp
        continuous_fst |>.sub ((hD x hx).value.comp continuous_snd)).inner (hE.comp continuous_snd))
    exact (continuous_finsetSum s hf).stronglyMeasurable
  · apply mul_le_mul_of_nonneg_left _ hC.le
    let W := fun y => ∑ x ∈ s, |c x| * K y (o x)
    have hW := ancestor_convolution s o c K hK R hR hr hc
    have ha (y : G) : ∑ x ∈ s, a x y = A * W y := by
      dsimp [a,W]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    have hb (y : G) : ∑ x ∈ s, b x y = B * W y := by
      dsimp [b,W]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    have heq : ∑ y, (∑ x ∈ s, a x y) * (∑ x ∈ s, b x y) =
        A*B * ∑ y, W y^2 := by
      simp_rw [ha,hb, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    rw [heq, Real.sqrt_mul (mul_nonneg hA hB)]
    have herr : ∑ x ∈ s, e' x = e * ∑ x ∈ s, |c x| := by
      simp only [e', Finset.mul_sum, mul_comm]
    rw [herr]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
    exact Real.sqrt_le_sqrt hW

end SigmaModel.SpinGrouped
