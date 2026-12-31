module

public import SigmaModel.Proofs.Drift.TorusMatch.WindowGeometry
public import SigmaModel.Proofs.Drift.TorusMatch.GaussianBudget
import all SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields
import all SigmaModel.Proofs.Drift.TorusMatch.WindowGeometry

/-!
# The shared finite noise readout, L2231–L2238
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient
open scoped Matrix

noncomputable def carrierNoise {A X : Type} {n : ℕ} (f : A → X)
    (z : A × Fin n → ℝ) (x : X) : Amb n :=
  if h : x ∈ Set.range f then WithLp.toLp 2 (fun i => z (Classical.choose h,i)) else 0

theorem carrierNoise_apply {A X : Type} {n : ℕ} {f : A → X} (hf : Function.Injective f)
    (z : A × Fin n → ℝ) (a : A) :
    carrierNoise f z (f a) = WithLp.toLp 2 (fun i => z (a,i)) := by
  unfold carrierNoise
  have h : f a ∈ Set.range f := ⟨a,rfl⟩
  rw [dite_eq_left h, hf (Classical.choose_spec h)]

noncomputable def noiseSize {A : Type} [Fintype A] {n : ℕ}
    (z : A × Fin n → ℝ) : ℝ :=
  1 + ∑ a : A, ‖(WithLp.toLp 2 (fun i => z (a,i)) : Amb n)‖^2

theorem noiseSize_one_le {A : Type} [Fintype A] {n : ℕ} (z : A × Fin n → ℝ) :
    1 ≤ noiseSize z := by
  unfold noiseSize
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem carrierNoise_bound {A X : Type} [Fintype A] {n : ℕ} (f : A → X)
    (z : A × Fin n → ℝ) (x : X) : ‖carrierNoise f z x‖ ≤ noiseSize z := by
  unfold carrierNoise
  split_ifs with h
  · let a : A := Classical.choose h
    let w : Amb n := WithLp.toLp 2 (fun i => z (a,i))
    have h₁ : ‖w‖^2 ≤ ∑ b : A, ‖(WithLp.toLp 2 (fun i => z (b,i)) : Amb n)‖^2 :=
      Finset.single_le_sum
        (f := fun b : A => ‖(WithLp.toLp 2 (fun i => z (b,i)) : Amb n)‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    change ‖w‖ ≤ noiseSize z
    unfold noiseSize
    nlinarith [sq_nonneg (‖w‖-1)]
  · simp
    exact zero_le_one.trans (noiseSize_one_le z)

theorem carrierLeg_bound {A X Y : Type} [Fintype A] {n : ℕ} (f : A → X)
    (z : A × Fin n → ℝ) (e : Amb n) (he : ‖e‖ = 1) (v : Y → Amb n)
    (hv : ∀ y, ‖v y‖ ≤ 1) (a : Leg X Y) :
    ‖legValue e v (carrierNoise f z) a‖ ≤ noiseSize z := by
  cases a with
  | pole => exact he ▸ noiseSize_one_le z
  | out y => exact (hv y).trans (noiseSize_one_le z)
  | noise x => exact carrierNoise_bound f z x

/-- The projected window uses exactly the noise carrier from the lifted
plane window, including if other unretained noise sites have aliases. -/
theorem projected_noise_range {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (T : Periods X) (U : Periods Y) (g : StepGrid) (y : Lattice) (R : ℝ)
    (x : X) (hx : Leg.noise x ∈ (windowLegs g y R).image (projectLeg T U)) :
    x ∈ Set.range (fun a : planeBall (g.mat *ᵥ y) ((g.side+1)*R) => T.proj a.val) := by
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
  cases a with
  | pole => simp [projectLeg] at he
  | out w => simp [projectLeg] at he
  | noise z =>
    have hz := (window_noise_mem g y z R).mp ha
    exact ⟨⟨z,hz⟩, Leg.noise.inj he⟩

theorem plane_noise_range (g : StepGrid) (y : Lattice) (R : ℝ) (x : Lattice)
    (hx : Leg.noise x ∈ windowLegs g y R) :
    x ∈ Set.range (Subtype.val : planeBall (g.mat *ᵥ y) ((g.side+1)*R) → Lattice) :=
  ⟨⟨x,(window_noise_mem g y x R).mp hx⟩,rfl⟩

theorem pull_legValue {Γ X Y : Type} [AddGroup Γ] {n : ℕ}
    (P : PeriodQuotient Γ Lattice X) (Q : PeriodQuotient Γ Lattice Y)
    (e : Amb n) (v : Y → Amb n) (w : X → Amb n) :
    pullLegs P Q (legValue e v w) = legValue e (v ∘ Q.proj) (w ∘ P.proj) := by
  funext a
  cases a <;> rfl

end SigmaModel.DriftTorusMatch
