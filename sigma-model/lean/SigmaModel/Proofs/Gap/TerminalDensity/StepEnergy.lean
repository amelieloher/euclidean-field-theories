module

public import SigmaModel.Proofs.Gap.TerminalDensity.PathEnergy
public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Terminal step energy oscillation
The incoming first jet bounds used in `GapTerminalDensity`, P2:L6213–6216.
-/

public section

namespace SigmaModel.GapTerminalDensity

open Compact Hist Set
open scoped ENat NNReal

private theorem joined_split {X Y : Type} {n : ℕ} (q : Config (X ⊕ Y) n) :
    joinState (splitState q) = q := by
  funext x
  cases x <;> rfl

private theorem first_site_deriv {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n : ℕ} (f : State X Y n → ℝ)
    (q : Config (X ⊕ Y) n) (x : X ⊕ Y) (v : Amb n) :
    jointJet f (splitState q) ![x] ![v] =
      fderiv ℝ (normalizedExtension (f ∘ splitState)) (fun i => (q i : Amb n))
        (Pi.single x v) := by
  unfold jointJet jet
  rw [iteratedFDeriv_one_apply, joined_split]
  rfl

private theorem diameter_one {R : ℕ} [NeZero R] (x : Site R R) :
    diameter ![x] = 0 := by
  have hz := (Bg.PathGeometry.dist_zero_iff x x).mpr rfl
  have h : (![x] : Fin 1 → Site R R) = fun _ => x := by
    funext j
    fin_cases j
    rfl
  rw [diameter, h]
  simp [hz]

/-- Terminal history energies have uniformly bounded oscillation along paths with finite support,
using the incoming first jet estimate. -/
theorem terminal_energy_change {R n : ℕ} [NeZero R] {J : Type} [Fintype J] [LinearOrder J]
    {d : StepData (Site R R) Empty (Site R R) J n} {C : ℝ} {P : ℕ} {α : ℝ} {s₀ : ℕ}
    (hin : Incoming d C P α s₀) (ho : IsOpen d.chart) (hs : Hist.SmoothOn d.energy d.chart)
    (I : Finset (Site R R)) (γ : ℝ → Config (Site R R) n)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, spinState (γ t) ∈ d.chart)
    {V : ℝ≥0}
    (hlip : ∀ x, LipschitzOnWith V (fun t => γ t x) (Icc 0 1))
    (hfixed : ∀ x ∉ I, ∀ t ∈ Icc (0 : ℝ) 1, γ t x = γ 0 x) :
    |d.energy (spinState (γ 1)) - d.energy (spinState (γ 0))| ≤ C * d.b^P * I.card * V := by
  let U := splitState ⁻¹' d.chart
  let A := I.image (Sum.inl : Site R R → Site R R ⊕ Empty)
  let g : ℝ → Config (Site R R ⊕ Empty) n := fun t => joinState (spinState (γ t))
  have hsplit (t : ℝ) : splitState (g t) = spinState (γ t) := by
    apply Prod.ext rfl
    exact Subsingleton.elim _ _
  have hjet (q : Config (Site R R ⊕ Empty) n) (hq : q ∈ U) (x : Site R R ⊕ Empty)
      (v : Amb n) (hv' : ‖v‖ ≤ 1) :
      ‖fderiv ℝ (normalizedExtension (d.energy ∘ splitState)) (fun i => (q i : Amb n))
        (Pi.single x v)‖ ≤ C * d.b^P := by
    rw [← first_site_deriv, Real.norm_eq_abs]
    have h := hin.bounds (splitState q) hq 1 ![x] ![v]
      ⟨le_rfl, Or.inl (by decide)⟩ (fun i => by fin_cases i; exact hv')
    have hd : d.blockOf ∘ (![x] : Fin 1 → Site R R ⊕ Empty) = ![d.blockOf x] := by
      funext i
      fin_cases i
      rfl
    rwa [hd, diameter_one, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
  have hA : A.card = I.card := Finset.card_image_of_injective _ Sum.inl_injective
  have hc : Continuous (splitState : Config (Site R R ⊕ Empty) n → _) :=
    (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
      (continuous_pi fun y => continuous_apply (Sum.inr y))
  have h := abs_energy_sub_le_of_spin_path (ho.preimage hc)
    (hs.of_le (by simp)) A (fun q hq x _ => hjet q hq x) g
    (fun t ht => show splitState (g t) ∈ d.chart by rw [hsplit]; exact hγ t ht)
    (fun x => by cases x with
      | inl x => exact hlip x
      | inr x => exact x.elim)
    (fun x hx t ht => by
      cases x with
      | inl x => exact hfixed x (fun hh => hx (Finset.mem_image_of_mem _ hh)) t ht
      | inr x => exact x.elim)
  simpa only [Function.comp_apply, hsplit, hA] using h

end SigmaModel.GapTerminalDensity
