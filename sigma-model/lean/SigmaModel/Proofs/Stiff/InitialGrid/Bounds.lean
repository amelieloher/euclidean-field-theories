module

public import SigmaModel.Proofs.Stiff.InitialGrid.Weights
public import SigmaModel.Proofs.Stiff.InitialGrid.Energy
public import SigmaModel.Proofs.Stiff.InitialGrid.Match
public import SigmaModel.Proofs.Stiff.InitialGrid.Kernel
import SigmaModel.Proofs.Stiff.InitialGrid.Hessian
import SigmaModel.Proofs.Stiff.InitialGrid.ChartJets
import SigmaModel.Proofs.Compact.Quartic.Geometry

/-!
# The pole tensors and the strip bound of the initial step

For CompactInitialGrid (P2:L2895, L2993).
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.CompactQuartic
open scoped ENNReal Matrix

namespace SigmaModel.CompactInitialGrid

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-- The quartic and sextic pole tensors of the energy differ from those of the unit energy by
those of the logarithm, divided by the strength. -/
theorem pole_norm {d : ℕ} {τ b h v B : ℝ} (hτ : 0 < τ) (hb : 1 ≤ b) (hh : 0 ≤ h) (hv : h ≤ v)
    {F : Config (Site R R) (d + 1) → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    {m : ℕ} (hm : m = 4 ∨ m = 6) (hB : 0 ≤ B) (hBb : B ≤ b ^ (-(5 / 2 : ℝ)))
    (hpj : ∀ (I : Fin m → Site R R) (w : Fin m → Amb d), (∀ j, ‖w j‖ ≤ 1) →
      |poleJet (m := m) F I w| ≤ B * Real.exp (-v * diameter I)) :
    driftTensorNorm (fun x y => siteDist x y) h
      (poleJet (m := m) (fun q => torusEnergy 1 q + (-b⁻¹) * F q) -
        poleJet (m := m) (fun q : Config (Site R R) (d + 1) => torusEnergy 1 q)) ≤
      ENNReal.ofReal (b ^ (-((7 : ℝ) - m) / 2)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hi : 0 ≤ b⁻¹ := inv_nonneg.mpr (by linarith)
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  have he : (poleJet (m := m) (fun q => torusEnergy 1 q + (-b⁻¹) * F q) -
      poleJet (m := m) (fun q : Config (Site R R) (d + 1) => torusEnergy 1 q)) I w =
      -b⁻¹ * poleJet (m := m) F I w := by
    rw [Pi.sub_apply, Pi.sub_apply,
      poleJet_add_mul hτ (torusEnergy_invariant τ).smooth hF]
    ring
  rw [he]
  have habs : |(-b⁻¹) * poleJet (m := m) F I w| ≤ |poleJet (m := m) F I w| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hi]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hb)
  have hdiam : (⨆ (a : Fin m) (c : Fin m), (siteDist (I a) (I c) : ℝ)) ≤ diameter I :=
    ciSup_le fun a => ciSup_le fun c => by exact_mod_cast dist_le_diameter I a c
  have hexp : Real.exp (h * ⨆ (a : Fin m) (c : Fin m), (siteDist (I a) (I c) : ℝ)) *
      Real.exp (-v * diameter I) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have h1 := mul_le_mul_of_nonneg_left hdiam hh
    have h2 := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) (diameter I))
    linarith
  have hrp : b ^ (-(5 / 2 : ℝ)) ≤ b ^ (-((7 : ℝ) - m) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hb ?_
    have : (2 : ℝ) ≤ m := by
      rcases hm with rfl | rfl <;> norm_num
    linarith
  calc _ ≤ Real.exp (h * ⨆ (a : Fin m) (c : Fin m), (siteDist (I a) (I c) : ℝ)) *
        (B * Real.exp (-v * diameter I)) :=
        mul_le_mul_of_nonneg_left (habs.trans (hpj I w hw)) (Real.exp_nonneg _)
    _ = B * (Real.exp (h * ⨆ (a : Fin m) (c : Fin m), (siteDist (I a) (I c) : ℝ)) *
        Real.exp (-v * diameter I)) := by ring
    _ ≤ B := mul_le_of_le_one_right hB hexp
    _ ≤ _ := hBb.trans hrp

/-- The scalar Hessian of the energy on the smaller torus is close to the fold of the lifted
Hessian of the reference, with the weight of the cut grid. -/
theorem strip_bound {τ v cK α A E : ℝ} (hτ : 0 < τ) (hv : 0 < v)
    (hα : α ≤ v / 16) (hcK : cK ≤ v / 16) (hA : 0 ≤ A) (L : ℕ) (hn : 2 ≤ n) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ b : ℝ, 1 ≤ b → ∀ (R R' : ℕ) [NeZero R] [NeZero R'],
      3 ≤ R → 4 * R ≤ R' →
      ∀ (δ : ℝ) (F : Config (Site R R) n → ℝ) (F' : Config (Site R' R') n → ℝ)
        (H : Matrix (Site R R) (Site R R) ℝ) (H' : Matrix (Site R' R') (Site R' R') ℝ),
      0 ≤ δ → Hess τ δ v F H → Hess τ δ v F' H' →
      (∀ q ∈ chart (R := R) τ, ∀ (I : Fin 3 → Site R R) (w : Fin 3 → Amb n),
        (∀ j, ‖w j‖ ≤ 1) → |jet F q I w| ≤ δ) →
      (∀ q ∈ chart (R := R') τ, ∀ (I : Fin 3 → Site R' R') (w : Fin 3 → Amb n),
        (∀ j, ‖w j‖ ≤ 1) → |jet F' q I w| ≤ δ) →
      IncrementMatch false τ δ v 0 F F' →
      (∀ x y z, H' (x + z) (y + z) = H' x y) → δ * Γ ≤ A * E / L →
      StripBound L α A E cK (lap R + (-b⁻¹) • H)
        (planeFold R (convKer (laplaceForm + row ((-b⁻¹) • H')))) := by
  classical
  obtain ⟨Γh, hΓh, hcmp⟩ := hessian_compare τ hτ
  have hS := stepSum_nonneg (v / 2)
  refine ⟨Real.exp v * (Γh + 2) + stepSum (v / 2), by positivity, ?_⟩
  intro b hb R R' _ _ hR hRR δ F F' H H' hδ hH hH' hj hj' hinc htr hsmall x y
  have hR' : 3 ≤ R' := by omega
  have habs (z : ℝ) : |(-b⁻¹) * z| ≤ |z| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hb)
  let K := (-b⁻¹) • H
  let K' := (-b⁻¹) • H'
  have hK (x y : Site R R) : |K x y| ≤ δ * Real.exp (-v * siteDist x y) :=
    (habs _).trans (hH.entry x y)
  have hK' (x y : Site R' R') : |K' x y| ≤ δ * Real.exp (-v * siteDist x y) :=
    (habs _).trans (hH'.entry x y)
  have htrK (x y z : Site R' R') : K' (x + z) (y + z) = K' x y := by
    simp only [K', Matrix.smul_apply, htr]
  have hmatch (s : ℕ) (x y : Site R R) (hx : Margin s x) (hy : Margin s y) :
      |K x y - K' (moveSite R' x) (moveSite R' y)| ≤ Γh * δ * Real.exp (-v * s / 3) := by
    have h3 := hcmp n R R' hn (by omega) F F' H H' hH.inv hH'.inv hH.scalar hH'.scalar
      hH.symm hH'.symm δ v hδ hj hj' hv.le hinc s x y hx hy
    simp only [K, K', Matrix.smul_apply, smul_eq_mul, ← mul_sub]
    exact (habs _).trans h3
  have hcomp := fold_compare hv hR hRR K K' htrK hδ (mul_nonneg hΓh.le hδ) hK hK' hmatch x y
  have hfold : planeFold R (convKer (laplaceForm + row K')) =
      lap R + planeFold R (convKer (row K')) := by
    rw [planeFold_add R _ _ laplaceForm_support (row_support hR' K')]
    rfl
  have he : (lap R + K) x y - planeFold R (convKer (laplaceForm + row K')) x y =
      K x y - planeFold R (convKer (row K')) x y := by
    rw [hfold, Matrix.add_apply, Matrix.add_apply, add_sub_add_left_eq_sub]
  change |(lap R + K) x y - planeFold R (convKer (laplaceForm + row K')) x y| ≤ _
  rw [he]
  refine hcomp.trans ?_
  have hGe : Real.exp v * (Γh * δ + 2 * δ) + δ * stepSum (v / 2) =
      δ * (Real.exp v * (Γh + 2) + stepSum (v / 2)) := by ring
  rw [hGe]
  have hr0 : (0 : ℝ) ≤ siteDist x y := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cutDistance x := Nat.cast_nonneg _
  have hexp : Real.exp (-(v / 16) * (siteDist x y + cutDistance x)) ≤
      Real.exp (-α * cutDistance x) * Real.exp (-cK * siteDist x y) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right hα hc0
    have h2 := mul_le_mul_of_nonneg_right hcK hr0
    linarith only [h1, h2]
  have hAE : 0 ≤ A * E / L :=
    (mul_nonneg hδ (by positivity : 0 ≤ Real.exp v * (Γh + 2) + stepSum (v / 2))).trans hsmall
  have hw : E * Real.exp (-α * cutDistance x) ≤ stripWeight L α E x :=
    le_add_of_nonneg_left (Real.exp_nonneg _)
  refine (mul_le_mul hsmall hexp (Real.exp_nonneg _) hAE).trans ?_
  have e : A * E / L * (Real.exp (-α * cutDistance x) * Real.exp (-cK * siteDist x y)) =
      A / L * (E * Real.exp (-α * cutDistance x)) * Real.exp (-cK * siteDist x y) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (div_nonneg hA (Nat.cast_nonneg _))) (Real.exp_nonneg _)

end SigmaModel.CompactInitialGrid
