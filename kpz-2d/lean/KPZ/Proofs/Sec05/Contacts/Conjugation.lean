module

public import KPZ.Statements.Sec05.Contacts
import KPZ.Proofs.Sec05.Contacts.Laplacian

/-!
# Ground state conjugation for two contacts

Multiplying by the product of the two disk profiles changes the two drift
Laplacians to Laplacians with potentials. The ordinary particle terms commute
with this multiplication. This is the identity in the proof of Lemma 5.7.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

public abbrev Position (k : ℕ) := (Fin k → Plane) × Plane × Plane

/-- The free diffusion in the ordinary coordinates and the two contact coordinates. -/
@[expose] public noncomputable def contactDiffusion {k : ℕ} (i : ℕ)
    (F : Position k → ℝ) (p : Position k) : ℝ :=
  (∑ j : Fin k, (if (j : ℕ) < i then (1 / 4 : ℝ) else 1 / 2) *
    Δ (fun y : Plane => F (Function.update p.1 j y, p.2)) (p.1 j)) +
  Δ (fun z : Plane => F (p.1, z, p.2.2)) p.2.1 +
  Δ (fun z : Plane => F (p.1, p.2.1, z)) p.2.2

/-- The first-order terms after division by the two profiles. -/
@[expose] public noncomputable def contactDrift {k : ℕ} (χ : Plane → ℝ)
    (F : Position k → ℝ) (p : Position k) : ℝ :=
  2 / χ p.2.1 * ⟪gradient χ p.2.1, gradient (fun z : Plane => F (p.1, z, p.2.2)) p.2.1⟫ +
  2 / χ p.2.2 * ⟪gradient χ p.2.2, gradient (fun z : Plane => F (p.1, p.2.1, z)) p.2.2⟫

/-- Product of the two profiles at the relative positions. -/
@[expose] public noncomputable def contactWeight {k : ℕ} (χ : Plane → ℝ) (p : Position k) : ℝ :=
  χ p.2.1 * χ p.2.2

private theorem update_eq {k : ℕ} (p : Fin k → Plane) (j : Fin k) :
    Function.update p j (p j) = p := Function.update_eq_self j p

private theorem contDiffAt_update {k : ℕ} (p : Fin k → Plane) (j : Fin k) (x : Plane) :
    ContDiffAt ℝ 2 (fun y => Function.update p j y) x := by
  apply (contDiffAt_pi.mpr _)
  intro j'
  by_cases h : j' = j
  · subst j'
    simp only [Function.update_self]
    fun_prop
  · simpa only [Function.update_of_ne h] using
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Plane => p j') x)

private theorem ordinary_slice {k : ℕ} {F : Position k → ℝ} {p : Position k}
    (hF : ContDiffAt ℝ 2 F p) (j : Fin k) :
    ContDiffAt ℝ 2 (fun y => F (Function.update p.1 j y, p.2)) (p.1 j) := by
  have hh := (contDiffAt_update p.1 j (p.1 j)).prodMk
    (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Plane => p.2) (p.1 j))
  have he : (Function.update p.1 j (p.1 j), p.2) = p := by simp only [update_eq, Prod.eta]
  exact ((he.symm ▸ hF).comp (p.1 j) hh : ContDiffAt ℝ 2
    (F ∘ fun y => (Function.update p.1 j y, p.2)) (p.1 j))

private theorem first_slice {k : ℕ} {F : Position k → ℝ} {p : Position k}
    (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun z => F (p.1, z, p.2.2)) p.2.1 := by
  have hh : ContDiffAt ℝ 2 (fun z : Plane => (p.1, z, p.2.2)) p.2.1 := by fun_prop
  have he : (p.1, p.2.1, p.2.2) = p := by simp only [Prod.eta]
  exact ((he.symm ▸ hF).comp p.2.1 hh : ContDiffAt ℝ 2
    (F ∘ fun z => (p.1, z, p.2.2)) p.2.1)

private theorem second_slice {k : ℕ} {F : Position k → ℝ} {p : Position k}
    (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun z => F (p.1, p.2.1, z)) p.2.2 := by
  have hh : ContDiffAt ℝ 2 (fun z : Plane => (p.1, p.2.1, z)) p.2.2 := by fun_prop
  have he : (p.1, p.2.1, p.2.2) = p := by simp only [Prod.eta]
  exact ((he.symm ▸ hF).comp p.2.2 hh : ContDiffAt ℝ 2
    (F ∘ fun z => (p.1, p.2.1, z)) p.2.2)

private theorem laplacian_const_mul {f : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    Δ (fun y => c * f y) x = c * Δ f x := laplacian_smul c hf

private theorem conjugation_algebra {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (S G w w' l l' b b' : ℝ) :
    (x * y) * S + y * (-(w * x) * G + 2 * b + x * l) +
      x * (-(w' * y) * G + 2 * b' + y * l') + (w + w') * ((x * y) * G) =
      (x * y) * (S + l + l' + (2 / x * b + 2 / y * b')) := by
  field_simp
  ring

/-- Slice-wise application of the Laplacian product rule. -/
public theorem contact_conjugation {k : ℕ} (i : ℕ) {χ : Plane → ℝ}
    (hχ : ContDiff ℝ 2 χ) {F : Position k → ℝ} {p : Position k}
    (hF : ContDiffAt ℝ 2 F p)
    (h₁ : χ p.2.1 ≠ 0) (h₂ : χ p.2.2 ≠ 0)
    (w : Plane → ℝ)
    (hw₁ : Δ χ p.2.1 + w p.2.1 * χ p.2.1 = 0)
    (hw₂ : Δ χ p.2.2 + w p.2.2 * χ p.2.2 = 0) :
    contactDiffusion i (fun q => contactWeight χ q * F q) p +
      (w p.2.1 + w p.2.2) * (contactWeight χ p * F p) =
      contactWeight χ p * (contactDiffusion i F p + contactDrift χ F p) := by
  let c₁ := χ p.2.1
  let c₂ := χ p.2.2
  have hy (j : Fin k) :
      Δ (fun y : Plane => contactWeight χ (Function.update p.1 j y, p.2) *
        F (Function.update p.1 j y, p.2)) (p.1 j) =
      (c₁ * c₂) * Δ (fun y : Plane => F (Function.update p.1 j y, p.2)) (p.1 j) := by
    simp only [contactWeight]
    exact laplacian_const_mul (ordinary_slice hF j) (c₁ * c₂)
  let f₁ := fun z : Plane => F (p.1, z, p.2.2)
  let f₂ := fun z : Plane => F (p.1, p.2.1, z)
  have he₁ : (fun z : Plane => contactWeight χ (p.1, z, p.2.2) * f₁ z) =
      fun z => c₂ * (χ z * f₁ z) := by
    funext z
    dsimp [contactWeight, c₂]
    ring
  have he₂ : (fun z : Plane => contactWeight χ (p.1, p.2.1, z) * f₂ z) =
      fun z => c₁ * (χ z * f₂ z) := by
    funext z
    dsimp [contactWeight, c₁]
    ring
  have hf₁ : ContDiffAt ℝ 2 f₁ p.2.1 := first_slice hF
  have hf₂ : ContDiffAt ℝ 2 f₂ p.2.2 := second_slice hF
  have hl₁ := laplacian_const_mul (hχ.contDiffAt.mul hf₁) c₂
  have hl₂ := laplacian_const_mul (hχ.contDiffAt.mul hf₂) c₁
  have hh₁ := contact_laplacian_mul (hχ.contDiffAt (x := p.2.1)) hf₁
  have hh₂ := contact_laplacian_mul (hχ.contDiffAt (x := p.2.2)) hf₂
  let α (j : Fin k) := if (j : ℕ) < i then (1 / 4 : ℝ) else 1 / 2
  let L (j : Fin k) := Δ (fun y : Plane => F (Function.update p.1 j y, p.2)) (p.1 j)
  let S := ∑ j : Fin k, α j * L j
  have hyS :
      (∑ j : Fin k, α j * Δ (fun y : Plane =>
        contactWeight χ (Function.update p.1 j y, p.2) * F (Function.update p.1 j y, p.2))
        (p.1 j)) = (c₁ * c₂) * S := by
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hy j]
    exact mul_left_comm _ _ _
  unfold contactDiffusion contactDrift
  change (∑ j : Fin k, α j * _) +
    Δ (fun z => contactWeight χ (p.1, z, p.2.2) * f₁ z) p.2.1 +
    Δ (fun z => contactWeight χ (p.1, p.2.1, z) * f₂ z) p.2.2 + _ =
    (c₁ * c₂) * (S + Δ f₁ p.2.1 + Δ f₂ p.2.2 + _)
  rw [hyS, he₁, he₂, hl₁, hl₂, hh₁, hh₂, eq_neg_of_add_eq_zero_left hw₁, eq_neg_of_add_eq_zero_left hw₂]
  exact conjugation_algebra h₁ h₂ S (F p) (w p.2.1) (w p.2.2) _ _ _ _

end KPZ.Contacts
