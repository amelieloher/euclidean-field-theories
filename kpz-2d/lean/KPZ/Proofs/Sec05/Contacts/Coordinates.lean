module

public import KPZ.Proofs.Sec05.Contacts.Conjugation
public import KPZ.Proofs.Sec05.Contacts.Comparison
import Mathlib.Algebra.BigOperators.Option

/-!
# Indexing the contact coordinates

The two distinguished planes are indexed by the two added options.
This identifies the product diffusion used for heat comparison with the
slices in the fixed statement.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

public abbrev ContactIndex (k : ℕ) := Option (Option (Fin k))

@[expose] public def fromContactPi {k : ℕ} (x : ContactIndex k → Plane) : Position k :=
  ((fun j => x (some (some j))), x none, x (some none))

@[expose] public def toContactPi {k : ℕ} (x : Position k) : ContactIndex k → Plane
  | none => x.2.1
  | some none => x.2.2
  | some (some j) => x.1 j

@[simp] public theorem to_fromContactPi {k : ℕ} (x : ContactIndex k → Plane) :
    toContactPi (fromContactPi x) = x := by
  funext j
  rcases j with _ | (_ | j) <;> rfl

@[simp] public theorem from_toContactPi {k : ℕ} (x : Position k) :
    fromContactPi (toContactPi x) = x := rfl

@[expose] public noncomputable def contactRates {k : ℕ} (i : ℕ) : ContactIndex k → ℝ
  | none | some none => 1
  | some (some j) => if (j : ℕ) < i then 1 / 4 else 1 / 2

public theorem contactRates_mem {k : ℕ} (i : ℕ) (j : ContactIndex k) :
    contactRates i j ∈ Icc (1 / 4 : ℝ) 1 := by
  rcases j with _ | (_ | j)
  · norm_num [contactRates]
  · norm_num [contactRates]
  · change (if (j : ℕ) < i then (1 / 4 : ℝ) else 1 / 2) ∈ Icc _ _
    split <;> norm_num

@[expose] public noncomputable def contactField {k : ℕ} (χ : Plane → ℝ)
    (x : ContactIndex k → Plane) : ContactIndex k → Plane
  | none => (2 / χ (x none)) • gradient χ (x none)
  | some none => (2 / χ (x (some none))) • gradient χ (x (some none))
  | some (some _) => 0

public theorem contactPi_diffusion_eq {k : ℕ} (i : ℕ)
    (f : Position k → ℝ) (x : ContactIndex k → Plane) :
    contactPiDiffusion (contactRates i) (f ∘ fromContactPi) x =
      contactDiffusion i f (fromContactPi x) := by
  let p := fromContactPi x
  have h₁ (z : Plane) : fromContactPi (Function.update x none z) = (p.1, z, p.2.2) := by
    simp [p, fromContactPi]
  have h₂ (z : Plane) : fromContactPi (Function.update x (some none) z) = (p.1, p.2.1, z) := by
    simp [p, fromContactPi]
  have h₃ (j : Fin k) (z : Plane) :
      fromContactPi (Function.update x (some (some j)) z) = (Function.update p.1 j z, p.2) := by
    unfold fromContactPi p
    have h : (fun i : Fin k => Function.update x (some (some j)) z (some (some i))) =
        Function.update (fun i : Fin k => x (some (some i))) j z := by
      funext i
      by_cases hi : i = j
      · subst i
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hi,
          Function.update_of_ne (show some (some i) ≠ some (some j) from fun he => hi (by simpa using he))]
    simp only [h, Function.update_of_ne (show (none : ContactIndex k) ≠ some (some j) by simp),
      Function.update_of_ne (show (some none : ContactIndex k) ≠ some (some j) by simp)]
    rfl
  unfold contactPiDiffusion contactDiffusion
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [contactRates, Function.comp_apply, h₁, h₂, h₃, one_mul]
  change Δ (fun z => f (p.1, z, p.2.2)) p.2.1 +
    (Δ (fun z => f (p.1, p.2.1, z)) p.2.2 +
     ∑ j : Fin k, _ ) = _
  ac_rfl

private theorem contactPi_drift_eq {k : ℕ} (χ : Plane → ℝ)
    (f : Position k → ℝ) (x : ContactIndex k → Plane) :
    contactPiDrift (contactField χ x) (f ∘ fromContactPi) x =
      contactDrift χ f (fromContactPi x) := by
  let p := fromContactPi x
  have h₁ (z : Plane) : fromContactPi (Function.update x none z) = (p.1, z, p.2.2) := by
    simp [p, fromContactPi]
  have h₂ (z : Plane) : fromContactPi (Function.update x (some none) z) = (p.1, p.2.1, z) := by
    simp [p, fromContactPi]
  unfold contactPiDrift contactDrift
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [contactField, Function.comp_apply, h₁, h₂, real_inner_smul_left,
    inner_zero_left, Finset.sum_const_zero, add_zero]
  rfl

private theorem toContactPi_smooth (k : ℕ) : ContDiff ℝ 2 (toContactPi (k := k)) := by
  apply contDiff_pi.mpr
  intro j
  rcases j with _ | (_ | j) <;> simp only [toContactPi] <;> fun_prop

public theorem fromContactPi_smooth (k : ℕ) : ContDiff ℝ 2 (fromContactPi (k := k)) := by
  unfold fromContactPi
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ContactIndex k => Plane) (some (some j))).contDiff
  · fun_prop

/-- Product of the two profiles in the coordinate representation. -/
@[expose] public noncomputable def contactPiWeight {k : ℕ} (χ : Plane → ℝ)
    (x : ContactIndex k → Plane) : ℝ := χ (x none) * χ (x (some none))

/-- The ground state identity in the product coordinates. -/
public theorem contactPi_conjugation {k : ℕ} (i : ℕ) {χ : Plane → ℝ}
    (hχ : ContDiff ℝ 2 χ) {F : (ContactIndex k → Plane) → ℝ} {x : ContactIndex k → Plane}
    (hF : ContDiffAt ℝ 2 F x) (h₁ : χ (x none) ≠ 0) (h₂ : χ (x (some none)) ≠ 0)
    (w : Plane → ℝ)
    (hw₁ : Δ χ (x none) + w (x none) * χ (x none) = 0)
    (hw₂ : Δ χ (x (some none)) + w (x (some none)) * χ (x (some none)) = 0) :
    contactPiDiffusion (contactRates i) (fun y => contactPiWeight χ y * F y) x +
      (w (x none) + w (x (some none))) * (contactPiWeight χ x * F x) =
      contactPiWeight χ x * (contactPiDiffusion (contactRates i) F x +
        contactPiDrift (contactField χ x) F x) := by
  let f := F ∘ toContactPi
  let p := fromContactPi x
  have hf : ContDiffAt ℝ 2 f p := by
    have hh : ContDiffAt ℝ 2 F (toContactPi p) := by simpa only [p, to_fromContactPi] using hF
    exact hh.comp p (toContactPi_smooth k).contDiffAt
  have h := contact_conjugation i hχ hf h₁ h₂ w hw₁ hw₂
  have he : f ∘ fromContactPi = F := by
    funext y
    simp only [f, Function.comp_apply, to_fromContactPi]
  have hw : (fun q => contactWeight χ q * f q) ∘ fromContactPi =
      fun y => contactPiWeight χ y * F y := by
    funext y
    simp only [f, Function.comp_apply, to_fromContactPi]
    rfl
  have hp : f p = F x := by simp only [f, p, Function.comp_apply, to_fromContactPi]
  have hL : contactPiDiffusion (contactRates i) (fun y => contactPiWeight χ y * F y) x =
      contactDiffusion i (fun q => contactWeight χ q * f q) p := by
    rw [← hw, contactPi_diffusion_eq]
  have hR : contactPiDiffusion (contactRates i) F x + contactPiDrift (contactField χ x) F x =
      contactDiffusion i f p + contactDrift χ f p := by
    rw [← he, contactPi_diffusion_eq, contactPi_drift_eq]
  rw [hL, hR, ← hp]
  exact h

private theorem score_inner_bound {χ : Plane → ℝ} {z : Plane} (hp : 0 < χ z)
    (hg : ‖z‖ * ‖gradient χ z‖ ≤ χ z / 4) :
    |⟪(2 / χ z) • gradient χ z, z⟫| ≤ 1 / 2 := by
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / χ z)]
  have hh' : ‖gradient χ z‖ * ‖z‖ ≤ χ z / 4 := by rwa [mul_comm]
  have he := (abs_real_inner_le_norm (gradient χ z) z).trans hh'
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 / χ z)
  have h := hh.trans_eq (show 2 / χ z * (χ z / 4) = 1 / 2 by field_simp [hp.ne']; ring)
  exact h

/-- The radial drift bound controls the two Gaussian derivatives and the quadratic barrier. -/
public theorem contactField_bounds {k : ℕ} (i : ℕ) {χ : Plane → ℝ}
    (hχ : ∀ z : Plane, ‖z‖ < 1 → 0 < χ z ∧ ‖z‖ * ‖gradient χ z‖ ≤ χ z / 4)
    {x : ContactIndex k → Plane} (hx : x ∈ contactPiOpen (1 / 2)) :
    -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • contactField χ x none, x none⟫ ∧
    -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • contactField χ x (some none), x (some none)⟫ ∧
    (∑ j, (4 * contactRates i j + 2 * ⟪contactField χ x j, x j⟫)) ≤ 2 * (k : ℝ) + 10 := by
  have hlt (j : ContactIndex k) := (contactPiOpen_mem.mp hx j).trans (by norm_num : (1 / 2 : ℝ) < 1)
  have get (j : ContactIndex k) := abs_le.mp (score_inner_bound (hχ (x j) (hlt j)).1 (hχ (x j) (hlt j)).2)
  have h₁ : -(1 / 2 : ℝ) ≤ ⟪contactField χ x none, x none⟫ ∧
      ⟪contactField χ x none, x none⟫ ≤ 1 / 2 := get none
  have h₂ : -(1 / 2 : ℝ) ≤ ⟪contactField χ x (some none), x (some none)⟫ ∧
      ⟪contactField χ x (some none), x (some none)⟫ ≤ 1 / 2 := get (some none)
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_left]
    linarith only [h₁.1]
  · rw [real_inner_smul_left]
    linarith only [h₂.1]
  · rw [Fintype.sum_option, Fintype.sum_option]
    have hn : (∑ j : Fin k, (4 * contactRates i (some (some j)) +
        2 * ⟪contactField χ x (some (some j)), x (some (some j))⟫)) ≤ 2 * (k : ℝ) := by
      calc
        _ ≤ ∑ _j : Fin k, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
          change 4 * (if (j : ℕ) < i then (1 / 4 : ℝ) else 1 / 2) + 2 * ⟪(0 : Plane), _⟫ ≤ 2
          split <;> norm_num
        _ = _ := by simp [mul_comm]
    change 4 * 1 + 2 * ⟪contactField χ x none, x none⟫ +
      (4 * 1 + 2 * ⟪contactField χ x (some none), x (some none)⟫ + _) ≤ _
    linarith only [h₁.2, h₂.2, hn]

end KPZ.Contacts
