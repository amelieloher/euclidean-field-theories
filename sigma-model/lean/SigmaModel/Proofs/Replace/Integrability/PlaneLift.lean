module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Zero extension from a square torus to the plane, P2:L1351–1358. -/

public section

namespace SigmaModel.Replace.Integrability

open SigmaModel.Bg.PathGeometry

noncomputable section

private def project {R : ℕ} (x : Site R R) (z : Site 0 0) : Site R R :=
  x + (Int.cast (R := ZMod R) z.1, Int.cast (R := ZMod R) z.2)

private def lift {R : ℕ} (x y : Site R R) : Site 0 0 :=
  ((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs)

private theorem project_lift {R : ℕ} (x y : Site R R) :
    project x (lift x y) = y := by
  ext <;> simp [project, lift, ZMod.coe_valMinAbs, add_sub_cancel]

private theorem lift_project {R : ℕ} (x : Site R R) (z : Site 0 0)
    (h₁ : 2 * z.1.natAbs < R) (h₂ : 2 * z.2.natAbs < R) :
    lift x (project x z) = z := by
  have hc (a : ℤ) (h : 2 * a.natAbs < R) : (a : ZMod R).valMinAbs = a :=
    centered_cast a (Or.inr ⟨by omega, by omega⟩)
  apply Prod.ext
  · simp only [lift, project, Prod.fst_add, add_sub_cancel_left]
    exact hc _ h₁
  · simp only [lift, project, Prod.snd_add, add_sub_cancel_left]
    exact hc _ h₂

private theorem project_step {R : ℕ} (x : Site R R) (z : Site 0 0) (i : Fin 2) :
    project x (z + step 0 0 i) = project x z + step R R i := by
  fin_cases i <;> apply Prod.ext <;> simp [project, step, add_assoc]
  · let a : ℤ := z.1
    change Int.cast (R := ZMod R) (a + 1) = Int.cast a + 1
    rw [Int.cast_add, Int.cast_one]
  · let a : ℤ := z.2
    change Int.cast (R := ZMod R) (a + 1) = Int.cast a + 1
    rw [Int.cast_add, Int.cast_one]

private theorem lift_step {R : ℕ} (x y : Site R R) (i : Fin 2) (r : ℕ)
    (hR : 2 * (r + 1) < R)
    (h : (lift x y).1.natAbs ≤ r ∧ (lift x y).2.natAbs ≤ r) :
    lift x (y + step R R i) = lift x y + step 0 0 i := by
  have he : project x (lift x y + step 0 0 i) = y + step R R i := by
    rw [project_step, project_lift]
  rw [← he]
  have h₁ : 2 * ((lift x y + step 0 0 i).1).natAbs < R := by
    fin_cases i <;> simp [step] <;> omega
  have h₂ : 2 * ((lift x y + step 0 0 i).2).natAbs < R := by
    fin_cases i <;> simp [step] <;> omega
  exact lift_project x _ h₁ h₂


private theorem lift_step_of_tip {R : ℕ} (x y : Site R R) (i : Fin 2) (r : ℕ)
    (hR : 2 * (r + 1) < R)
    (h : (lift x (y + step R R i)).1.natAbs ≤ r ∧
      (lift x (y + step R R i)).2.natAbs ≤ r) :
    lift x (y + step R R i) = lift x y + step 0 0 i := by
  let z := lift x (y + step R R i) - step 0 0 i
  have he : project x z = y := by
    apply add_right_cancel (b := step R R i)
    rw [← project_step, show z + step 0 0 i = lift x (y + step R R i) by
      simp [z], project_lift]
  have h₁ : 2 * z.1.natAbs < R := by
    fin_cases i <;> simp [z, step] at h ⊢ <;> omega
  have h₂ : 2 * z.2.natAbs < R := by
    fin_cases i <;> simp [z, step] at h ⊢ <;> omega
  have hl := lift_project x z h₁ h₂
  rw [he] at hl
  rw [hl]
  simp [z]

private def extendPlane {R : ℕ} {V : Type*} [Zero V] (x : Site R R)
    (φ : Site R R → V) (z : Site 0 0) : V :=
  if lift x (project x z) = z then φ (project x z) else 0

private theorem extend_lift {R : ℕ} {V : Type*} [Zero V] (x : Site R R)
    (φ : Site R R → V) (y : Site R R) :
    extendPlane x φ (lift x y) = φ y := by
  simp [extendPlane, project_lift]

private theorem extend_diff {R : ℕ} {V : Type*} [AddGroup V] (x : Site R R)
    (φ : Site R R → V) (r : ℕ) (hR : 2 * (r + 1) < R)
    (hs : ∀ y, φ y ≠ 0 → (lift x y).1.natAbs ≤ r ∧ (lift x y).2.natAbs ≤ r)
    (z : Site 0 0) (i : Fin 2) :
    extendPlane x φ (z + step 0 0 i) - extendPlane x φ z =
    if lift x (project x z) = z then
      φ (project x z + step R R i) - φ (project x z) else 0 := by
  simp only [extendPlane, project_step]
  by_cases h₀ : φ (project x z) = 0
  · by_cases h₁ : φ (project x z + step R R i) = 0
    · simp [h₀, h₁]
    · simp only [lift_step_of_tip x _ i r hR (hs _ h₁), add_right_cancel_iff]
      split <;> simp
  · simp only [lift_step x _ i r hR (hs _ h₀), add_right_cancel_iff]
    split <;> simp


private theorem tsum_of_extension {A D : Type*} [Fintype A] [DecidableEq D]
    (f : A → D) (g : D → A) (hg : Function.LeftInverse g f)
    (a : A → ℝ) :
    (∑' z, if f (g z) = z then a (g z) else 0) = ∑ y, a y := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image f)]
  · rw [Finset.sum_image hg.injective.injOn]
    apply Finset.sum_congr rfl
    intro y _
    rw [hg y]
    simp
  · intro z hz
    apply ite_eq_right
    intro he
    exact hz (Finset.mem_image.mpr ⟨g z, Finset.mem_univ _, he⟩)

/-- A field supported in a square of radius r admits a plane extension preserving
all positive counting moments and the squared differences. -/
theorem exists_plane_extension {V : Type*} [SeminormedAddCommGroup V]
    {R : ℕ} [NeZero R] (x : Site R R) (φ : Site R R → V) (r : ℕ) (hR : 2 * (r + 1) < R)
    (hs : ∀ y, φ y ≠ 0 →
      (y.1 - x.1).valMinAbs.natAbs ≤ r ∧ (y.2 - x.2).valMinAbs.natAbs ≤ r) :
    ∃ ψ : Site 0 0 → V, Function.HasFiniteSupport ψ ∧
      (∀ j : ℕ, 0 < j → (∑' y, ‖ψ y‖ ^ j) = ∑ y, ‖φ y‖ ^ j) ∧
      (∑' e : Bond 0, ‖ψ e.tip - ψ e.1‖ ^ 2) =
        ∑ e : Bond R, ‖φ e.tip - φ e.1‖ ^ 2 := by
  classical
  refine ⟨extendPlane x φ, ?_, ?_, ?_⟩
  · apply (Finset.univ.image (lift x)).finite_toSet.subset
    intro z hz
    change extendPlane x φ z ≠ 0 at hz
    have he : lift x (project x z) = z := by
      by_contra hn
      exact hz (ite_eq_right hn)
    exact Finset.mem_image.mpr ⟨project x z, Finset.mem_univ _, he⟩
  · intro j hj
    calc
      _ = ∑' z, if lift x (project x z) = z then ‖φ (project x z)‖ ^ j else 0 := by
        apply tsum_congr
        intro z
        unfold extendPlane
        split <;> simp [Nat.ne_of_gt hj]
      _ = _ := by
        convert tsum_of_extension (lift x) (project x) (project_lift x)
          (fun y => ‖φ y‖ ^ j) using 1
  · let f : Bond R → Bond 0 := fun e => (lift x e.1, e.2)
    let g : Bond 0 → Bond R := fun e => (project x e.1, e.2)
    have hg : Function.LeftInverse g f := fun e => Prod.ext (project_lift x _) rfl
    calc
      _ = ∑' e : Bond 0, if f (g e) = e then ‖φ (g e).tip - φ (g e).1‖ ^ 2
          else 0 := by
        apply tsum_congr
        rintro ⟨z, i⟩
        simp only [Bond.tip]
        rw [extend_diff x φ r hR hs]
        have he : f (g (z,i)) = (z,i) ↔ lift x (project x z) = z := by
          simp [f, g]
        simp only [he]
        split <;> simp [g]
      _ = _ := by
        convert tsum_of_extension f g hg (fun e => ‖φ e.tip - φ e.1‖ ^ 2) using 1
