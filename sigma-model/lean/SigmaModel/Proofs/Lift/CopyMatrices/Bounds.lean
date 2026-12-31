module

public import SigmaModel.Proofs.Lift.CopyMatrices.Geometry

/-!
# Backwards gradient and value majorants

One-step contraction, endpoint differences, and the geometric sum in L4158–L4162.
-/

@[expose] public section

namespace SigmaModel.LiftCopyProof

open scoped Matrix

noncomputable section

variable {X : TorusChain} {n L k : ℕ}

open Classical in
/-- The scalar unit mass at a site. -/
def unitMass {G : Type} (x y : G) : ℝ := if x = y then 1 else 0

theorem unitMass_nonneg {G : Type} (x y : G) : 0 ≤ unitMass x y := by
  classical
  by_cases h : x = y <;> simp [unitMass, h]

theorem unitMass_sum {G : Type} [Fintype G] (x : G) : ∑ y, unitMass x y = 1 := by
  classical
  simp [unitMass]

theorem unitMass_equiv {G : Type} (e : G ≃ G) (x y : G) :
    unitMass (e x) (e y) = unitMass x y := by
  classical
  simp [unitMass, e.injective.eq_iff]

/-- A backwards field with terminal site mass at most one. -/
structure Field (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n) (k : ℕ) where
  q : ∀ j, Config (X.Grp j) n
  B : ∀ j, LiftLabel (X.Grp j) n → ℝ
  y : X.Grp k
  rel : ∀ j < k, B j = U j (q j) (q (j+1)) *ᵥ B (j+1)
  terminal : ∀ x, ‖liftAtSite (B k) x‖ ≤ unitMass x y

namespace Field

variable {U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n}

def site (F : Field U k) (j : ℕ) (x : X.Grp j) := liftAtSite (F.B j) x

def grad (F : Field U k) (j : ℕ) (e : EdgeOf (X.Grp j)) : ℝ :=
  ‖F.site j (e.1 + (X.per j).step e.2) - F.site j e.1‖

end Field

/-- Simultaneous deterministic bounds for field values and edge differences. -/
structure Bounds (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n)
    (L k j : ℕ) (r s : ℝ) where
  site : RowBound (siteShift X L k j) (siteShift X L k k) r
  grad : RowBound (edgeShift X L k j) (siteShift X L k k) s
  site_le : ∀ (F : Field U k) x, ‖F.site j x‖ ≤ site.val x F.y
  grad_le : ∀ (F : Field U k) e, F.grad j e ≤ grad.val e F.y

/-- The backwards field starts from a point mass; each edge uses its two endpoints. -/
def baseBounds (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n) (L k : ℕ) :
    Bounds U L k k 1 2 where
  site :=
    { val := unitMass
      nonneg := unitMass_nonneg
      row x := (unitMass_sum x).le
      cov z := unitMass_equiv (siteShift X L k k z) }
  grad :=
    { val := fun e y => unitMass (e.1+(X.per k).step e.2) y + unitMass e.1 y
      nonneg := fun _ _ => add_nonneg (unitMass_nonneg ..) (unitMass_nonneg ..)
      row := by intro e; rw [Finset.sum_add_distrib, unitMass_sum, unitMass_sum]; norm_num
      cov := by
        intro z e y
        simp only [edgeShift_apply, siteShift_apply]
        rw [add_right_comm e.1]
        exact congrArg₂ (· + ·)
          (unitMass_equiv (siteShift X L k k z) (e.1+(X.per k).step e.2) y)
          (unitMass_equiv (siteShift X L k k z) e.1 y) }
  site_le F x := F.terminal x
  grad_le F e := (norm_sub_le _ _).trans (add_le_add (F.terminal _) (F.terminal _))

/-- One-step gradient and copy-error majorants, expressed in terminal units. -/
structure StepBounds (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n)
    (φ : ℝ → ℝ) (L k j : ℕ) (ρ H₀ : ℝ) where
  J : RowBound (edgeShift X L k j) (edgeShift X L k (j+1)) ρ
  H : RowBound (siteShift X L k j) (edgeShift X L k (j+1)) H₀
  grad_le : ∀ (F : Field U k) e, F.grad j e ≤ ∑ f, J.val e f * F.grad (j+1) f
  err_le : ∀ (F : Field U k) x,
    ‖F.site j x - F.site (j+1) ((X.per j).blockOf (ordinaryGrid φ L) (X.per (j+1)) x)‖ ≤
      ∑ f, H.val x f * F.grad (j+1) f

theorem stepBounds_exists {U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n}
    {φ : ℝ → ℝ} {j : ℕ} {ρ H₀ : ℝ} (hj : j < k)
    (h : LiftStepMajorized X (ordinaryGrid φ L) j (U j) ρ H₀) :
    Nonempty (StepBounds U φ L k j ρ H₀) := by
  obtain ⟨J,H,hJ,hH,rJ,rH,cJ,cH,hact⟩ := h
  refine ⟨⟨⟨J,hJ,rJ,?_⟩,⟨H,hH,rH,?_⟩,?_,?_⟩⟩
  · intro z e f
    simpa only [edgeShift_apply, siteShift_apply, shift_scale (φ := φ) hj z] using
      cJ e f (L^(k-(j+1)) • z)
  · intro z x f
    simpa only [edgeShift_apply, siteShift_apply, shift_scale (φ := φ) hj z] using
      cH x f (L^(k-(j+1)) • z)
  · intro F e
    have hw := (hact (F.q j) (F.q (j+1)) (F.B (j+1))).1 e
    simpa only [Field.grad, Field.site, liftSpatialGrad, ← F.rel j hj] using hw
  · intro F x
    have hw := (hact (F.q j) (F.q (j+1)) (F.B (j+1))).2 x
    simpa only [Field.grad, Field.site, liftSpatialGrad, ← F.rel j hj] using hw

namespace Bounds

variable {U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n}
  {φ : ℝ → ℝ} {j : ℕ} {ρ H₀ r s : ℝ}

/-- The error of the first step, propagated to terminal sites. -/
theorem error_le (S : StepBounds U φ L k j ρ H₀)
    (P : Bounds U L k (j+1) r s) (hs : 0 ≤ s) (F : Field U k) (x : X.Grp j) :
    ‖F.site j x - F.site (j+1) ((X.per j).blockOf (ordinaryGrid φ L) (X.per (j+1)) x)‖ ≤
      (S.H.mul P.grad hs).val x F.y := by
  exact (S.err_le F x).trans (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (P.grad_le F f) (S.H.nonneg x f))

/-- Adjoin a fine level to the field and retain the propagated copy error. -/
def extend (hL : 0 < L)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) k) (hj : j < k)
    (S : StepBounds U φ L k j ρ H₀) (P : Bounds U L k (j+1) r s) (hs : 0 ≤ s) :
    Bounds U L k j (r + H₀*s) (ρ*s) where
  site := (pullParent hL hX hj P.site).add (S.H.mul P.grad hs)
  grad := S.J.mul P.grad hs
  site_le F x := by
    let p := (X.per j).blockOf (ordinaryGrid φ L) (X.per (j+1)) x
    have h' : ‖F.site j x‖ ≤ ‖F.site j x - F.site (j+1) p‖ + ‖F.site (j+1) p‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F.site j x - F.site (j+1) p)
        (F.site (j+1) p)
    exact h'.trans (by
      rw [add_comm]
      exact add_le_add (P.site_le F p) (error_le S P hs F x))
  grad_le F e := (S.grad_le F e).trans (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (P.grad_le F f) (S.J.nonneg e f))

end Bounds

/-- The finite geometric row budget at depth d. -/
def budget (ρ H₀ : ℝ) (d : ℕ) : ℝ :=
  1 + (2*H₀)/(1-ρ)*(1-ρ^d)

theorem budget_succ {ρ H₀ : ℝ} (hρ : ρ < 1) (d : ℕ) :
    budget ρ H₀ (d+1) = budget ρ H₀ d + H₀*(2*ρ^d) := by
  unfold budget
  rw [pow_succ]
  field_simp [ne_of_gt (sub_pos.mpr hρ)]
  ring

theorem budget_le {ρ H₀ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH : 0 ≤ H₀) (d : ℕ) :
    budget ρ H₀ d ≤ 1 + (2*H₀)/(1-ρ) := by
  unfold budget
  have ha : 0 ≤ (2*H₀)/(1-ρ) := by positivity
  nlinarith [mul_nonneg ha (pow_nonneg hρ d)]

/-- The backwards induction of L4158–L4162. -/
theorem bounds_exists {U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j+1)) n}
    {φ : ℝ → ℝ} {i : ℕ} {ρ H₀ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) k) (hi : i ≤ k)
    (hS : ∀ j, i ≤ j → j < k → Nonempty (StepBounds U φ L k j ρ H₀)) :
    Nonempty (Bounds U L k i (budget ρ H₀ (k-i)) (2*ρ^(k-i))) := by
  let P (j : ℕ) := Nonempty (Bounds U L k j (budget ρ H₀ (k-j)) (2*ρ^(k-j)))
  have hk : P k := by
    simpa [P, budget] using (Nonempty.intro (baseBounds U L k))
  apply Nat.decreasingInduction' (P := P) _ hi hk
  intro j hj hij ih
  obtain ⟨S⟩ := hS j hij hj
  obtain ⟨Q⟩ := ih
  have hpos : 0 ≤ 2*ρ^(k-(j+1)) := by positivity
  have he : k-j = k-(j+1)+1 := by omega
  have hg : 2*ρ^(k-j) = ρ*(2*ρ^(k-(j+1))) := by rw [he,pow_succ]; ring
  have hb : budget ρ H₀ (k-j) =
      budget ρ H₀ (k-(j+1)) + H₀*(2*ρ^(k-(j+1))) := by
    rw [he, budget_succ hρ']
  rw [show P j = Nonempty (Bounds U L k j (budget ρ H₀ (k-j)) (2*ρ^(k-j))) by rfl,
    hg, hb]
  exact ⟨Bounds.extend hL hX hj S Q hpos⟩

end
end SigmaModel.LiftCopyProof
