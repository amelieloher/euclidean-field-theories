module

public import SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields

/-!
# Periodic matrix terms in the formal numerator, L2225–L2238

Radial and tangent corrections are formed by multiplying kernel entries by
periodic scalar products and composing kernels. The trace is a diagonal,
for which one must also exclude nonzero period displacements.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient ObsFold LowExpansionAux

namespace KernelFoldData

variable {Γ A B A' B' : Type} [AddGroup Γ]
  {P : PeriodQuotient Γ A A'} {Q : PeriodQuotient Γ B B'}

/-- Pointwise multiplication of a kernel by a scalar field on the quotient
commutes with periodization. -/
theorem mul_periodic {K : A → B → ℝ} {L : A' → B' → ℝ}
    (h : KernelFoldData P Q K L) [Fintype A'] [Fintype B'] (f : A' → B' → ℝ) :
    KernelFoldData P Q (fun x y => K x y * f (P.proj x) (Q.proj y))
      (fun x y => L x y * f x y) := by
  let D := ∑ x, ∑ y, |f x y|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf (x : A') (y : B') : |f x y| ≤ D :=
    (Finset.single_le_sum (fun y _ => abs_nonneg (f x y)) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg (f x y))
        (Finset.mem_univ x))
  obtain ⟨r,c,hr,hc,hA⟩ := h.abs
  have hle (x : A) (y : B) :
      ‖K x y * f (P.proj x) (Q.proj y)‖ ≤ ‖K x y‖ * D := by
    rw [norm_mul, Real.norm_eq_abs (f _ _)]
    exact mul_le_mul_of_nonneg_left (hf _ _) (norm_nonneg _)
  have habs : AbsBound (fun x y => K x y * f (P.proj x) (Q.proj y)) := by
    refine ⟨r*D,c*D,mul_nonneg hr hD,mul_nonneg hc hD,?_⟩
    constructor
    · intro x
      have hrow : Summable (fun y => ‖K x y‖) ∧ (∑' y, ‖K x y‖) ≤ r := by
        simpa only [zero_mul, Real.exp_zero, one_mul] using hA.1 x
      have hs := (hrow.1.mul_right D).of_nonneg_of_le (fun _ => norm_nonneg _) (hle x)
      simp only [zero_mul, Real.exp_zero, one_mul]
      exact ⟨hs, (hs.tsum_le_tsum (hle x) (hrow.1.mul_right D)).trans
        (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hrow.2 hD)⟩
    · intro y
      have hcol : Summable (fun x => ‖K x y‖) ∧ (∑' x, ‖K x y‖) ≤ c := by
        simpa only [zero_mul, Real.exp_zero, one_mul] using hA.2 y
      have hs := (hcol.1.mul_right D).of_nonneg_of_le (fun _ => norm_nonneg _) (hle · y)
      simp only [zero_mul, Real.exp_zero, one_mul]
      exact ⟨hs, (hs.tsum_le_tsum (hle · y) (hcol.1.mul_right D)).trans
        (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hcol.2 hD)⟩
  refine ⟨habs, ?_, ?_⟩
  · intro γ x y
    simp only [h.inv γ x y, P.proj_shift, Q.proj_shift]
  · funext x y
    change (∑' z : {z : B // Q.proj z = y},
      K (P.lift x) z * f (P.proj (P.lift x)) (Q.proj z)) = L x y * f x y
    calc
      _ = ∑' z : {z : B // Q.proj z = y}, K (P.lift x) z * f x y := by
        apply tsum_congr
        intro z
        rw [P.proj_lift, z.property]
      _ = _ := by
        rw [tsum_mul_right]
        exact congrArg (· * f x y) (congrFun (congrFun h.fold_eq x) y)

theorem sub {K J : A → B → ℝ} {L M : A' → B' → ℝ}
    (hK : KernelFoldData P Q K L) (hJ : KernelFoldData P Q J M) :
    KernelFoldData P Q (fun x y => K x y - J x y) (fun x y => L x y - M x y) := by
  simpa only [sub_eq_add_neg] using hK.add hJ.neg

/-- If a diagonal row has no nonzero period closure, its folded value is
the original diagonal entry. -/
theorem diag_exact {K : A → A → ℝ} {L : A' → A' → ℝ}
    (h : KernelFoldData P P K L) [Fintype A'] (x : A)
    (hn : ∀ y, P.proj y = P.proj x → y ≠ x → K x y = 0) :
    L (P.proj x) (P.proj x) = K x x := by
  let f (y : A') : ℝ := if y = P.proj x then 1 else 0
  have he := h.action_eq x f
  rw [tsum_eq_single (P.proj x), tsum_eq_single x] at he
  · simpa [f] using he
  · intro y hy
    by_cases hy' : P.proj y = P.proj x <;> simp [f, hy', hn y, hy]
  · intro y hy
    simp [f, hy]

end KernelFoldData

section Matrices

variable {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    [Fintype X]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y} (h : InputFoldData P Q I J)
    {n : ℕ} (φ : Leg X Y → Amb n) (t : ℝ)

include h in
theorem radial_data :
    KernelFoldData P P
      (fun x y => FormalInput.pathRadial I (pullLegs P Q φ) x y t)
      (fun x y => FormalInput.pathRadial J φ x y t) := by
  let F (x y : X) := -(1/2 : ℝ) * inner ℝ
    (FormalInput.pathRef J φ x t - FormalInput.pathRef J φ y t)
    (FormalInput.pathRef J φ x t - FormalInput.pathRef J φ y t)
  have hp (x y : Lattice) :
      FormalInput.pathRadial I (pullLegs P Q φ) x y t =
        I.prec x y * F (P.proj x) (P.proj y) := by
    unfold FormalInput.pathRadial F
    rw [ref_fold h φ t x, ref_fold h φ t y]
    ring
  have hf (x y : X) :
      FormalInput.pathRadial J φ x y t = J.prec x y * F x y := by
    unfold FormalInput.pathRadial F
    simp only [smul_eq_mul]
    ring
  simp_rw [hp, hf]
  exact h.prec.mul_periodic F

include h in
theorem covRadial_data :
    KernelFoldData P P
      (fun x y => FormalInput.pathCovRadial I (pullLegs P Q φ) x y t)
      (fun x y => FormalInput.pathCovRadial J φ x y t) := h.cov.mul (radial_data h φ t)

include h in
theorem mixed_fold {A : Lattice → ℝ → Amb n} {B : X → ℝ → Amb n}
    (hAB : ∀ x, B (P.proj x) t = A x t) (w : Lattice) :
    FormalInput.pathMixed J φ B (P.proj w) t =
      FormalInput.pathMixed I (pullLegs P Q φ) A w t := by
  let F (x y : X) := inner ℝ (FormalInput.pathRef J φ y t) (B x t)
  have hk := (h.prec.mul_periodic F).transpose
  have ha := hk.action_eq w (fun _ => (1 : ℝ))
  unfold FormalInput.pathMixed
  simp only [smul_eq_mul, mul_one, kerT, F] at ha ⊢
  rw [ha]
  apply tsum_congr
  intro x
  rw [← ref_fold h φ t w, ← hAB x]

end Matrices

private theorem tangent_kernel_form {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {n : ℕ} (I : FormalInput X Y) (φ : Leg X Y → Amb n)
    (A : X → ℝ → Amb n) (x : X) (t : ℝ) :
    FormalInput.pathTangent I φ A x t =
      ∑' w, (I.prec x w * inner ℝ (FormalInput.pathRef I φ w t) (A x t)) *
        ∑' z, (I.ops.cov w z -
          kerMul (fun w v => FormalInput.pathCovRadial I φ w v t) I.ops.cov w z) *
          FormalInput.pathMixed I φ A z t := by
  unfold FormalInput.pathTangent
  apply tsum_congr
  intro w
  simp only [smul_eq_mul]
  congr 1
  apply tsum_congr
  intro z
  simp only [kerMul, ← mul_assoc, tsum_mul_right]
  ring

section Tangent

variable {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    [Fintype X]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y} (h : InputFoldData P Q I J)
    {n : ℕ} (φ : Leg X Y → Amb n) (t : ℝ)

include h in
theorem tangent_fold {A : Lattice → ℝ → Amb n} {B : X → ℝ → Amb n}
    (hAB : ∀ x, B (P.proj x) t = A x t) (x : Lattice) :
    FormalInput.pathTangent J φ B (P.proj x) t =
      FormalInput.pathTangent I (pullLegs P Q φ) A x t := by
  let F (x y : X) := inner ℝ (FormalInput.pathRef J φ y t) (B x t)
  have hOuter := h.prec.mul_periodic F
  have hInner := h.cov.sub ((covRadial_data h φ t).mul h.cov)
  let f (w : X) :=
    ∑' z, (J.ops.cov w z -
      kerMul (fun w v => FormalInput.pathCovRadial J φ w v t) J.ops.cov w z) *
      FormalInput.pathMixed J φ B z t
  let p (w : Lattice) :=
    ∑' z, (I.ops.cov w z -
      kerMul (fun w v => FormalInput.pathCovRadial I (pullLegs P Q φ) w v t)
        I.ops.cov w z) * FormalInput.pathMixed I (pullLegs P Q φ) A z t
  have hf (w : Lattice) : f (P.proj w) = p w := by
    have ha := hInner.action_eq w (fun z => FormalInput.pathMixed J φ B z t)
    simpa only [f, p, smul_eq_mul, mixed_fold h φ t hAB] using ha
  have ha := hOuter.action_eq x f
  rw [tangent_kernel_form, tangent_kernel_form]
  change (∑' w, (J.prec (P.proj x) w * F (P.proj x) w) * f w) =
    ∑' w, (I.prec x w * inner ℝ (FormalInput.pathRef I (pullLegs P Q φ) w t) (A x t)) * p w
  simp only [smul_eq_mul, hf] at ha
  rw [ha]
  apply tsum_congr
  intro w
  rw [← ref_fold h φ t w, ← hAB x]

end Tangent

end SigmaModel.DriftTorusMatch
