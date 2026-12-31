module

public import SigmaModel.Defs.Spin.Auxiliary
import SigmaModel.Proofs.Lift.FlatCost.PolySupport
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth ambient action for SpinOutputRegular

Paper 1, L3297–L3300 and L5213–L5216. Truncated polynomial sums are finite,
and the smooth remainder extends the action on the auxiliary torus.
-/

public section

namespace SigmaModel.SpinOutput

private noncomputable def polyAmbient {G : Type} {n k : ℕ} (locate : Site 0 0 → G)
    (sym : Finset (Bool × Bool × Bool)) (v : Fin k → Site 0 0 × Site 0 0)
    (o : Site 0 0) (p : G → Amb n) : ℝ :=
  let T := fun x => tang (p (locate o)) (p (locate x))
  (∑ γ ∈ sym, ∏ i, inner ℝ (T (o + sqMap γ (v i).1)) (T (o + sqMap γ (v i).2))) / sym.card -
    if k = 1 then
      (∑ i, dispInner (v i).1 (v i).2) *
        ((∑ i : Fin 2, (‖T (o + step 0 0 i)‖ ^ 2 + ‖T (o - step 0 0 i)‖ ^ 2)) / 4)
    else 0

private theorem polyAmbient_eq {G : Type} {n k : ℕ} (locate : Site 0 0 → G)
    (sym : Finset (Bool × Bool × Bool)) (v : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0)
    (p : Config G n) :
    polyAmbient locate sym v o (Bg.ambientConfig p) = polyTermOn sym v o (p ∘ locate) := by
  simp [polyAmbient, polyTermOn, Bg.ambientConfig, unitSquare, tangAt]

private theorem polyAmbient_smooth {G : Type} [Fintype G] {n k : ℕ} (locate : Site 0 0 → G)
    (sym : Finset (Bool × Bool × Bool)) (v : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0) :
    ContDiff ℝ (⊤ : ℕ∞) (polyAmbient (n := n) locate sym v o) := by
  have hT (x : Site 0 0) : ContDiff ℝ (⊤ : ℕ∞) (fun p : G → Amb n =>
      tang (p (locate o)) (p (locate x))) := by
    unfold tang
    have ho : ContDiff ℝ (⊤ : ℕ∞) (fun p : G → Amb n => p (locate o)) := by fun_prop
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : G → Amb n => p (locate x)) := by fun_prop
    exact hx.sub ((ho.inner ℝ hx).smul ho)
  unfold polyAmbient
  apply ContDiff.sub
  · refine (ContDiff.sum fun γ _ => contDiff_prod fun i _ =>
      (hT _).inner ℝ (hT _)).div_const _
  · by_cases hk : k = 1
    · simp only [hk, ite_true]
      have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : G → Amb n =>
          ∑ i : Fin 2, (‖tang (p (locate o)) (p (locate (o + step 0 0 i)))‖ ^ 2 +
            ‖tang (p (locate o)) (p (locate (o - step 0 0 i)))‖ ^ 2)) :=
        ContDiff.sum fun i _ => (ContDiff.norm_sq (𝕜 := ℝ) (hT _)).add
          (ContDiff.norm_sq (𝕜 := ℝ) (hT _))
      exact contDiff_const.mul (h.div_const _)
    · simp only [hk, ite_false]
      exact contDiff_const

private noncomputable def mainAmbient {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ) (x : Lattice) (p : G → Amb n) : ℝ :=
  b / 2 * ∑ z ∈ spinActionSites σ,
    spinActionKernel σ κ z * inner ℝ (p (T.proj x)) (p (T.proj (x + z))) +
  ∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) *
    ∑ v ∈ LiftFlat.retainedDisplacements j.2 (σ ^ 5),
      K.poly i j.1 j.2 v * polyAmbient (T.proj ∘ toLattice) K.sym v (toPlane x) p

private theorem mainAmbient_eq {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ) (x : Lattice) (q : Config G n) :
    mainAmbient T K i σ b κ x (Bg.ambientConfig q) =
      spinActionMain K i σ b κ x (q ∘ T.proj) := by
  classical
  unfold mainAmbient spinActionMain
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [tsum_eq_sum (s := LiftFlat.retainedDisplacements j.2 (σ ^ 5))]
  · apply Finset.sum_congr rfl
    intro v hv
    rw [ite_eq_left (LiftFlat.mem_retainedDisplacements.mp hv), polyAmbient_eq]
    rfl
  · intro v hv
    exact ite_eq_right (mt LiftFlat.mem_retainedDisplacements.mpr hv)

private theorem mainAmbient_smooth {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ) (x : Lattice) :
    ContDiff ℝ (⊤ : ℕ∞) (mainAmbient (n := n) T K i σ b κ x) := by
  unfold mainAmbient
  apply ContDiff.add
  · apply contDiff_const.mul
    apply ContDiff.sum
    intro z _
    apply contDiff_const.mul
    exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun p : G → Amb n => p (T.proj x))).inner ℝ
      (by fun_prop)
  · apply ContDiff.sum
    intro j _
    apply contDiff_const.mul
    apply ContDiff.sum
    intro v _
    exact contDiff_const.mul (polyAmbient_smooth _ _ _ _)

/-- An ambient smooth representative of the action supplied by the realized step. -/
theorem auxiliary_action_smooth {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {K : StepRules} {i : ℕ} {A : ℕ → ℝ} {Fc : FormClass} {c C : ℝ}
    {κ : Lattice → ℝ} {O : StepOps Lattice Lattice}
    {P : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} {d : ℕ} {A₀ : ℝ}
    (hD : D.IsRealization K i A Fc c C κ O P ε ε' d A₀) :
    ∃ U : (((spinAux L r).Grp 0) → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) U ∧
      ∀ q, U (Bg.ambientConfig q) = D.action q := by
  obtain ⟨_, _, f, hf, _, _, hact⟩ := hD
  let X := spinAux L r
  let T := X.per 0
  let U := fun p : X.Grp 0 → Amb n => ∑ y : X.Grp 0,
    (mainAmbient T K i D.σ D.b κ (T.lift y) p +
      f (fun z => p (T.proj (T.lift y + z.1))))
  refine ⟨U, ?_, ?_⟩
  · apply ContDiff.sum
    intro y _
    exact (mainAmbient_smooth _ _ _ _ _ _ _).add (hf.comp (contDiff_pi.mpr fun _ => by fun_prop))
  · intro q
    rw [hact]
    dsimp only [U, spinActionFold]
    apply Finset.sum_congr rfl
    intro y _
    exact congrArg (· + f (fun z => q (T.proj (T.lift y + z.1)))) (mainAmbient_eq _ _ _ _ _ _ _ _)

end SigmaModel.SpinOutput
