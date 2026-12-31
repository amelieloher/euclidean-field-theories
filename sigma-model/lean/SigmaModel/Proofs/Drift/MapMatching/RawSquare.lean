module

public import SigmaModel.Proofs.Drift.MapMatching.RawEnergy
import all SigmaModel.Proofs.Drift.MapMatching.LocalVertex
import SigmaModel.Proofs.Drift.PlaneMap.DerivativeSymmetry

/-!
# Square symmetries of the unmasked chart coefficients, L2183 and L2430

The square group permutes the relative labels of the averaged vertices.
The compensation uses the entire set of four unit neighbours.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

private def turnEquiv : Lattice ≃+ Lattice where
  toFun := quarterTurn
  invFun x := ![x 1,-x 0]
  left_inv x := by funext i; fin_cases i <;> simp [quarterTurn]
  right_inv x := by funext i; fin_cases i <;> simp [quarterTurn]
  map_add' x y := by funext i; fin_cases i <;> simp [quarterTurn,add_comm]

private def swapEquiv : Lattice ≃+ Lattice where
  toFun := swapAxes
  invFun := swapAxes
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

private def turnCode : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) where
  toFun g := (!g.1,!g.2.2,g.2.1)
  invFun g := (!g.1,g.2.2,!g.2.1)
  left_inv g := by rcases g with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_inv g := by rcases g with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

private def swapCode : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) where
  toFun g := (!g.1,g.2.2,g.2.1)
  invFun g := (!g.1,g.2.2,g.2.1)
  left_inv g := by rcases g with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_inv g := by rcases g with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

private theorem labels_turn {k : ℕ} (g : Bool × Bool × Bool)
    (r : Fin k → Site 0 0 × Site 0 0) :
    polyLabels (turnCode g) r = fun j => turnEquiv (polyLabels g r j) := by
  funext j
  cases j with
  | none => simp [polyLabels]
  | some p =>
    rcases p with ⟨i,b⟩
    rcases g with ⟨s,f,t⟩
    cases b <;> cases s <;> cases f <;> cases t <;>
      funext l <;> fin_cases l <;> simp [turnCode,turnEquiv,polyLabels,sqMap,toLattice,
        quarterTurn, show ∀ z : ZMod 0, coordInt (-z) = -coordInt z from fun _ => rfl]

private theorem labels_swap {k : ℕ} (g : Bool × Bool × Bool)
    (r : Fin k → Site 0 0 × Site 0 0) :
    polyLabels (swapCode g) r = fun j => swapEquiv (polyLabels g r j) := by
  funext j
  cases j with
  | none => simp [polyLabels]
  | some p =>
    rcases p with ⟨i,b⟩
    rcases g with ⟨s,f,t⟩
    cases b <;> cases s <;> cases f <;> cases t <;>
      funext l <;> fin_cases l <;> rfl

private theorem localVertex_transform {J : Type} [Fintype J] {d m : ℕ}
    (e : Lattice ≃+ Lattice) (η : J → Lattice)
    (D : DriftTensor d J (m+1)) (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    localVertexTensor (fun j => e (η j)) D (fun i => e (I i)) w =
      localVertexTensor η D I w := by
  unfold localVertexTensor
  simp only [← map_sub, e.injective.eq_iff]

private theorem rawPoly_square {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    (e : Lattice ≃+ Lattice) (q : Equiv.Perm (Bool × Bool × Bool))
    (hq : ∀ g (r : Fin p.2 → Site 0 0 × Site 0 0),
      polyLabels (q g) r = fun j => e (polyLabels g r j))
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    (∑ g : Bool × Bool × Bool, rawPoly a p g (fun i => e (I i)) w) =
      ∑ g : Bool × Bool × Bool, rawPoly a p g I w := by
  apply (Fintype.sum_equiv q _ _ ?_).symm
  intro g
  unfold rawPoly vertexFamilyTensor
  exact tsum_congr fun r => congrArg (a p.1 p.2 r * ·)
    (by rw [hq, localVertex_transform])

theorem rawPoly_turn {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    (∑ g : Bool × Bool × Bool, rawPoly a p g (fun i => quarterTurn (I i)) w) =
      ∑ g : Bool × Bool × Bool, rawPoly a p g I w :=
  rawPoly_square a p turnEquiv turnCode labels_turn I w

theorem rawPoly_swap {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    (∑ g : Bool × Bool × Bool, rawPoly a p g (fun i => swapAxes (I i)) w) =
      ∑ g : Bool × Bool × Bool, rawPoly a p g I w :=
  rawPoly_square a p swapEquiv swapCode labels_swap I w

private def turnUnit : Equiv.Perm (PolySlots 2) where
  toFun
    | none => none
    | some (i,b) => some (1-i, if i=1 then !b else b)
  invFun
    | none => none
    | some (i,b) => some (1-i, if i=0 then !b else b)
  left_inv j := by
    cases j with
    | none => rfl
    | some p => rcases p with ⟨i,b⟩; fin_cases i <;> cases b <;> rfl
  right_inv j := by
    cases j with
    | none => rfl
    | some p => rcases p with ⟨i,b⟩; fin_cases i <;> cases b <;> rfl

private def swapUnit : Equiv.Perm (PolySlots 2) where
  toFun
    | none => none
    | some (i,b) => some (1-i,b)
  invFun
    | none => none
    | some (i,b) => some (1-i,b)
  left_inv j := by
    cases j with
    | none => rfl
    | some p => rcases p with ⟨i,b⟩; fin_cases i <;> rfl
  right_inv j := by
    cases j with
    | none => rfl
    | some p => rcases p with ⟨i,b⟩; fin_cases i <;> rfl

private theorem comp_labels_turn (j : PolySlots 2) :
    compensationLabels (turnUnit j) = turnEquiv (compensationLabels j) := by
  cases j with
  | none => simp [turnUnit,compensationLabels]
  | some p =>
    rcases p with ⟨i,b⟩
    fin_cases i <;> cases b <;> funext l <;> fin_cases l <;> rfl

private theorem comp_labels_swap (j : PolySlots 2) :
    compensationLabels (swapUnit j) = swapEquiv (compensationLabels j) := by
  cases j with
  | none => simp [swapUnit,compensationLabels]
  | some p =>
    rcases p with ⟨i,b⟩
    fin_cases i <;> cases b <;> funext l <;> fin_cases l <;> rfl

private theorem compensation_turn {d : ℕ} (u : PolySlots 2 → Amb d) :
    compensatingVertex (fun j => u (turnUnit j)) = compensatingVertex u := by
  simp [compensatingVertex, Fin.sum_univ_two, turnUnit]
  ring

private theorem compensation_swap {d : ℕ} (u : PolySlots 2 → Amb d) :
    compensatingVertex (fun j => u (swapUnit j)) = compensatingVertex u := by
  simp [compensatingVertex, Fin.sum_univ_two, swapUnit]
  ring

private theorem localVertex_relabel {J : Type} [Fintype J] {d m : ℕ}
    (p : Equiv.Perm J) (η : J → Lattice) (D : DriftTensor d J (m+1))
    (hD : ∀ U w, D (fun i => p (U i)) w = D U w)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    localVertexTensor (fun j => η (p j)) D I w = localVertexTensor η D I w := by
  classical
  unfold localVertexTensor
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin (m+1))) p)
  intro U
  change (if ∀ i, I i-I 0 = η (p (U i))-η (p (U 0)) then D U w else 0) =
    if ∀ i, I i-I 0 = η (p (U i))-η (p (U 0)) then D (fun i => p (U i)) w else 0
  rw [hD]

private theorem rawCompensation_square {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    (e : Lattice ≃+ Lattice) (q : Equiv.Perm (PolySlots 2))
    (hq : ∀ j, compensationLabels (q j) = e (compensationLabels j))
    (hf : ∀ u : PolySlots 2 → Amb d, compensatingVertex (fun j => u (q j)) = compensatingVertex u)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    rawCompensation a p (fun i => e (I i)) w = rawCompensation a p I w := by
  let D : DriftTensor d (PolySlots 2) (m+1) := driftDerivative compensatingVertex
  have hD (U : Fin (m+1) → PolySlots 2) (w : Fin (m+1) → Amb d) :
      D (fun i => q (U i)) w = D U w := by
    have h := DriftPlaneMap.derivative_relabel_rotate compensatingVertex q
      (LinearIsometryEquiv.refl ℝ (Amb d)) (by simpa using hf) (fun i => q (U i)) w
    simpa [D] using h.symm
  have hq' : (fun j => compensationLabels (q j)) =
      fun j => e (compensationLabels j) := funext hq
  unfold rawCompensation vertexFamilyTensor
  apply tsum_congr
  intro r
  apply congrArg (affineSubtractionCoeff a p * ·)
  change localVertexTensor compensationLabels D (fun i => e (I i)) w =
    localVertexTensor compensationLabels D I w
  rw [← localVertex_relabel q compensationLabels D hD (fun i => e (I i)) w,
    hq', localVertex_transform]

theorem rawCompensation_turn {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    rawCompensation a p (fun i => quarterTurn (I i)) w = rawCompensation a p I w :=
  rawCompensation_square a p turnEquiv turnUnit comp_labels_turn compensation_turn I w

theorem rawCompensation_swap {d m : ℕ} (a : PolyCoef) (p : ℕ × ℕ)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    rawCompensation a p (fun i => swapAxes (I i)) w = rawCompensation a p I w :=
  rawCompensation_square a p swapEquiv swapUnit comp_labels_swap compensation_swap I w

theorem rawEnergyTensor_square {d m : ℕ} (κ : Lattice → ℝ) (a : PolyCoef) (j : ℕ)
    (hturn : ∀ z, κ (quarterTurn z) = κ z) (hswap : ∀ z, κ (swapAxes z) = κ z)
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    rawEnergyTensor κ a j (fun i => quarterTurn (I i)) w = rawEnergyTensor κ a j I w ∧
      rawEnergyTensor κ a j (fun i => swapAxes (I i)) w = rawEnergyTensor κ a j I w := by
  have hK (e : Lattice ≃+ Lattice) (he : ∀ z, κ (e z) = κ z) :
      rawKinetic κ (fun i => e (I i)) w = rawKinetic κ I w := by
    unfold rawKinetic vertexFamilyTensor
    rw [← e.toEquiv.tsum_eq (fun z => κ z *
      localVertexTensor (kineticLabels z) (driftDerivative kineticVertex) (fun i => e (I i)) w)]
    apply tsum_congr
    intro z
    change κ (e z) * localVertexTensor (kineticLabels (e z))
        (driftDerivative kineticVertex) (fun i => e (I i)) w = _
    have hlabel : kineticLabels (e z) = fun j => e (kineticLabels z j) := by
      funext i
      fin_cases i <;> simp [kineticLabels]
    rw [he,hlabel,localVertex_transform]
  constructor
  · unfold rawEnergyTensor rawPolynomialFamily
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rawPoly_turn, rawCompensation_turn]
    split_ifs
    · exact congrArg (· + _) (hK turnEquiv hturn)
    · rfl
  · unfold rawEnergyTensor rawPolynomialFamily
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rawPoly_swap, rawCompensation_swap]
    split_ifs
    · exact congrArg (· + _) (hK swapEquiv hswap)
    · rfl

end
end SigmaModel.DriftMapMatching
