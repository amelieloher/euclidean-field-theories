module

public import SigmaModel.Proofs.Grad.ReferenceWeights.Resolvent
public import SigmaModel.Proofs.Grad.ReferenceWeights.Folding

/-! Uniform transport and stability of the two plane weight towers, P2:L3236–3247. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact Grad SigmaModel.Pred ObsFold Tools.EdgeSide

noncomputable section

structure WeightState (a M : ℝ) (W : Lattice → Lattice → ℝ) : Prop where
  bound : KernelLe latticeDistance a W M M
  invariant : ∀ x y z, W (x+z) (y+z) = W x y
  symmetric : ∀ x y, W x y = W y x
  mass : ∀ x, HasSum (W x) 1

theorem WeightState.one {a M : ℝ} (hM : 1 ≤ M) : WeightState a M kerOne := by
  classical
  exact ⟨ObsEnergy.kernel_mono (identity_bound a) hM hM, by simp [kerOne],
    by simp [kerOne, eq_comm], ObsTrace.delta_mass⟩

theorem WeightState.push {g : Grid} {P W : Lattice → Lattice → ℝ} {a D q : ℝ}
    (T : Transport g P a D q) (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hsmall : D*q ≤ 1/2) (S : WeightState a (2*D^2+1) W) :
    WeightState a (2*D^2+1) (planeWeightPush g.L P W) := by
  obtain ⟨ht, hs, hm⟩ := T.push_properties ha S.bound S.invariant S.symmetric S.mass
  have hb := T.push_bound ha hD hq (by positivity) S.bound S.invariant S.mass
  have hle : D^2 + D*(q*((2*D^2+1)+1)) ≤ 2*D^2+1 := by
    rw [← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (2*D^2+1)+1)]
  exact ⟨ObsEnergy.kernel_mono hb hle hle, ht, hs, hm⟩

theorem weights_state {s : Schedule} {hs : s.Valid} {φ : ℝ → ℝ}
    {G : Fin s.J → Lattice → Lattice → ℝ}
    {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hsmall : D*(D/(s.L : ℝ)) ≤ 1/2)
    (hT : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP φ (G i)) a D (D/g.L)) (i : Fin (s.J+1)) :
    WeightState a (2*D^2+1) (referencePlaneWeights s hs φ G i) := by
  induction i using Fin.induction with
  | zero =>
    simpa only [referencePlaneWeights, Fin.induction_zero] using
      (WeightState.one (a := a) (M := 2*D^2+1) (by nlinarith [sq_nonneg D]))
  | succ i ih =>
    have hp := WeightState.push (hT i) ha hD (by positivity) hsmall ih
    simpa only [referencePlaneWeights, Fin.induction_succ, Schedule.grid] using hp

private theorem fine_to_index {g : Grid} (hg : g.Legal) {a M : ℝ}
    {W : Lattice → Lattice → ℝ} (ha : 0 ≤ a) (hW : KernelLe latticeDistance a W M M) :
    KernelLe (indexDistance g) a W (Real.exp (2*a)*M) (Real.exp (2*a)*M) := by
  apply indexed_kernel hg ha _ hW
  have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by have := hg.2.1; omega)
  exact div_le_self ha hL

private theorem push_source {g : Grid} {a D M ε : ℝ} {W P P₀ : Lattice → Lattice → ℝ}
    (hg : g.Legal) (ha : 0 ≤ a) (hD : 0 ≤ D) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hW : KernelLe latticeDistance a W M M)
    (hP : KernelLe (blockDistance g) a P D ((g.L : ℝ)^2*D))
    (hP₀ : KernelLe (blockDistance g) a P₀ D ((g.L : ℝ)^2*D))
    (hd : KernelLe (blockDistance g) a (fun x y => P x y - P₀ x y) ε ((g.L : ℝ)^2*ε)) :
    KernelLe latticeDistance a (fun x y => planeWeightPush g.L P W x y -
      planeWeightPush g.L P₀ W x y) (2*D*(Real.exp (2*a)*M)*ε) (2*D*(Real.exp (2*a)*M)*ε) := by
  let E := fun x y => P x y - P₀ x y
  let R := Real.exp (2*a)*M
  have hp := AbsBound.of_weighted ha (fun _ _ => by positivity) hP
  have hp₀ := AbsBound.of_weighted ha (fun _ _ => by positivity) hP₀
  have hw := AbsBound.of_weighted ha latticeDistance_nonneg hW
  have hed := AbsBound.of_weighted ha (fun _ _ => by positivity) hd
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have heq : (fun x y => planeWeightPush g.L P W x y - planeWeightPush g.L P₀ W x y) =
      fun x y => (g.L : ℝ)⁻¹^2 * kerMul (kerT E) (kerMul W P) x y +
        (g.L : ℝ)⁻¹^2 * kerMul (kerT P₀) (kerMul W E) x y := by
    funext x y
    unfold planeWeightPush
    rw [kerMul_assoc hp.transpose hw hp, kerMul_assoc hp₀.transpose hw hp₀, ← mul_sub,
      kerMul_sub_split hp.transpose hp₀.transpose (hw.mul hp).2 (hw.mul hp₀).2,
      kerMul_sub_right hw hp hp₀, mul_add]
    rfl
  have hi := fine_to_index hg ha hW
  have hc := index_mul (p := id) ha hR hR hD (by positivity) hi hP
  have hd' := index_mul (p := id) ha hR hR he (by positivity) hi hd
  have ha₁ := prepend_prediction hg ha he (mul_nonneg hR hD) hd
    (show KernelLe (blockDistance g) a (kerMul W P) (R*D) ((g.L : ℝ)^2*(R*D)) by
      simpa only [mul_left_comm R, id_eq] using hc)
  have ha₂ := prepend_prediction hg ha hD (mul_nonneg hR he) hP₀
    (show KernelLe (blockDistance g) a (kerMul W E) (R*ε) ((g.L : ℝ)^2*(R*ε)) by
      simpa only [mul_left_comm R, id_eq, E] using hd')
  rw [heq]
  convert ObsEnergy.kernel_add ha₁ ha₂ using 1 <;> dsimp [R] <;> ring

theorem WeightState.difference_step {g : Grid} {P P₀ W W₀ : Lattice → Lattice → ℝ}
    {a D q M ε R : ℝ} (T : Transport g P a D q)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q) (hM : 0 ≤ M) (he : 0 ≤ ε) (hR : 0 ≤ R)
    (h₀ : KernelLe (blockDistance g) a P₀ D ((g.L : ℝ)^2*D))
    (hp : KernelLe (blockDistance g) a (fun x y => P x y-P₀ x y) ε ((g.L : ℝ)^2*ε))
    (S : WeightState a M W) (S₀ : WeightState a M W₀)
    (hd : KernelLe latticeDistance a (fun x y => W x y-W₀ x y) R R) :
    let U := fun x y => planeWeightPush g.L P W x y - planeWeightPush g.L P₀ W₀ x y
    let B := D*(q*R) + 2*D*(Real.exp (2*a)*M)*ε
    KernelLe latticeDistance a U B B := by
  have hA := T.push_cancel ha hD hq hR hd
    (fun x y z => by rw [S.invariant, S₀.invariant])
    (fun x => by simpa only [sub_self] using (S.mass x).sub (S₀.mass x))
  have hB := push_source T.legal ha hD hM he S₀.bound T.bound h₀ hp
  have hp' := AbsBound.of_weighted ha (fun _ _ => by positivity) T.bound
  have hw := AbsBound.of_weighted ha latticeDistance_nonneg S.bound
  have hw₀ := AbsBound.of_weighted ha latticeDistance_nonneg S₀.bound
  have heq : (fun x y => planeWeightPush g.L P W x y - planeWeightPush g.L P₀ W₀ x y) =
      fun x y => planeWeightPush g.L P (fun x y => W x y-W₀ x y) x y +
        (planeWeightPush g.L P W₀ x y - planeWeightPush g.L P₀ W₀ x y) := by
    funext x y
    unfold planeWeightPush
    rw [← kerMul_sub_right hp'.transpose hw hw₀,
      ← kerMul_sub_left (hp'.transpose.mul hw).2 (hp'.transpose.mul hw₀).2 hp']
    ring
  dsimp only
  rw [heq]
  exact ObsEnergy.kernel_add hA hB

theorem weights_difference {s : Schedule} {hs : s.Valid} {φ : ℝ → ℝ}
    {G G₀ : Fin s.J → Lattice → Lattice → ℝ} {a D ε : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D) (he : 0 ≤ ε) (hsmall : D*(D/(s.L : ℝ)) ≤ 1/2)
    (hT : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP φ (G i)) a D (D/g.L))
    (hT₀ : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP φ (G₀ i)) a D (D/g.L))
    (i : Fin (s.J+1))
    (hd : ∀ j : Fin s.J, j.val < i.val → let g := s.grid hs true j
      KernelLe (blockDistance g) a (fun x Y => g.liftP φ (G j) x Y-g.liftP φ (G₀ j) x Y)
        ε ((g.L : ℝ)^2*ε)) :
    let H := 4*D*(Real.exp (2*a)*(2*D^2+1))*ε
    KernelLe latticeDistance a (fun x y =>
      referencePlaneWeights s hs φ G i x y - referencePlaneWeights s hs φ G₀ i x y) H H := by
  let H := 4*D*(Real.exp (2*a)*(2*D^2+1))*ε
  have hH : 0 ≤ H := by dsimp [H]; positivity
  induction i using Fin.induction with
  | zero =>
    exact ⟨fun x => by simp [referencePlaneWeights]; exact hH,
      fun x => by simp [referencePlaneWeights]; exact hH⟩
  | succ j ih =>
    have hstep := WeightState.difference_step (hT j) ha hD (by positivity)
      (by positivity) he hH (hT₀ j).bound (hd j (by simp))
      (weights_state ha hD hsmall hT j.castSucc)
      (weights_state ha hD hsmall hT₀ j.castSucc)
      (ih (fun k hk => hd k (by simpa using Nat.lt_succ_of_lt hk)))
    have hle : D*(D/(s.L : ℝ)*H) + 2*D*(Real.exp (2*a)*(2*D^2+1))*ε ≤ H := by
      rw [← mul_assoc]
      have h := mul_le_mul_of_nonneg_right hsmall hH
      dsimp [H] at h ⊢
      linarith only [h]
    simpa only [referencePlaneWeights, Fin.induction_succ, Schedule.grid] using
      ObsEnergy.kernel_mono hstep hle hle

end
end SigmaModel.GradReferenceWeights
