module

public import SigmaModel.Proofs.Mob.Radial.Flow
public import SigmaModel.Proofs.Mob.Radial.Initial
public import SigmaModel.Proofs.Mob.Radial.ReferenceMean

/-!
# Data of the logarithmic continuation
L5243–L5256. The centered tests and their scalar alignments depend
only on the initial smooth test and the local prediction family.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg

/-- The centered flow on a bounded interval, with its first aligned coefficient. -/
structure RadialFlow {n : ℕ} (b : ℕ → ℝ) (h : ℕ) (A J N : ℝ) where
  V : ∀ m, m ≤ h → ReferenceTest (n := n) (l := 1)
    (S := spinWindow 0 (spinRadius 1 (b m))) A
    (fun y => A * spinDecay (euclNorm (y.1-0)))
  R : ∀ m, CenteredTest (n := n) (l := 1) (origin (b m)) (b m) J (N/(2:ℝ)^m)
  a : ℕ → ℝ

/-- Initial alignment and the iterative contraction combined. -/
theorem make_flow {n L h : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {A J M d D' C : ℝ}
    (hn : 2 ≤ n) (hM : 0 ≤ M) (hd : 0 ≤ d) (hD' : 0 ≤ D')
    (W : (spinWindow 0 (spinRadius 1 (b 0)) → Amb n) → Tensor n 1)
    (hW : SpinCOne W) (heW : SpinEquivariant W)
    (hbW : ∀ q : Config (spinWindow 0 (spinRadius 1 (b 0))) n,
      ‖W (ambientConfig q)‖ ≤ M)
    (hdW : ∀ q : Config (spinWindow 0 (spinRadius 1 (b 0))) n,
      spinGood (b 0) 3 q → ∀ u, SpinVelocity (origin (b 0)) (b 0) q u →
      ‖fderiv ℝ W (ambientConfig q) u‖ ≤ d)
    (D : ∀ m, SpinAuxiliary L (spinRadius 1 (b m)) n)
    (V : ∀ m, m ≤ h → ReferenceTest (n := n) (l := 1)
      (S := spinWindow 0 (spinRadius 1 (b m))) A
      (fun y => A * spinDecay (euclNorm (y.1-0))))
    (hdV : ∀ q : Config (spinWindow 0 (spinRadius 1 (b 0))) n,
      spinGood (b 0) 3 q → ∀ u, SpinVelocity (origin (b 0)) (b 0) q u →
      ‖fderiv ℝ (V 0 (Nat.zero_le _)).val (ambientConfig q) u‖ ≤ D')
    (hstep : ∀ m (hm : m < h), ∀ N ≥ (0:ℝ),
      ∀ R : CenteredTest (n := n) (l := 1) (origin (b m)) (b m) J N,
      ∃ a : ℝ, ∃ R' : CenteredTest (n := n) (l := 1) (origin (b (m+1))) (b (m+1)) J (N/2),
        |a| ≤ C*N ∧ ∀ q : Config (spinWindow 0 (spinRadius 1 (b (m+1)))) n,
          spinGood (b (m+1)) 3 q →
          spinCellMean L 0 none (fun x => childPrediction (D m) (ordinaryGrid φ L) R.val x q) =
            a • (V (m+1) (by omega)).val (ambientConfig q) + R'.val (ambientConfig q)) :
    ∃ F : RadialFlow (n := n) b h A J (d+M*D'),
      F.V = V ∧ |F.a 0| ≤ M ∧ (F.R 0).val = W-F.a 0 • (F.V 0 (Nat.zero_le _)).val ∧
      ∀ m (hm : m < h), |F.a (m+1)| ≤ C*((d+M*D')/(2:ℝ)^m) ∧
        ∀ q : Config (spinWindow 0 (spinRadius 1 (b (m+1)))) n,
          spinGood (b (m+1)) 3 q →
          spinCellMean L 0 none (fun x =>
            childPrediction (D m) (ordinaryGrid φ L) (F.R m).val x q) =
            F.a (m+1) • (F.V (m+1) (by omega)).val (ambientConfig q) +
              (F.R (m+1)).val (ambientConfig q) := by
  obtain ⟨a₀,ha₀,R₀,hR₀⟩ := initial_centered hn hM hd (origin (b 0)) W
    (V 0 (Nat.zero_le _)) hW heW hbW hdW D' hD' hdV
  have hN : 0 ≤ d+M*D' := by positivity
  have hnext m (hm : m < h) (R : CenteredTest (n := n) (l := 1)
      (origin (b m)) (b m) J ((d+M*D')/(2:ℝ)^m)) :
      ∃ (a : ℝ) (R' : CenteredTest (n := n) (l := 1)
        (origin (b (m+1))) (b (m+1)) J ((d+M*D')/(2:ℝ)^(m+1))),
        |a| ≤ C*((d+M*D')/(2:ℝ)^m) ∧
        ∀ q : Config (spinWindow 0 (spinRadius 1 (b (m+1)))) n,
          spinGood (b (m+1)) 3 q →
          spinCellMean L 0 none (fun x => childPrediction (D m)
            (ordinaryGrid φ L) R.val x q) =
            a • (V (m+1) (by omega)).val (ambientConfig q) + R'.val (ambientConfig q) := by
    obtain ⟨a,R',ha,hR'⟩ := hstep m hm _ (by positivity) R
    have he : (d+M*D')/(2:ℝ)^m/2 = (d+M*D')/(2:ℝ)^(m+1) := by
      rw [pow_succ,div_div]
    refine ⟨a,⟨R'.val,R'.near,R'.equiv,R'.aligned,he ▸ R'.full,he ▸ R'.parallel⟩,ha,hR'⟩
  obtain ⟨R,a,hR,ha⟩ := centered_family (φ := φ) hN D V R₀ hnext
  let a' := fun m => if m = 0 then a₀ else a m
  refine ⟨⟨V,R,a'⟩,rfl,by simpa [a'] using ha₀,?_,?_⟩
  · simpa [a',hR] using hR₀
  · intro m hm
    simpa [a'] using ha m hm

end SigmaModel.MobRadialBounds
