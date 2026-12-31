module

public import Phi44.Defs.S8b.BareDerivative

/-! # Transport between the step and the flow (paper line 2213) -/

namespace Phi44.Proofs

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- Side transport of the window, using the equality of the two presentations
of the energy before the step. -/
public theorem zstep_window_flow {m : ℕ} (hm : m + 1 ≤ M)
    {l g t K K' a ν r gm : ℝ} {cst : AdmConstants} :
    InWindow b m (b * levelSide Q b M (m + 1)) cst t K K' g a
      (stepEnergy b Q M l g m) ν r gm ↔
    InWindow b m (levelSide Q b M m) cst t K K' g a
      (flowEnergy b Q M l g m) ν r gm := by
  let e := levelSide_succ Q b M m hm
  let H := flowEnergy b Q M l g m
  rw [stepEnergy_eq b Q M l g m hm]
  have h {N P : ℕ} [NeZero N] [NeZero P] (e : N = P) (F : TorusField N → ℝ) :
      InWindow b m P cst t K K' g a (transportEnergy e F) ν r gm ↔
        InWindow b m N cst t K K' g a F ν r gm := by
    subst P
    rfl
  exact h e H

/-- Side transport of the derivative remainder in both directions. -/
public theorem zstep_remainder_flow {m : ℕ} (hm : m + 1 ≤ M)
    {l g t ϱ ν ε : ℝ} :
    DerivRemainderLE b m (b * levelSide Q b M (m + 1)) ϱ ν t
      (bareDeriv b m (fun u => stepEnergy b Q M u g m) l) ε ↔
    DerivRemainderLE b m (levelSide Q b M m) ϱ ν t
      (bareDeriv b m (fun u => flowEnergy b Q M u g m) l) ε := by
  let e := levelSide_succ Q b M m hm
  let H (u : ℝ) := flowEnergy b Q M u g m
  have he : bareDeriv b m (fun u => stepEnergy b Q M u g m) l =
      transportEnergy e (bareDeriv b m H l) := by
    funext φ
    simp_rw [bareDeriv, transportEnergy, stepEnergy_eq b Q M _ g m hm]
    rfl
  rw [he]
  have h {N P : ℕ} [NeZero N] [NeZero P] (e : N = P) (F : TorusField N → ℝ) :
      DerivRemainderLE b m P ϱ ν t (transportEnergy e F) ε ↔
        DerivRemainderLE b m N ϱ ν t F ε := by
    subst P
    rfl
  exact h e _

/-- The mass projection is unchanged by the side transport. -/
public theorem zstep_zCirc_flow {m : ℕ} (hm : m + 1 ≤ M) {l g t ν : ℝ} :
    zCirc b m (b * levelSide Q b M (m + 1)) ν t
      (bareDeriv b m (fun u => stepEnergy b Q M u g m) l) =
    zCirc b m (levelSide Q b M m) ν t
      (bareDeriv b m (fun u => flowEnergy b Q M u g m) l) := by
  let e := levelSide_succ Q b M m hm
  let H (u : ℝ) := flowEnergy b Q M u g m
  have he : bareDeriv b m (fun u => stepEnergy b Q M u g m) l =
      transportEnergy e (bareDeriv b m H l) := by
    funext φ
    simp_rw [bareDeriv, transportEnergy, stepEnergy_eq b Q M _ g m hm]
    rfl
  rw [he]
  have h {N P : ℕ} [NeZero N] [NeZero P] (e : N = P) (F : TorusField N → ℝ) :
      zCirc b m P ν t (transportEnergy e F) = zCirc b m N ν t F := by
    subst P
    rfl
  exact h e _

end Phi44.Proofs
