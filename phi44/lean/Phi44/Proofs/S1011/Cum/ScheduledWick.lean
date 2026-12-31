module

public import Phi44.Proofs.S1011.Cum.ScheduledMean
public import Phi44.Proofs.S1011.Cum.PosteriorWick

/-!
# Wick conditioning on the scheduled link

The posterior Wick identity in Lemma 11.7, paper line 3712, on the
actual sides of the two consecutive levels.
-/

public section

open scoped Matrix

namespace Phi44.Proofs.Cum

theorem transport_reference_wick {b N P k : ℕ} [NeZero b] [NeZero N] [NeZero P]
    (e : N = P) (i : ℕ) (ν t : ℝ) (y : Fin k → TorusSite N) :
    transportEnergy e (wickProduct (refCov b i N ν t) k y) =
      wickProduct (refCov b i P ν t) k (fun j => siteCast e (y j)) := by
  subst P
  rfl

theorem scheduled_wick_condExp (hQuad : GibbsLaw.quadratic.Stmt)
    (hChain : ReferenceChain.Stmt) (hComp : ReferenceChain.compose.Stmt)
    (b Q M i : ℕ) [NeZero b] [NeZero Q] (ho : Odd b) (hi : i < M)
    (ν θ : ℝ) (hν : 0 < ν) (hθ : 0 < θ)
    (hC : (refCov b i (b * levelSide Q b M (i + 1)) ν (schedAt b M θ i)).PosDef)
    (hD : (refCov b (i + 1) (levelSide Q b M (i + 1)) ν (schedAt b M θ (i + 1))).PosDef)
    (y : Fin 4 → TorusSite (levelSide Q b M i)) (z : TorusField (levelSide Q b M (i + 1))) :
    let V := refQuad b i (levelSide Q b M i) ν (schedAt b M θ i)
    let F := wickProduct (refCov b i (levelSide Q b M i) ν (schedAt b M θ i)) 4 y
    let J := scheduledMean b Q M i (i + 1) (Nat.le_succ _) hi ν θ
    condExp b (toStep hi V) (toStep hi F) z = contract (fun _ => Jᵀ)
      (fun u => wickProduct (refCov b (i + 1) (levelSide Q b M (i + 1)) ν (schedAt b M θ (i + 1))) 4 u z) y := by
  let N := levelSide Q b M (i + 1)
  let t := schedAt b M θ i
  let t' := schedAt b M θ (i + 1)
  let e := levelSide_succ Q b M i hi
  have ht : 0 < t := mul_pos hθ (zpow_pos (by exact_mod_cast NeZero.pos b) _)
  have he : t' = (b : ℝ) ^ 2 * t := by
    have hh := scheduled_mass_div (b := b) M i (i + 1) (Nat.le_succ _) θ
    rw [show i + 1 - i = 1 by omega, pow_one, div_eq_iff (pow_ne_zero 2 (by exact_mod_cast NeZero.ne b))] at hh
    exact hh.trans (mul_comm _ _)
  have hD' : (refCov b (i + 1) N ν ((b : ℝ) ^ 2 * t)).PosDef := he ▸ hD
  have transport_quad {L P : ℕ} [NeZero L] [NeZero P] (h : L = P) :
      transportEnergy h (refQuad b i L ν t) = refQuad b i P ν t := by
    subst P
    rfl
  dsimp only
  rw [toStep, toStep, transport_quad, transport_reference_wick]
  have hw := condExp_reference_wickProduct hQuad hChain b ho i N ν t hν ht hC hD'
    (fun j => siteCast e (y j)) z
  change condExp b (refQuad b i (b * N) ν t) _ z = _ at hw
  change condExp b (refQuad b i (b * N) ν t) _ z = _
  rw [hw]
  rw [← he]
  unfold contract
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  change refJ b i N ν t (siteCast e (y j)) (u j) =
    scheduledMean b Q M i (i + 1) (Nat.le_succ _) hi ν θ (y j) (u j)
  exact (scheduledMean_link hComp b Q M i ho hi hν hθ (y j) (u j)).symm

end Phi44.Proofs.Cum
