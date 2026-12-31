module

public import SigmaModel.Proofs.Step.FormalContraction.Affine

/-!
# The five diagonal coefficient families
L1970–L1984. The affine coefficient of the quadratic diagonal vanishes,
and the subtractions in formalStep therefore leave precisely the predicted family.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

private theorem affine_sub_abs {F G : Gram Lattice Lattice}
    (hF : Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
      |coefFamily 1 F r * dispInner (r 0).1 (r 0).2|)
    (hG : Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
      |coefFamily 1 G r * dispInner (r 0).1 (r 0).2|) :
    affineCoef (F-G) = affineCoef F - affineCoef G := by
  simp only [affineCoef, coefFamily_sub, Pi.sub_apply, sub_mul, hF.of_abs.tsum_sub hG.of_abs]

private theorem earlier_one {p : ℕ × ℕ} (hp : p ∈ polyOrders) (h : p.1 = 2) :
    ∀ q ∈ polyOrders, q.1 = 1 → polyRank q < polyRank p := by
  intro q hq hq1
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
    simp_all [polyRank]

/-- The established summability and first-order identities for two plane inputs. -/
structure DiagonalData (I : FormalInput Lattice Lattice) (a : PolyCoef)
    (σ : ℕ × ℕ → ℝ) (K N : ℝ) : Prop where
  fine : I.fine = Periods.plane
  coarse : I.coarse = Periods.plane
  sym : I.sym = turnCodes ∨ I.sym = Finset.univ
  lawful : I.grid.IsLawful
  rates : ∀ p, 0 < σ p
  K_nonneg : 0 ≤ K
  rows : ∀ p, PredictionRows I.grid I.ops.pred (σ p) K
  mass : ∀ x, HasSum (I.ops.pred x) 1
  affine : ∀ x μ, HasSum (fun Y => I.ops.pred x Y * I.grid.centre Y μ) (x μ)
  boxI : InBox σ (fun _ => N) I.poly
  boxA : InBox σ (fun _ => N) a
  spin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0
  spin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a
  sumI : ∀ o q, q ∈ polyOrders → Formal.SummableThrough 7
    (fun r : Fin q.2 → Site 0 0 × Site 0 0 => I.poly q.1 q.2 r • I.polyAt o r)
  sumA : ∀ o q, q ∈ polyOrders → Formal.SummableThrough 7
    (fun r : Fin q.2 → Site 0 0 × Site 0 0 => a q.1 q.2 r • I.polyAt o r)
  meanI : I.HasPairSums
  meanA : ({I with poly := a} : FormalInput Lattice Lattice).HasPairSums
  affI2 : Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
    |coefFamily 1 (I.second 0) r * dispInner (r 0).1 (r 0).2|
  affI4 : Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
    |coefFamily 1 (I.fourth 0) r * dispInner (r 0).1 (r 0).2|
  affA2 : Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
    |coefFamily 1 (({I with poly := a} : FormalInput Lattice Lattice).second 0) r *
      dispInner (r 0).1 (r 0).2|
  affA4 : Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
    |coefFamily 1 (({I with poly := a} : FormalInput Lattice Lattice).fourth 0) r *
      dispInner (r 0).1 (r 0).2|

section Output

variable {I : FormalInput Lattice Lattice} {a : PolyCoef} {σ : ℕ × ℕ → ℝ} {K N : ℝ}

private abbrev Earlier (I : FormalInput Lattice Lattice) (a : PolyCoef) (p : ℕ × ℕ) : Prop :=
  ∀ q ∈ polyOrders, polyRank q < polyRank p → I.poly q.1 q.2 = a q.1 q.2

private theorem DiagonalData.mean_family (h : DiagonalData I a σ K N)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hE : Earlier I a p) :
    coefFamily p.2 (gramMean I.n I.ops.cov
      (-(I.term (2*p.1) 0 - ({I with poly := a} : FormalInput Lattice Lattice).term
        (2*p.1) 0))) =
      coefFamily p.2 (predictionSlot I 0 p (I.poly p.1 p.2 - a p.1 p.2)) := by
  apply diagonal_mean_family I a 0 p hp h.spin0 h.spin1 hE I.grid.block _ h.sumI h.sumA
  intro o ho
  rw [siteWeight_block I h.fine h.coarse h.lawful, ite_eq_right ho]

private theorem DiagonalData.same_term2 (h : DiagonalData I a σ K N)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hp1 : p.1 = 2) (hE : Earlier I a p) (Y : Lattice) :
    I.term 2 Y = ({I with poly := a} : FormalInput Lattice Lattice).term 2 Y :=
  term2_same I a h.spin0 h.spin1
    (fun q hq hq1 => hE q hq (earlier_one hp hp1 q hq hq1)) Y

private theorem DiagonalData.second_family (h : DiagonalData I a σ K N)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hp1 : p.1 = 1) (hE : Earlier I a p) :
    coefFamily p.2 (I.second 0 - ({I with poly := a} : FormalInput Lattice Lattice).second 0) =
      coefFamily p.2 (predictionSlot I 0 p (I.poly p.1 p.2 - a p.1 p.2)) := by
  rw [second_difference I a 0 ((h.meanI 0).1 2 (by decide)) ((h.meanA 0).1 2 (by decide))]
  simpa only [hp1, show 2*1=2 from rfl] using h.mean_family p hp hE

private theorem DiagonalData.fourth_family (h : DiagonalData I a σ K N)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hp1 : p.1 = 2) (hE : Earlier I a p) :
    coefFamily p.2 (I.fourth 0 - ({I with poly := a} : FormalInput Lattice Lattice).fourth 0) =
      coefFamily p.2 (predictionSlot I 0 p (I.poly p.1 p.2 - a p.1 p.2)) := by
  rw [fourth_difference I a 0 (h.same_term2 p hp hp1 hE)
    ((h.meanI 0).1 4 (by decide)) ((h.meanA 0).1 4 (by decide))]
  simpa only [hp1, show 2*2=4 from rfl] using h.mean_family p hp hE

theorem DiagonalData.alpha_eq (h : DiagonalData I a σ K N) (hEq : I.poly 1 2 = a 1 2) :
    (formalStep I).α = (formalStep {I with poly := a}).α := by
  have hp : (1,1) ∈ polyOrders := by decide
  have hE : Earlier I a (1,1) := by
    intro q hq hr
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp [polyRank] at hr
    exact hEq
  have hF := h.second_family (1,1) hp rfl hE
  change affineCoef (I.second 0) = affineCoef (({I with poly := a} :
    FormalInput Lattice Lattice).second 0)
  rw [← sub_eq_zero, ← affine_sub_abs h.affI2 h.affA2]
  unfold affineCoef
  rw [hF]
  exact affine_predictionSlot_one I h.fine h.coarse h.sym h.lawful (h.rates (1,1)).le
    (h.rows (1,1)) h.K_nonneg h.mass h.affine 1 _
    (bound_sub (h.boxI _ hp) (h.boxA _ hp))

theorem DiagonalData.zeta_eq (h : DiagonalData I a σ K N)
    (hEq : ∀ q ∈ polyOrders, q ≠ (2,1) → I.poly q.1 q.2 = a q.1 q.2) :
    (formalStep I).ζ = (formalStep {I with poly := a}).ζ := by
  have hp : (2,1) ∈ polyOrders := by decide
  have hE : Earlier I a (2,1) :=
    fun q hq hlt => hEq q hq (fun he => (Nat.lt_irrefl _) (he ▸ hlt))
  have hF := h.fourth_family (2,1) hp rfl hE
  change affineCoef (I.fourth 0) = affineCoef (({I with poly := a} :
    FormalInput Lattice Lattice).fourth 0)
  rw [← sub_eq_zero, ← affine_sub_abs h.affI4 h.affA4]
  unfold affineCoef
  rw [hF]
  exact affine_predictionSlot_one I h.fine h.coarse h.sym h.lawful (h.rates (2,1)).le
    (h.rows (2,1)) h.K_nonneg h.mass h.affine 2 _
    (bound_sub (h.boxI _ hp) (h.boxA _ hp))

private theorem DiagonalData.second_eq (h : DiagonalData I a σ K N)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hp1 : p.1 = 2) (hE : Earlier I a p) :
    I.second 0 = ({I with poly := a} : FormalInput Lattice Lattice).second 0 := by
  unfold FormalInput.second FormalInput.avgNoise
  rw [h.same_term2 p hp hp1 hE 0]

theorem DiagonalData.output_family (h : DiagonalData I a σ K N)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (hEarlier : ∀ q ∈ polyOrders, polyRank q < polyRank p → I.poly q.1 q.2 = a q.1 q.2) :
    (formalStep I).poly p.1 p.2 - (formalStep {I with poly := a}).poly p.1 p.2 =
      coefFamily p.2 (predictionSlot I 0 p (I.poly p.1 p.2 - a p.1 p.2)) := by
  let J : FormalInput Lattice Lattice := {I with poly := a}
  have hp' := hp
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · change coefFamily 2 (I.second 0) - coefFamily 2 (J.second 0) = _
    rw [← coefFamily_sub]
    exact h.second_family (1,2) hp' rfl hEarlier
  · have he := h.alpha_eq (hEarlier (1,2) (by decide) (by decide))
    change coefFamily 1 (I.second 0 - (formalStep I).α • I.energyCoef 2) -
      coefFamily 1 (J.second 0 - (formalStep J).α • J.energyCoef 2) = _
    rw [← coefFamily_sub, he]
    have henergy : J.energyCoef 2 = I.energyCoef 2 := rfl
    rw [henergy, show (I.second 0 - (formalStep J).α • I.energyCoef 2) -
      (J.second 0 - (formalStep J).α • I.energyCoef 2) = I.second 0 - J.second 0 by abel]
    exact h.second_family (1,1) hp' rfl hEarlier
  · change coefFamily 3 (I.fourth 0) - coefFamily 3 (J.fourth 0) = _
    rw [← coefFamily_sub]
    exact h.fourth_family (2,3) hp' rfl hEarlier
  · have he := h.alpha_eq (hEarlier (1,2) (by decide) (by decide))
    have hsecond := h.second_eq (2,2) hp' rfl hEarlier
    have henergy : J.energyCoef 4 = I.energyCoef 4 := rfl
    change coefFamily 2 (I.fourth 0 - (formalStep I).α • I.energyCoef 4 -
      (formalStep I).α • I.second 0) -
      coefFamily 2 (J.fourth 0 - (formalStep J).α • J.energyCoef 4 -
      (formalStep J).α • J.second 0) = _
    rw [← coefFamily_sub, he, henergy, hsecond]
    rw [show (I.fourth 0 - (formalStep J).α • I.energyCoef 4 -
      (formalStep J).α • J.second 0) -
      (J.fourth 0 - (formalStep J).α • I.energyCoef 4 -
      (formalStep J).α • J.second 0) = I.fourth 0 - J.fourth 0 by abel]
    exact h.fourth_family (2,2) hp' rfl hEarlier
  · have he := h.zeta_eq (fun q hq hne => hEarlier q hq (by
      simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp_all [polyRank]))
    have henergy : J.energyCoef 2 = I.energyCoef 2 := rfl
    change coefFamily 1 (I.fourth 0 - (formalStep I).ζ • I.energyCoef 2) -
      coefFamily 1 (J.fourth 0 - (formalStep J).ζ • J.energyCoef 2) = _
    rw [← coefFamily_sub, he, henergy]
    rw [show (I.fourth 0 - (formalStep J).ζ • I.energyCoef 2) -
      (J.fourth 0 - (formalStep J).ζ • I.energyCoef 2) = I.fourth 0 - J.fourth 0 by abel]
    exact h.fourth_family (2,1) hp' rfl hEarlier

end Output
end SigmaModel.FormalContraction
