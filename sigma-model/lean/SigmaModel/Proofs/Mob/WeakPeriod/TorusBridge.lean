module

public import SigmaModel.Proofs.FormCalc.Cost.Torus
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.Cost.Tuples.Relabel
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Cost.TraceLow.Subdivision
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub

/-!
# Torus cost bridge for MobCostWeakPeriod
L5385–L5389 and L5405. The full-volume conditional law is the torus law
after the canonical relabelling. Use the constant-rotation Hodge identity.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobWeakPeriod

open FormCalc

theorem torus_rotation_cost {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    hodgePairing (torusLaw β R R n) (r ^ 2 / β) (rotField A) =
      (R : ℝ) ^ 2 * rotCost (torusLaw β R R n) (β / r ^ 2) A := by
  let ν := torusLaw β R R n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β R R
  have hc : 0 < Fintype.card (Site R R) := by
    simp [Site, NeZero.pos R]
  have hU : oneCls ℝ ν (rotField A) =
      cls ν (rotArr (fun _ => 1) fun _ => A) := by
    unfold oneCls
    congr 1
    funext q I
    simp [rotArr, rotField]
  have hs : √(r ^ 2 / β) = r / √β := by
    rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [(Bg.LinkCosts.proof _ n ν hc).2 _ ((Bg.LinkCosts.proof _ n ν hc).1 A hA).1
    _ (by positivity)]
  simp only [hs, hU]
  rw [(CostTorus.proof ℝ n (by omega) β R R A hA).2 (r / √β) (by positivity)]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero]
  norm_num only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  rw [← WithLp.prod_norm_sq_eq_of_L2]
  have h := FormCalc.Cost.rotation_cost_pair ν hc β r hβ hr A hA
  rw [hU] at h
  simpa [minCost, Site, pow_two] using h.symm

/-- The canonical relabelling of the conditional law on the entire torus.
The proof follows `Bg.Laws.Tower.Tower.update_univ`. -/
theorem fullUpdate {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (η : Config (Site t w) n) :
    Bg.condUpdate β Finset.univ η = torusLaw β t w n := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let e := Equiv.subtypeUnivEquiv (fun x : Site t w => Finset.mem_univ x)
  let E := MeasurableEquiv.piCongrLeft (fun _ => Sph n) e
  have hE : MeasurePreserving E (productUnif (Finset.univ : Finset (Site t w)) n)
      (productUnif (Site t w) n) := measurePreserving_piCongrLeft (fun _ => sphUnif n) e
  have he : (fun q => glue Finset.univ q η) = ⇑E := by
    funext q x
    rw [glue_of_mem _ _ (Finset.mem_univ x)]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
      e q ⟨x, Finset.mem_univ x⟩).symm
  let F (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hw : Measurable F := by
    have hc : Continuous (torusEnergy (n := n) (t := t) (w := w) β) :=
      continuous_energyOn β _
    exact (Real.continuous_exp.comp hc.neg).measurable.ennreal_ofReal
  unfold Bg.condUpdate condLaw torusLaw
  have hfun : (fun q => ENNReal.ofReal (Real.exp (-energyOn β Finset.univ
      (glue Finset.univ q η)))) = F ∘ E := by
    rw [← he]
    rfl
  rw [hfun, he, Bg.LawTower.normalize_map _ hE.measurable]
  exact congrArg normalize (Bg.LawTower.map_withDensity_comp hE hw)

theorem fullCondCost {n R : ℕ} [NeZero R] (β w : ℝ)
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) :
    rotCost (condLaw β Finset.univ η) w A = rotCost (torusLaw β R R n) w A := by
  let e := Equiv.subtypeUnivEquiv (fun x : Site R R => Finset.mem_univ x)
  let E := MeasurableEquiv.piCongrLeft (fun _ => Sph n) e
  have he : (fun q => glue Finset.univ q η) = ⇑E := by
    funext q x
    rw [glue_of_mem _ _ (Finset.mem_univ x)]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
      e q ⟨x, Finset.mem_univ x⟩).symm
  have hE : MeasurePreserving E (condLaw β Finset.univ η) (torusLaw β R R n) :=
    ⟨E.measurable, by rw [← he]; exact fullUpdate β η⟩
  apply CostTuples.rotCost_relabel e _ w A
  convert hE using 1
  funext q x
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
    e q (e.symm x)).symm.trans (by simp [E])

theorem fullSquare {R : ℕ} [NeZero R] :
    square (0 : Site R R) R = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  exact CostTuples.mem_square_coords.mpr
    ⟨x.1.val, ZMod.val_lt _, x.2.val, ZMod.val_lt _, by
      simp [CostTuples.squareCorner]⟩

theorem tracePart_torus {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (η : Config (Site R R) n) :
    CostTraceLow.tracePart β r Finset.univ Finset.univ η =
      ∑ p ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β)
        (rotField (planeGen p.1 p.2)) := by
  classical
  unfold CostTraceLow.tracePart
  apply Finset.sum_congr rfl
  intro p _
  have hA : (planeGen p.1 p.2).transpose = -planeGen p.1 p.2 := by
    simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  have he : CostTraceLow.rotationOn (Finset.univ : Finset (Site R R))
      (planeGen p.1 p.2) = rotArr (fun _ => 1) (fun _ => planeGen p.1 p.2) := by
    funext q I
    simp [CostTraceLow.rotationOn, rotArr, oneArr]
  rw [he, ← (BoxCost.proof n R R (by omega) β r hβ hr Finset.univ
    Finset.univ_nonempty η _ hA).2.1, fullCondCost, torus_rotation_cost hn hβ hr _ hA]
  simp [Site, pow_two]

/-- L5385–L5389, summed over the coordinate planes using the trace estimate. -/
theorem torusUpper {n R s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s)
    (hdvd : s ∣ R) {β r h p M : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hr : h ≤ r) (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hmom : ∀ a : Site R R, eLpNorm (FormCalc.traceRatio (n := n) β h a s)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal M) :
    (∑ q ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β)
      (rotField (planeGen q.1 q.2))) ≤ ((n : ℝ) - 1) * (R : ℝ) ^ 2 * M := by
  obtain ⟨m, hm⟩ := hdvd
  have hR : 0 < R := NeZero.pos _
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
    omega
  let I := Fin m × Fin m
  let c : I → Site R R := CostTuples.childSquareCorner 0 s
  have ht := CostTuples.child_squares (m := m) (v := s) (R := R) hm.ge hs 0
  rw [← hm, fullSquare] at ht
  have hc : (Finset.univ : Finset (Site R R)).card = Fintype.card I * s ^ 2 := by
    simp [I, Site, hm, pow_two]
    ac_rfl
  have hm' := CostTraceLow.tracePart_moment FormCalc.CostSub.proof
    FormCalc.TraceRatioBounds.proof hn hs (Nat.le_of_dvd hR ⟨m, hm⟩)
    hβ hh hr hp hM Finset.univ Finset.univ I c ht.2.1
    (fun i => ⟨(ht.1 i).1, (ht.1 i).1⟩) ht.2.2 hc (fun i => hmom (c i))
  let ν := torusLaw β R R n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β R R
  let S := ∑ q ∈ planes n, hodgePairing ν (r ^ 2 / β) (rotField (planeGen q.1 q.2))
  have he : CostTraceLow.tracePart (n := n) β r Finset.univ Finset.univ = fun _ => S :=
    funext fun η => tracePart_torus hn hβ (hh.trans_le hr) η
  rw [he, eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero ν),
    measure_univ, ENNReal.one_rpow, mul_one] at hm'
  have hd : 0 ≤ ((n : ℝ) - 1) * (R : ℝ) ^ 2 * M := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    positivity
  have hS : 0 ≤ S := by
    obtain ⟨η⟩ := nonempty_of_isProbabilityMeasure ν
    have h := CostTraceLow.tracePart_nonneg β r Finset.univ Finset.univ η
    rwa [he] at h
  rw [Real.enorm_eq_ofReal hS] at hm'
  exact (ENNReal.ofReal_le_ofReal_iff hd).mp (by
    simpa [Site, pow_two, S, ν] using hm')

end SigmaModel.MobWeakPeriod
