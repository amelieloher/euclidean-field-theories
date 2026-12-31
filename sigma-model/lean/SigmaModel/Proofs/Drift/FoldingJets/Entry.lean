module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Drift.FoldingJets.Path
public import SigmaModel.Proofs.Drift.FoldingJets.TensorStructure
public import SigmaModel.Proofs.Drift.MapFolding.FoldEntries

/-!
# Entrywise time jets of the given plane map

Paper L2430–L2439. The prescribed plane path agrees near zero
with the limit path obtained from the uniform folding construction.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftFoldingJets

open DriftMapFold DriftMapRegularity

theorem time_jet_entry {d m : ℕ} (M : ℝ → DriftTensors d Lattice) (j : ℕ)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Lattice) (w : Fin m → Amb d) :
    (driftMapTimeJet M j).entry m I w =
      iteratedDeriv j (fun t => (M t).entry m I w) 0 := by
  rcases hm with rfl | rfl | rfl
  · exact (iteratedDeriv_mul_const_field _ _).symm
  · rfl
  · rfl

theorem fold_time_jet_entry {d q : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    (M : ℝ → DriftTensors d Lattice) (j : ℕ) (hq : q = 1 ∨ q = 3 ∨ q = 5) :
    driftFoldTensor P (fun I w => iteratedDeriv j (fun t => (M t).entry (q+1) I w) 0) =
      ((driftMapTimeJet M j).fold P).entry (q+1) := by
  have hm : q+1 = 2 ∨ q+1 = 4 ∨ q+1 = 6 := by omega
  have he : (fun I w => iteratedDeriv j (fun t => (M t).entry (q+1) I w) 0) =
      (driftMapTimeJet M j).entry (q+1) :=
    funext fun I => funext fun w => (time_jet_entry M j hm I w).symm
  rw [he]
  rcases hq with rfl | rfl | rfl
  · exact funext fun I => funext fun w => fold_quadratic_entry P _ I w
  · rfl
  · rfl

theorem quadratic_jet_summable {d : ℕ} (hd : 0 < d)
    (M : ℝ → DriftTensors d Lattice) (j : ℕ) {a J : ℝ} (ha : 0 < a) (hJ : 0 ≤ J)
    (hb : driftTensorNorm (fun x y => euclNorm (y-x)) a
      ((driftMapTimeJet M j).entry 2) ≤ ENNReal.ofReal J) (x : Lattice) :
    Summable (fun y => |(driftMapTimeJet M j).K x y|) := by
  let v : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hsum : Summable (fun y => J * Real.exp (-a * euclNorm (y-x))) :=
    (((Equiv.subRight x).summable_iff.mpr (summable_exp_lattice ha)).mul_left J)
  refine hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
  let I : Fin 2 → Lattice := ![x,y]
  have hD : euclNorm (y-x) ≤ ⨆ i, ⨆ l, euclNorm (I l-I i) :=
    (Finite.le_ciSup (fun l : Fin 2 => euclNorm (I l-I 0)) 1).trans
      (Finite.le_ciSup (fun i : Fin 2 => ⨆ l, euclNorm (I l-I i)) 0)
  have h := entry_abs_le hJ hb I (fun _ => v) (fun _ => hv.le)
  have h' : (driftMapTimeJet M j).entry 2 I (fun _ => v) = (driftMapTimeJet M j).K x y := by
    simp [DriftTensors.entry, I, hv]
  rw [h'] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr ha.le))) hJ)

theorem leading_square_exact {d L q : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (T : DriftTensors d Lattice) (U : DriftTensor d Lattice (q+1)) {b : ℝ}
    (hU : TensorFoldEstimate b 0 (fun s _ => driftSquareMap φ L s T 0 (q+1)) U)
    (s : ℕ) [NeZero s] (I : Fin (q+1) → Site s s) (w : Fin (q+1) → Amb d) :
    driftSquareMap φ L s T 0 (q+1) I w = driftFoldTensor (Periods.square s s) U I w := by
  let v := normalizedDirections w
  let P := Periods.square s s
  have he (J : Fin (q+1) → Lattice) : U J w = directionFactor w * U J v := by
    refine tendsto_nhds_unique (hU.limit J w) (((hU.limit J v).const_mul
      (directionFactor w)).congr fun s => ?_)
    exact (derivative_normalization _ _ w).symm
  have hfold : driftFoldTensor P U I w = directionFactor w * driftFoldTensor P U I v := by
    unfold driftFoldTensor
    simp_rw [he, tsum_mul_left]
  have hval := weighted_entry_le (show 0 ≤ 0 * Real.exp (-b*s) by simp) (hU.bound s)
    I v (normalizedDirections_norm w)
  rw [zero_mul] at hval
  have hzero : |driftSquareMap φ L s T 0 (q+1) I v - driftFoldTensor P U I v| = 0 := by
    have hp : 0 < Real.exp (b * ⨆ i, ⨆ l, P.dist (I i) (I l)) := Real.exp_pos _
    exact le_antisymm (nonpos_of_mul_nonpos_right hval hp) (abs_nonneg _)
  have heq := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  rw [hfold, ← heq]
  exact derivative_normalization _ _ w

theorem entry_jets_of_path {d L q : ℕ} [NeZero L] {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag)
    {h r a b J A : ℝ} (hh : 0 < h) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (T : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice)
    (hq : q = 1 ∨ q = 3 ∨ q = 5)
    (hM : ∀ᶠ u in 𝓝 (0 : ℝ), IsDriftPlaneMap φ L (T.eval u) u (M u))
    (hinput : ∀ u ∈ Ioo (-r) r, (∃ κ, (T.eval u).K = convKer κ) ∧
      IsDriftTensor h (T.eval u).F ∧ IsDriftTensor h (T.eval u).G)
    (U : ℝ → DriftTensor d Lattice (q+1))
    (hU : ∀ u ∈ Ioo (-r) r,
      TensorFoldEstimate b (A * |u|) (fun s _ => driftSquareMap φ L s (T.eval u) u (q+1))
        (U u))
    (hfinite : ∀ (s : ℕ) [NeZero s] I w u, u ∈ Ioo (-r) r →
      ContDiffAt ℝ 4 (fun t => driftSquareMap φ L s (T.eval t) t (q+1) I w) u ∧
      (∀ j ≤ 4, (∀ i, ‖w i‖ ≤ 1) →
        Real.exp (a * ⨆ i, ⨆ l, (Periods.square s s).dist (I i) (I l)) *
          |iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t (q+1) I w) u| ≤ J) ∧
      ∀ j ≤ 4, Real.exp (a * ⨆ i, ⨆ l, (Periods.square s s).dist (I i) (I l)) *
        |iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t (q+1) I w) u| ≤
          directionFactor w * J) :
    let R := (∑' z : Lattice, Real.exp (-(a / (2 * (q+1))) * euclNorm z)) ^ q
    (∀ j ≤ 2, driftTensorNorm (fun x y => euclNorm (y-x)) a
      ((driftMapTimeJet M j).entry (q+1)) ≤ ENNReal.ofReal J) ∧
    (q ≠ 1 → ∀ j ≤ 2, IsDriftTensor a ((driftMapTimeJet M j).entry (q+1))) ∧
    ∀ (s : ℕ) [NeZero s],
      let P := Periods.square s s
      (∀ I w, driftSquareMap φ L s (T.eval 0) 0 (q+1) I w =
        ((M 0).fold P).entry (q+1) I w) ∧
      ∀ j ≤ 2, driftTensorNorm P.dist 0
        (fun I w => iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t (q+1) I w) 0 -
          ((driftMapTimeJet M j).fold P).entry (q+1) I w) ≤
        ENNReal.ofReal ((8*A/(r/3)^2 + 20*(J+J*R)*(r/3)) * Real.exp (-(b/3)*s)) := by
  intro R
  let V (s : ℕ) [NeZero s] (t : ℝ) := driftSquareMap φ L s (T.eval t) t (q+1)
  have hm : q+1 = 2 ∨ q+1 = 4 ∨ q+1 = 6 := by omega
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, u ∈ Ioo (-r) r :=
    isOpen_Ioo.mem_nhds h0
  have he : ∀ᶠ u in 𝓝 (0 : ℝ), U u = (M u).entry (q+1) := by
    filter_upwards [hM, hnear] with u hu hu'
    funext I w
    exact tendsto_nhds_unique ((hU u hu').limit I w) (hu (q+1) hm I w)
  have hjet (j : ℕ) :
      (fun I w => iteratedDeriv j (fun t => U t I w) 0) =
        (driftMapTimeJet M j).entry (q+1) := by
    funext I w
    rw [time_jet_entry M j hm]
    have h' : (fun t => U t I w) =ᶠ[𝓝 0] (fun t => (M t).entry (q+1) I w) :=
      he.mono fun t ht => congrFun (congrFun ht I) w
    exact h'.iteratedDeriv_eq j
  obtain ⟨hUs, hUb⟩ := path_plane_bounds ha hJ V U
    (fun u hu => (hU u hu).limit) hfinite
  have hnorm (j : ℕ) (hj : j ≤ 2) : driftTensorNorm (fun x y => euclNorm (y-x)) a
      ((driftMapTimeJet M j).entry (q+1)) ≤ ENNReal.ofReal J := by
    rw [← hjet]
    exact hUb j (by omega) 0 h0
  refine ⟨hnorm, ?_, ?_⟩
  · intro hq₁ j hj
    refine ⟨(hnorm j hj).trans_lt ENNReal.ofReal_lt_top, ?_, ?_⟩
    · intro I
      rw [← hjet]
      exact time_jet_multilinear (fun t w => U t I w)
        (fun w => (hUs I w 0 h0).of_le (by exact_mod_cast (show j ≤ 3 by omega)))
        (hnear.mono fun t ht => square_map_limit_multilinear (T.eval t) t (U t)
          (hU t ht).limit I)
    · intro z I w
      rw [← hjet]
      have heq : (fun t => U t (fun i => z + I i) w) =ᶠ[𝓝 0] (fun t => U t I w) := by
        filter_upwards [hnear] with t ht
        obtain ⟨⟨κ,hK⟩, hF, hG⟩ := hinput t ht
        exact tendsto_nhds_unique ((hU t ht).limit (fun i => z+I i) w)
          (((hU t ht).limit I w).congr fun s =>
            (square_higher_translate hg hh (T.eval t) hK hF hG (by omega) t z I w).symm)
      exact heq.iteratedDeriv_eq j
  · intro s _ P
    constructor
    · intro I w
      have hU₀ : TensorFoldEstimate b 0 (fun s _ => V s 0) (U 0) := by
        simpa only [abs_zero, mul_zero] using hU 0 h0
      have h := leading_square_exact (T.eval 0) (U 0) hU₀ s I w
      rw [he.self_of_nhds] at h
      rcases hq with rfl | rfl | rfl
      · exact h.trans (fold_quadratic_entry P (M 0) I w)
      · exact h
      · exact h
    · intro j hj
      have H := path_fold_bound hr hr₁ ha hb hJ hA V U hU hUs hUb
        (fun s _ I w u hu => ⟨(hfinite s I w u hu).1, (hfinite s I w u hu).2.1⟩) s j hj
      have hfold := congrArg (driftFoldTensor P)
        ((hjet j).trans (funext fun I => funext fun w => time_jet_entry M j hm I w))
      rw [fold_time_jet_entry P M j hq] at hfold
      change driftTensorNorm P.dist 0
        (fun I w => iteratedDeriv j (fun t => V s t I w) 0 -
          driftFoldTensor P (fun K v => iteratedDeriv j (fun t => U t K v) 0) I w) ≤
        ENNReal.ofReal ((8*A/(r/3)^2 + 20*(J+J*R)*(r/3)) * Real.exp (-(b/3)*s)) at H
      rw [hfold] at H
      exact H

end SigmaModel.DriftFoldingJets
