module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Observation
public import SigmaModel.Proofs.Point.Dyadic.History
public import SigmaModel.Statements.Mob.Cells
public import SigmaModel.Proofs.Mob.ProjectionGram.Product

/-! FieldLiftLocal, L8014–L8018: transfer the observation estimate to the comparison history. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

/-- Any property of the joint law through level `k` passes between two square chains with the same
sides through that level. `rectChain_level_congr` is the case of one level. -/
theorem rectChain_history_congr {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (k : ℕ)
    (T T' : ℕ → ℕ) [∀ i, NeZero (T i)] [∀ i, NeZero (T' i)] (h : ∀ i ≤ k, T i = T' i)
    (P : ∀ (τ : Fin (k + 1) → ℕ) [∀ i, NeZero (τ i)],
      Measure (∀ i, Config (Site (τ i) (τ i)) n) → Prop)
    (hP : P (fun i => T i) ((rectChain T T).locHistoryLaw (n := n) g b β k)) :
    P (fun i => T' i) ((rectChain T' T').locHistoryLaw (n := n) g b β k) := by
  let law : ∀ (τ : Fin (k + 1) → ℕ) [∀ i, NeZero (τ i)],
      Measure (∀ i, Config (Site (τ i) (τ i)) n) := fun τ _ =>
    (Measure.pi fun i => productUnif (Site (τ i) (τ i)) n).withDensity fun q =>
      ENNReal.ofReal (Real.exp (-periodEnergy (Periods.square (τ 0) (τ 0)).proj β (q 0)) /
          periodPartition (Periods.square (τ 0) (τ 0)).proj n β *
        ∏ i : Fin k, ∏ Y, (g i).blockKernel (b i)
          (fun j => (q i.castSucc ((Periods.square (τ i.castSucc) (τ i.castSucc)).siteOf (g i)
            (Periods.square (τ i.succ) (τ i.succ)) Y j) : Amb n)) (q i.succ Y))
  have key : ∀ (τ τ' : Fin (k + 1) → ℕ) [∀ i, NeZero (τ i)] [∀ i, NeZero (τ' i)], τ = τ' →
      P τ (law τ) → P τ' (law τ') := by
    intro τ τ' _ _ e hp
    subst e
    exact hp
  exact key (fun i => T i) (fun i => T' i) (funext fun i => h i (Nat.lt_succ_iff.1 i.2)) hP


variable {T : ℕ → ℕ} [∀ i, NeZero (T i)] {n J k L : ℕ} [NeZero L]

local notation "X" => rectChain T T

/-- A raw corner at the selected level is the wrapped corner of any plane
representative of that level's site. -/
theorem observed_corner {φ : ℝ → ℝ} (hc : (X).IsCompatible
    (fun _ => ordinaryGrid φ L) J) (hk : k ≤ J) (z : Lattice) :
    let a := (X).per k |>.proj z
    square (fieldCorner (T 0) (T 0) (L^k) z) (L^k) =
      square (((L^k * a.1.val : ℕ) : ZMod (T 0)),
        ((L^k * a.2.val : ℕ) : ZMod (T 0))) (L^k) := by
  intro a
  let v : Lattice := ![(a.1.val : ℤ), (a.2.val : ℤ)]
  have hv : ((X).per k).proj v = a := by
    ext <;> simp [v,Periods.square]
  have he : fieldCorner (T 0) (T 0) (L^k) v =
      (((L^k * a.1.val : ℕ) : ZMod (T 0)), ((L^k * a.2.val : ℕ) : ZMod (T 0))) := by
    ext <;> simp [v,fieldCorner,Bg.reduceSite]
  rw [← he]
  ext x
  rw [← owner_cell (NeZero.pos L) hc k hk z x, ← owner_cell (NeZero.pos L) hc k hk v x, hv]

/-- An observation estimate on tower sides transfers to every compatible history
through the selected scale. -/
theorem observed_bound {φ : ℝ → ℝ} (hn : 3 ≤ n) (g : ℕ → StepGrid)
    (b Ag : ℕ → ℝ) (β p C : ℝ) (hk : k ≤ J)
    (hc : (X).IsCompatible g J) (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (hc' : (X).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (htower : let t := towerSide L (T k) k
      let Y := rectChain t t
      ∀ a : Y.Grp k,
        eLpNorm (fun q : Y.LocHistory k n =>
          meanDir (q 0) (square (((L^k*a.1.val : ℕ) : ZMod (t 0)),
            ((L^k*a.2.val : ℕ) : ZMod (t 0))) (L^k)) -
          (q ⟨k,Nat.lt_succ_self k⟩ a : Amb n))
            (ENNReal.ofReal p) (Y.locHistoryLaw g b β k) ≤ ENNReal.ofReal C)
    (z : Lattice) :
    eLpNorm (fun q : (X).LocHistory J n =>
      (q ⟨k,by omega⟩ (((X).per k).proj z) : Amb n) -
        meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k)))
      (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ≤ ENNReal.ofReal C := by
  let t := towerSide L (T k) k
  let P (τ : Fin (k+1) → ℕ) [∀ i, NeZero (τ i)]
      (μ : Measure (∀ i, Config (Site (τ i) (τ i)) n)) :=
    ∀ a : Site (τ ⟨k,Nat.lt_succ_self k⟩) (τ ⟨k,Nat.lt_succ_self k⟩),
      eLpNorm (fun q => meanDir (q 0) (square (((L^k*a.1.val : ℕ) : ZMod (τ 0)),
        ((L^k*a.2.val : ℕ) : ZMod (τ 0))) (L^k)) -
        (q ⟨k,Nat.lt_succ_self k⟩ a : Amb n)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C
  have ht : ∀ i ≤ k, t i = T i :=
    towerSide_of_chain L T k (fun i hi => (rectChain_sides φ L T T J hc' i (hi.trans_le hk)).1)
  have hP := rectChain_history_congr g b β k t T ht P htower
  let r : (X).LocHistory J n → (X).LocHistory k n := fun q j => q (Fin.castLE (by omega) j)
  have hmap := LocHistoryRestriction.proof n hn g Ag b β J X hc hr k hk
  have hpres : MeasurePreserving r ((X).locHistoryLaw g b β J) ((X).locHistoryLaw g b β k) :=
    ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply _, hmap⟩
  let a := ((X).per k).proj z
  let F (q : (X).LocHistory k n) :=
    meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k)) -
      (q ⟨k,Nat.lt_succ_self k⟩ a : Amb n)
  have hread : Measurable (fun q : (X).LocHistory k n =>
      (q ⟨k,Nat.lt_succ_self k⟩ a : Amb n)) :=
    continuous_subtype_val.measurable.comp
      ((measurable_pi_apply a).comp (measurable_pi_apply (⟨k,Nat.lt_succ_self k⟩ : Fin (k+1))))
  have hmean : Measurable (fun q : (X).LocHistory k n =>
      meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k))) :=
    (MobProjectionGramAux.measurable_meanDir _).comp (measurable_pi_apply 0)
  have hF : Measurable F := hmean.sub hread
  have hb : eLpNorm F (ENNReal.ofReal p) ((X).locHistoryLaw g b β k) ≤ ENNReal.ofReal C := by
    have hZ := observed_corner hc' hk z
    dsimp only at hZ
    have hEq : F = fun q : (X).LocHistory k n =>
        meanDir (q 0) (square (((L^k*a.1.val : ℕ) : ZMod (T 0)),
          ((L^k*a.2.val : ℕ) : ZMod (T 0))) (L^k)) -
          (q ⟨k,Nat.lt_succ_self k⟩ a : Amb n) := by
      funext q
      unfold F
      exact congrArg (fun Z : Finset (Site (T 0) (T 0)) =>
        meanDir (q 0) Z - (q ⟨k,Nat.lt_succ_self k⟩ a : Amb n)) hZ
    rw [hEq]
    exact hP a
  have he := eLpNorm_map_measure (p := ENNReal.ofReal p)
    (hF.aestronglyMeasurable (μ := ((X).locHistoryLaw g b β J).map r))
    hpres.measurable.aemeasurable
  rw [hpres.map_eq] at he
  have hnorm : eLpNorm (F ∘ r) (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ≤
      ENNReal.ofReal C := he.symm.trans_le hb

  have he' : (fun q : (X).LocHistory J n =>
      (q ⟨k,by omega⟩ a : Amb n) -
        meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k))) = -(F ∘ r) := by
    funext q
    simp [F,r]
    rfl
  change eLpNorm (fun q : (X).LocHistory J n => (q ⟨k,by omega⟩ a : Amb n) -
    meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k))) _ _ ≤ _
  rw [he', eLpNorm_neg]
  exact hnorm

/-- Conditional averaging transfers the neighboring observation estimate to the
exterior field used in the cell residual. -/
theorem neighbor_mean_bound {φ : ℝ → ℝ} (hn : 3 ≤ n) (b Ag : ℕ → ℝ) (β p C : ℝ)
    (hp : 1 ≤ p) (hk : k ≤ J)
    (hc : (X).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hr : ∀ j < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j)
    (z : Lattice)
    (hx : ((X).per k).proj z + ((X).per k).step 0 ≠ ((X).per k).proj z)
    (hobs : eLpNorm (fun q : (X).LocHistory J n =>
      (q ⟨k,by omega⟩ (((X).per k).proj (z+Bg.latticeStep 0)) : Amb n) -
        meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) (z+Bg.latticeStep 0)) (L^k)))
      (ENNReal.ofReal p) ((X).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) ≤
      ENNReal.ofReal C) :
    let g := fun _ : ℕ => ordinaryGrid φ L
    let a := fieldCorner (T 0) (T 0) (L^k) z
    let Z := square a (L^k)
    let v := fun q : (X).LocHistory J n =>
      (q ⟨k,by omega⟩ (((X).per k).proj z + ((X).per k).step 0) : Amb n)
    let W := forwardMean g b v
    let V := exteriorMean β Z W
    Measurable V ∧ (∀ q, ‖V q‖ ≤ 1) ∧
      (∀ q q', Set.EqOn q q' (Z : Set (Site (T 0) (T 0)))ᶜ → V q = V q') ∧
      eLpNorm (fun q => V q - mobRightDir a (L^k) q)
        (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal C := by
  intro g a Z v W V
  have hv : Measurable v := continuous_subtype_val.measurable.comp
    ((measurable_pi_apply _).comp (measurable_pi_apply (⟨k,by omega⟩ : Fin (J+1))))
  have hb (q : (X).LocHistory J n) : ‖v q‖ ≤ 1 :=
    (mem_sphere_zero_iff_norm.mp (q ⟨k,by omega⟩
      (((X).per k).proj z + ((X).per k).step 0)).property).le
  obtain ⟨hW,hWb⟩ := forwardMean_bounded g b Ag β (by omega) hr v hv 1 hb
  obtain ⟨hVm,hVe,hVb⟩ := exteriorMean_bounded (by omega) β Z W hW 1 hWb
  refine ⟨hVm,hVb,hVe,?_⟩
  have he := observed_cell_exterior (NeZero.pos L) b Ag β hn hc hr
    (⟨k,by omega⟩ : Fin (J+1)) z _ hx
  have he' : W =ᵐ[torusLaw β (T 0) (T 0) n] V := he
  rw [eLpNorm_congr_ae (he'.mono fun q hq =>
    congrArg (fun e => e - mobRightDir a (L^k) q) hq.symm)]
  let F := fun q : (X).LocHistory J n => v q - mobRightDir a (L^k) (q 0)
  have hF : Measurable F := hv.sub
    ((MobProjectionGramAux.measurable_meanDir _).comp (measurable_pi_apply 0))
  let : IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J) :=
    (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
  have hFb (q : (X).LocHistory J n) : ‖F q‖ ≤ 2 := by
    have hh : ‖mobRightDir a (L^k) (q 0)‖ ≤ 1 :=
      MobProjectionGramAux.meanDir_norm_le (q 0) _
    exact (norm_sub_le _ _).trans (by linarith [hb q, hh])
  have hm : MemLp F (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) :=
    MemLp.of_bound hF.aestronglyMeasurable 2 (.of_forall hFb)
  have h := forwardMean_gap g b Ag β (by omega) hr hp v hv 1 hb (mobRightDir a (L^k)) hm
  rw [LocReflectionProof.rectangular_marginal_zero T T g b β (by omega : 0 < n)] at h
  refine h.trans ?_
  have hcorner : fieldCorner (T 0) (T 0) (L^k) (z+Bg.latticeStep 0) =
      a + (((L^k : ℕ) : ZMod (T 0)),0) := by
    ext <;> simp [a,fieldCorner,Bg.reduceSite,Bg.latticeStep,mul_add]
  have hsite : ((X).per k).proj (z+Bg.latticeStep 0) =
      ((X).per k).proj z + ((X).per k).step 0 := by
    rw [map_add]
    rfl
  simp only [hsite,hcorner] at hobs
  exact hobs

end SigmaModel.FieldLiftLocalAux
