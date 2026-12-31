module

public import SigmaModel.Proofs.Drift.Ward.Series
public import SigmaModel.Proofs.Drift.Ward.Remainder

/-!
# DriftWardIdentity

The two leading identities and the order-one quartic identity of L2350–2356
hold on squares and pass to the plane by absolute convergence of the folds.
-/

public section

namespace SigmaModel

noncomputable section

open Filter
open scoped Topology

namespace DriftWard

private theorem entry_fold {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    (T : DriftTensors d Lattice) (hn : n = 1 ∨ n = 3 ∨ n = 5) :
    (T.fold P).entry (n + 1) = driftFoldTensor P (T.entry (n + 1)) := by
  rcases hn with rfl | rfl | rfl
  · funext I w
    simp only [DriftTensors.entry, DriftTensors.fold, driftFoldTensor, Fin.cons_zero, foldKernel]
    let e : ((i : Fin 1) → {z : Lattice // P.proj z = I i.succ}) ≃
        {z : Lattice // P.proj z = I 1} :=
      Equiv.piUnique (fun i : Fin 1 => {z : Lattice // P.proj z = I i.succ})
    rw [← tsum_mul_right]
    exact (e.tsum_eq (fun z => T.K (P.lift (I 0)) z.val * inner ℝ (w 0) (w 1))).symm
  · rfl
  · rfl

private theorem fold_entry_two_tendsto {d : ℕ} (T : DriftTensors d Lattice) {h : ℝ}
    (hh : 0 < h)
    (hK : ∃ k, T.K = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    (I : Fin 2 → Lattice) (w : Fin 2 → Amb d) :
    Tendsto (fun s => (T.fold (squarePeriods s)).entry 2 ((squarePeriods s).proj ∘ I) w)
      atTop (𝓝 (T.entry 2 I w)) := by
  simp only [entry_fold _ _ (Or.inl rfl)]
  refine tendsto_foldTensor _ ?_ I w ?_
  · obtain ⟨k, hk, _⟩ := hK
    intro a J v
    simp [DriftTensors.entry, hk, convKer, add_sub_add_left_eq_sub]
  · let e := Equiv.funUnique (Fin 1) Lattice
    have hrow := (summable_convRow hh hK (I 0)).mul_right |inner ℝ (w 0) (w 1)|
    have hs : Summable (fun z : Fin 1 → Lattice =>
        |T.K (I 0) (z 0)| * |inner ℝ (w 0) (w 1)|) := e.summable_iff.mpr hrow
    have hidx : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    simpa only [hidx, DriftTensors.entry, Fin.cons_zero, Fin.cons_succ, abs_mul] using hs

private theorem fold_entry_high_tendsto {d n : ℕ} (T : DriftTensors d Lattice) {h : ℝ}
    (hh : 0 < h) (hn : n = 3 ∨ n = 5) (hT : IsDriftTensor h (T.entry (n + 1)))
    (I : Fin (n + 1) → Lattice) (w : Fin (n + 1) → Amb d) :
    Tendsto (fun s => (T.fold (squarePeriods s)).entry (n + 1) ((squarePeriods s).proj ∘ I) w)
      atTop (𝓝 (T.entry (n + 1) I w)) := by
  simp only [entry_fold _ _ (Or.inr hn)]
  let L (z : Fin n → Lattice) : Fin (n + 1) → Lattice := Fin.cons (I 0) z
  exact tendsto_foldTensor _ hT.2.2 I w
    (summable_anchored hh hT w L 0 (I 0) Fin.succ (fun _ => rfl) (fun _ _ => rfl))

private theorem planeWard {d n : ℕ} (T : DriftTensors d Lattice) {h : ℝ} (hh : 0 < h)
    (hK : ∃ k, T.K = convKer k ∧ Summable (fun x => |k x| * Real.exp (h * euclNorm x)))
    (hF : IsDriftTensor h T.F) (hn : n = 2 ∨ n = 4)
    (hT : IsDriftTensor h (T.entry (n + 2)))
    (hW : ∀ s : ℕ, HasDriftWardAt (T.fold (squarePeriods s)) (n + 1)) :
    HasDriftWardAt T (n + 1) := by
  intro I u w
  let v : Fin (n + 2) → Amb d := Fin.cons w u
  let f (x : Lattice) := T.entry (n + 2) (Fin.cons x I) v
  have hs := summable_anchoredList hh hT (I 0) v
  have hf : Summable f := by
    have hf' := hs.of_abs.comp_injective (i := fun x => Fin.cons x (Fin.tail I))
      (fun _ _ e => congrFun e 0)
    refine hf'.congr fun x => ?_
    change T.entry (n + 2) (anchoredList (I 0) (Fin.cons x (Fin.tail I))) v = f x
    simp [anchoredList, f]
  have hsum := tendsto_sum_foldTensor (T.entry (n + 2)) hT.2.2 I v hs
  have hdeg : n + 1 = 3 ∨ n + 1 = 5 := by omega
  have hfold (s : ℕ) := entry_fold (squarePeriods s) T (Or.inr hdeg)
  simp_rw [← hfold] at hsum
  have hR := tendsto_wardRemainder T I u w (fun l hl J v' => by
    have hm : l = 1 ∨ l = 3 := by simpa using (Finset.mem_filter.mp hl).1
    rcases hm with rfl | rfl
    · exact fold_entry_two_tendsto T hh hK J v'
    · exact fold_entry_high_tendsto T hh (Or.inl rfl) hF J v')
  have hsame : (fun s => -driftWardRemainder (T.fold (squarePeriods s))
      ((squarePeriods s).proj ∘ I) u w) =ᶠ[atTop]
        fun s => ∑ x, (T.fold (squarePeriods s)).entry (n + 2)
          (Fin.cons x ((squarePeriods s).proj ∘ I)) v := by
    exact Filter.Eventually.of_forall fun s => by
      have he := (hW s ((squarePeriods s).proj ∘ I) u w).tsum_eq
      rw [tsum_fintype] at he
      exact he.symm
  have heq := tendsto_nhds_unique hsum (hR.neg.congr' hsame)
  exact heq ▸ hf.hasSum

end DriftWard

theorem DriftWardIdentity.proof : DriftWardIdentity.Stmt := by
  classical
  intro d _ F κ _ a σ C ha T h hh hK hF₀ hF₁ hG hjet
  let A : DriftTensors d Lattice := ⟨T.K 0, T.F 0, T.G⟩
  let B : DriftTensors d Lattice := ⟨T.K 1, T.F 1, 0⟩
  have hF (j : Fin 2) : IsDriftTensor h (T.F j) := by fin_cases j <;> assumption
  have hW (s : ℕ) [NeZero s] (hs : 3 ≤ s) :
      HasDriftWard (A.fold (Periods.square s s)) ∧
        HasDriftWardAt (B.fold (Periods.square s s)) 3 :=
    DriftWard.squareWardSlices ha hh hK hF hjet s hs
  have hW' (s : ℕ) : HasDriftWard (A.fold (Periods.square (s + 3) (s + 3))) ∧
      HasDriftWardAt (B.fold (Periods.square (s + 3) (s + 3))) 3 :=
    hW (s + 3) (by omega)
  exact ⟨⟨DriftWard.planeWard A hh (hK 0) hF₀ (Or.inl rfl) hF₀ (fun s => (hW' s).1.1),
    DriftWard.planeWard A hh (hK 0) hF₀ (Or.inr rfl) hG (fun s => (hW' s).1.2)⟩,
    DriftWard.planeWard B hh (hK 1) hF₁ (Or.inl rfl) hF₁ (fun s => (hW' s).2), hW⟩

end

end SigmaModel
