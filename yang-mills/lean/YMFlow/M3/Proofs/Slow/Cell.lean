module

public import YMFlow.M3.Proofs.Slow.Itil

/-!
# l.slow, helper: the cell decomposition of the fine links

Every fine link is `c + bz` for one link `c` of the cell `{0,…,b-1}⁴` and one `z ∈ ℤ⁴`; for a kernel invariant under the
coarse translations, the sum over the fine links of a column is the sum over the cell of row sums.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ}

/-- The fine link of the cell with label `c`. -/
def cellLink {b : ℕ} (c : (Dir → Fin b) × Dir) : Link ℤ := (fun k => ((c.1 k : ℕ) : ℤ), c.2)

/-- The cell decomposition `e = c + bz`. -/
def cellE (b : ℕ) [NeZero b] : Link ℤ ≃ ((Dir → Fin b) × Dir) × Pt ℤ where
  toFun e := ((fun k => (Int.divModEquiv b (e.1 k)).2, e.2), fun k => (Int.divModEquiv b (e.1 k)).1)
  invFun p := (fun k => (Int.divModEquiv b).symm (p.2 k, p.1.1 k), p.1.2)
  left_inv e := by
    ext k
    · simp only
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
    · rfl
  right_inv p := by
    obtain ⟨⟨r, i⟩, z⟩ := p
    simp only [Equiv.apply_symm_apply]

theorem cellE_symm (b : ℕ) [NeZero b] (c : (Dir → Fin b) × Dir) (z : Pt ℤ) :
    (cellE b).symm (c, z) = ((cellLink c).1 + coarseZ b z, (cellLink c).2) := by
  simp only [cellE, Equiv.coe_fn_symm_mk, cellLink]
  ext k
  · simp only [Int.divModEquiv, Equiv.coe_fn_symm_mk, Pi.add_apply, coarseZ]; ring
  · rfl

/-- **Columns as sums over the cell of rows.** -/
theorem col_tsum {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (b : ℕ) [NeZero b]
    (G : Link ℤ → Link ℤ → E) (hT : ∀ u e f, G (e.1 + coarseZ b u, e.2) (f.1 + u, f.2) = G e f)
    (hs : ∀ e, Summable fun f => ‖G e f‖) (f : Link ℤ) :
    Summable (fun e => ‖G e f‖) ∧
      ∑' e, G e f = ∑ c : (Dir → Fin b) × Dir, ∑' z : Pt ℤ, G (cellLink c) (f.1 - z, f.2) := by
  have hpt : ∀ p : ((Dir → Fin b) × Dir) × Pt ℤ, G ((cellE b).symm p) f = G (cellLink p.1) (f.1 - p.2, f.2) := by
    rintro ⟨c, z⟩
    rw [cellE_symm, ← hT z (cellLink c) (f.1 - z, f.2), sub_add_cancel]
  have hinj : ∀ i : Dir, Function.Injective fun z : Pt ℤ => ((f.1 - z, i) : Link ℤ) := fun i z z' h => by
    simpa using congrArg Prod.fst h
  have hz : ∀ c : (Dir → Fin b) × Dir, Summable fun z : Pt ℤ => ‖G (cellLink c) (f.1 - z, f.2)‖ := fun c =>
    (hs (cellLink c)).comp_injective (hinj f.2)
  have hP : Summable fun p : ((Dir → Fin b) × Dir) × Pt ℤ => ‖G ((cellE b).symm p) f‖ := by
    simp only [hpt]
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hz, Summable.of_finite⟩
  refine ⟨(cellE b).symm.summable_iff.mp hP, ?_⟩
  rw [← (cellE b).symm.tsum_eq]
  simp only [hpt]
  rw [(Summable.of_norm (f := fun p : ((Dir → Fin b) × Dir) × Pt ℤ => G (cellLink p.1) (f.1 - p.2, f.2))
    (by simpa only [hpt] using hP)).tsum_prod' fun c => (hz c).of_norm, tsum_fintype]

/-- The sum over the links of direction `i`. -/
theorem fiber_tsum {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (H : Link ℤ → E)
    (hH : Summable fun g => ‖H g‖) (x : Pt ℤ) (i : Dir) :
    ∑' z : Pt ℤ, H (x - z, i) = ∑' g : Link ℤ, if g.2 = i then H g else 0 := by
  have hs : Summable fun g : Link ℤ => if g.2 = i then H g else 0 :=
    Summable.of_norm_bounded hH fun g => by split_ifs <;> simp
  rw [hs.tsum_prod' fun y => Summable.of_finite]
  simp only [tsum_fintype, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (Equiv.subLeft x).tsum_eq fun y => H (y, i)

end YMFlow.M3.Proofs.Slow
