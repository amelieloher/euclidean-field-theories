module

public import YMFlow.M456.Statements.Common
public import YMFlow.M456.Proofs.RootComparisons.Path
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: the transport between two links of `Y_r`

For points `x = z + a`, `y = z + b` of `Y_r` (`|a_i|, |b_i| ≤ r`, `L > 4r`) the fixed path of `V[x,y]`
(`transportProd`) is the path of `pathProd` from `a` or from `b` in `ℤ⁴`, its links are internal links
of `Y_r`, and `‖V[x,y] - 1‖ ≤ Σ ‖V_l - 1‖` over its `Σ_i |b_i - a_i|` links.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {L : ℕ+}

theorem proj_smul_unit (s : ℤ) (i : Dir) : proj L (s • unit i) = (s : Torus L) • unit i := by
  funext j
  simp only [proj, Pi.smul_apply, unit, smul_eq_mul]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem segLink_proj (z : Pt (Torus L)) (p : Pt ℤ) (i : Dir) (t : ℤ) (s : ℕ) :
    segLink (z + proj L p) i t s = linkAt z (segLink p i t s) := by
  unfold segLink linkAt
  split_ifs
  · simp only [Prod.mk.injEq, and_true]
    rw [YMFlow.Lib.Misc.proj_add, ← add_assoc]
    congr 1
    have := proj_smul_unit (L := L) (s : ℤ) i
    simpa using this.symm
  · simp only [Prod.mk.injEq, and_true]
    rw [YMFlow.Lib.Misc.proj_sub, add_sub_assoc]
    congr 2
    have := proj_smul_unit (L := L) (((s + 1 : ℕ) : ℤ)) i
    simpa using this.symm

theorem pathPt_proj (z : Pt (Torus L)) (a d : Pt ℤ) (k : ℕ) :
    pathPt (z + proj L a) d k = z + proj L (pathPt a d k) := by
  unfold pathPt
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, proj, Int.cast_add, Int.cast_sum, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, unit, smul_eq_mul]
    by_cases h : j = l
    · subst h; simp
    · simp [h]
  · simp

/-- The coordinates of the intermediate points of a path in `ℤ⁴`. -/
theorem pathPt_apply (a d : Pt ℤ) (k j : Dir) :
    pathPt a d k j = a j + if j < k then d j else 0 := by
  fin_cases k <;> fin_cases j <;> simp [pathPt, Fin.sum_univ_four, unit]

theorem add_smul_unit_apply (P : Pt ℤ) (c : ℤ) (k j : Dir) :
    (P + c • (unit k : Pt ℤ)) j = P j + if j = k then c else 0 := by
  by_cases h : j = k
  · subst h; simp [unit]
  · simp [unit, h]

/-- The links of the path from `a` to `a + d` are internal links of the cube. -/
theorem segLink_inBox {r : ℕ} {a d : Pt ℤ} (ha : InCube 0 r a) (had : InCube 0 r (a + d)) (k : Dir)
    {s : ℕ} (hs : s < (d k).natAbs) : InBox r (segLink (pathPt a d k) k (d k) s) := by
  have hc : ∀ j, -(r : ℤ) ≤ a j ∧ a j ≤ r ∧ -(r : ℤ) ≤ a j + d j ∧ a j + d j ≤ r := by
    intro j
    have h1 := abs_le.1 (by simpa using ha j)
    have h2 := abs_le.1 (by simpa using had j)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have key : ∀ (c : ℤ), (0 ≤ d k → 0 ≤ c ∧ c ≤ d k) → (d k < 0 → d k ≤ c ∧ c ≤ 0) →
      InCube 0 r (pathPt a d k + c • unit k) := by
    intro c h1 h2 j
    rw [Pi.zero_apply, sub_zero, add_smul_unit_apply, pathPt_apply, abs_le]
    obtain ⟨c1, c2, c3, c4⟩ := hc j
    by_cases hj : j = k
    · subst hj
      simp only [lt_irrefl, if_false, if_true, add_zero]
      rcases le_or_gt 0 (d j) with h | h
      · have := h1 h; constructor <;> omega
      · have := h2 h; constructor <;> omega
    · simp only [hj, if_false, add_zero]
      split_ifs <;> constructor <;> omega
  unfold segLink InBox Link.tgt
  split_ifs with ht
  · refine ⟨by simpa using key (s : ℤ) (fun _ => by omega) (fun h => by omega), ?_⟩
    have e : pathPt a d k + (s : ℤ) • unit k + unit k = pathPt a d k + ((s : ℤ) + 1) • unit k := by
      rw [add_smul, one_smul, add_assoc]
    simp only
    rw [e]
    exact key _ (fun _ => by omega) (fun h => by omega)
  · have e1 : pathPt a d k - (((s + 1 : ℕ) : ℤ)) • unit k = pathPt a d k + (-((s : ℤ) + 1)) • unit k := by
      rw [neg_smul, ← sub_eq_add_neg]; push_cast; rfl
    have e2 : pathPt a d k - (((s + 1 : ℕ) : ℤ)) • unit k + unit k =
        pathPt a d k + (-(s : ℤ)) • unit k := by
      rw [e1]; module
    simp only
    rw [e2, e1]
    exact ⟨key _ (fun h => by omega) (fun _ => by omega), key _ (fun h => by omega) (fun _ => by omega)⟩

theorem segPos_one (p : Pt (Torus L)) (i : Dir) (k : ℕ) :
    segPos (fun _ : Link (Torus L) => (1 : SU N)) p i k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [segPos, ih]

theorem segNeg_one (p : Pt (Torus L)) (i : Dir) (k : ℕ) :
    segNeg (fun _ : Link (Torus L) => (1 : SU N)) p i k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [segNeg, ih]

theorem pathProd_one (o : Pt (Torus L)) (d : Pt ℤ) :
    pathProd (fun _ : Link (Torus L) => (1 : SU N)) o d = 1 := by
  simp [pathProd, segProd, segPos_one, segNeg_one]

/-- `‖V[o, o+d] - 1‖ ≤ Σ ‖V_l - 1‖` over the links of the path, in the coordinates of `z`. -/
theorem norm_pathProd_sub_one (V : Field (Torus L) (SU N)) (z : Pt (Torus L)) (a d : Pt ℤ) :
    ‖Lib.SUChart.mat (pathProd V (z + proj L a) d) - 1‖ ≤
      ∑ k : Dir, ∑ s ∈ Finset.range (d k).natAbs,
                     ‖Lib.SUChart.mat (V (linkAt z (segLink (pathPt a d k) k (d k) s))) - 1‖ := by
  have h := norm_pathProd_sub (fun _ : Link (Torus L) => (1 : SU N)) V (z + proj L a) d
  rw [pathProd_one] at h
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [pathPt_proj, segLink_proj]
  rfl

theorem valMinAbs_rel {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {a b : Pt ℤ}
    (ha : InCube 0 r a) (hb : InCube 0 r b) (i : Dir) :
    ((z + proj L b) i - (z + proj L a) i).valMinAbs = b i - a i := by
  have e : (z + proj L b) i - (z + proj L a) i = ((b i - a i : ℤ) : Torus L) := by
    simp only [Pi.add_apply, proj]; push_cast; ring
  rw [e]
  have h1 := abs_le.1 (by simpa using ha i)
  have h2 := abs_le.1 (by simpa using hb i)
  have hL' : (4 * r : ℤ) < ((L : ℕ) : ℤ) := by exact_mod_cast hL
  exact YMFlow.Lib.Torus.valMinAbs_intCast_of_mem _ (by omega) (by omega)

/-- The transport `V[x,y]` between two points of `Y_r` is a product along a path of `ℤ⁴` between two points of
the cube with `Σ_i |b_i - a_i|` links, the same path for every field. -/
theorem transport_path {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {a b : Pt ℤ}
    (ha : InCube 0 r a) (hb : InCube 0 r b) :
    ∃ o d : Pt ℤ, InCube 0 r o ∧ InCube 0 r (o + d) ∧
      ∑ k, (d k).natAbs = ∑ k, (b k - a k).natAbs ∧
      ∀ V : Field (Torus L) (SU N),
        ‖Lib.SUChart.mat (transportProd V (z + proj L a) (z + proj L b)) - 1‖ ≤
          ∑ k : Dir, ∑ s ∈ Finset.range (d k).natAbs,
                         ‖Lib.SUChart.mat (V (linkAt z (segLink (pathPt o d k) k (d k) s))) - 1‖ := by
  unfold transportProd
  by_cases hlex : toLex (fun i => ((z + proj L a) i).val) ≤ toLex (fun i => ((z + proj L b) i).val)
  · refine ⟨a, b - a, ha, by simpa using hb, rfl, fun V => ?_⟩
    rw [if_pos hlex]
    have e : (fun i => ((z + proj L b) i - (z + proj L a) i).valMinAbs) = b - a :=
      funext fun i => valMinAbs_rel hL z ha hb i
    rw [e]
    exact norm_pathProd_sub_one V z a (b - a)
  · refine ⟨b, a - b, hb, by simpa using ha, ?_, fun V => ?_⟩
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.sub_apply, ← Int.natAbs_neg, neg_sub]
    rw [if_neg hlex]
    have e : (fun i => ((z + proj L a) i - (z + proj L b) i).valMinAbs) = a - b :=
      funext fun i => valMinAbs_rel hL z hb ha i
    rw [e]
    have h := norm_inv_sub_inv (pathProd V (z + proj L b) (a - b)) 1
    rw [inv_one] at h
    have h1 : Lib.SUChart.mat (1 : SU N) = 1 := rfl
    rw [h1] at h
    rw [h]
    exact norm_pathProd_sub_one V z b (a - b)

end YMFlow.M456.Proofs.RootComparisons
