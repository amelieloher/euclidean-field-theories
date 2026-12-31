module

public import YMFlow.M3.Proofs.Compare.Mat

/-!
# l.compare: the pairing over the coarse cell

`cs b u v = Σ_{x in the cell} u(x)v(x)` over the slots whose site has the cell point `0`. A covariant matrix with
exponential decay moves from one covariant vector of polynomial growth to the other (`cs_move`): the sum over the pairs
with the first slot in the cell equals the sum over the pairs with the second slot in the cell (`cell_move`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- The restriction of a vector to the slots of the cell at the origin. -/
@[expose] def cut (b : ℕ) (u : Vx N) : Vx N := fun x => if sCellPt b x.1 = 0 then u x else 0

/-- The pairing over the cell at the origin. -/
@[expose] def cs (b : ℕ) (u v : Vx N) : T3 := ∑' x : JSlot N, cut b u x * v x

/-- A vector covariant under the coarse translations. -/
abbrev Cv1 (X : Lie N) (b : ℕ) (u : Vx N) : Prop := Cv X (jointSiteSites b) fun s : Fin 1 → JSlot N => u (s 0)

/-- A matrix covariant under the coarse translations. -/
abbrev Cv2 (X : Lie N) (b : ℕ) (A : Mx N) : Prop := Cv X (jointSiteSites b) fun s : Fin 2 → JSlot N => A (s 0) (s 1)

theorem vd_cut (hb : 0 < b) (u : Vx N) : Vd (wJ b) (cut b u) := fun K => by
  classical
  obtain ⟨E, hE⟩ := (finite_cell hb).exists_finset
  refine ⟨∑ s ∈ E, ∑ α : LieIdx N, n3 (u (s, α)) * wJ b (s, α) ^ K,
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun α _ =>
      mul_nonneg (n3_nonneg _) (pow_nonneg (le_trans zero_le_one (wS_one_le _ _)) _), fun x => ?_⟩
  unfold cut
  split_ifs with h
  · have hx : x.1 ∈ E := (hE x.1).2 h
    have h1 : n3 (u x) * wJ b x ^ K = n3 (u (x.1, x.2)) * wJ b (x.1, x.2) ^ K := rfl
    rw [h1]
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ α : LieIdx N, n3 (u (s, α)) * wJ b (s, α) ^ K)
      (fun s _ => Finset.sum_nonneg fun α _ => mul_nonneg (n3_nonneg _)
        (pow_nonneg (le_trans zero_le_one (wS_one_le _ _)) _)) hx)
    exact Finset.single_le_sum (f := fun α => n3 (u (x.1, α)) * wJ b (x.1, α) ^ K)
      (fun α _ => mul_nonneg (n3_nonneg _) (pow_nonneg (le_trans zero_le_one (wS_one_le _ _)) _)) (Finset.mem_univ _)
  · rw [n3_zero, zero_mul]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun α _ =>
      mul_nonneg (n3_nonneg _) (pow_nonneg (le_trans zero_le_one (wS_one_le _ _)) _)

/-- The pairs of slots as functions on `Fin 2`. -/
@[expose] def e2 (N : ℕ) : (Fin 2 → JSlot N) ≃ JSlot N × JSlot N := finTwoArrowEquiv (JSlot N)

theorem e2_apply (s : Fin 2 → JSlot N) : e2 N s = (s 0, s 1) := rfl

theorem cv1_mul (u v : Vx N) {X : Lie N} (hu : Cv1 X b u) (hv : Cv1 X b v) :
    Cv X (jointSiteSites b) fun s : Fin 2 → JSlot N => u (s 0) * v (s 1) := by
  exact Cv.prod (ι := Fin 2) hu hv (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)

theorem cs_pairs {u v : Vx N} {A : Mx N} (t : Trip (cut b u) A v) :
    cs b u (av A v) = ∑' p : JSlot N × JSlot N, cut b u p.1 * A p.1 p.2 * v p.2 := by
  rw [Sm.tsum_prod t.2.2]
  refine tsum_congr fun x => ?_
  rw [av, ← (t.2.1 x).summable.tsum_mul_left]
  exact tsum_congr fun y => (mul_assoc _ _ _).symm

theorem cs_pairs' {u v : Vx N} {A : Mx N} (t : Trip u A (cut b v)) :
    cs b (av (tp A) u) v = ∑' p : JSlot N × JSlot N, u p.1 * A p.1 p.2 * cut b v p.2 := by
  rw [Sm.tsum_prod t.2.2, Sm.tsum_comm t.2.2]
  refine tsum_congr fun y => ?_
  have e : cut b (av (tp A) u) y * v y = av (tp A) u y * cut b v y := by
    unfold cut; split_ifs <;> simp
  have e' : (fun x => tp A y x * u x) = fun x => u x * A x y := funext fun x => mul_comm _ _
  rw [e, av, e', ← (t.1 y).summable.tsum_mul_right]

/-- **The covariant matrix moves across the pairing over the cell.** -/
theorem cs_move (hb : 0 < b) {X : Lie N} {u v : Vx N} {A : Mx N} (hu : Cv1 X b u) (hv : Cv1 X b v) (hA : Cv2 X b A)
    (hAe : ED b A) (hug : Vg (wJ b) u) (hvg : Vg (wJ b) v) :
    cs b u (av A v) = cs b (av (tp A) u) v := by
  have hw := isWt_J (N := N) hb
  have t1 : Trip (cut b u) A v := trip_dlg hw hw (vd_cut hb u) hAe.ll.1 hvg
  have t2 : Trip u A (cut b v) := trip_gld hw hw hug hAe.ll (vd_cut hb v)
  have f1 : (fun s : Fin 2 → JSlot N => if sCellPt b (s 0).1 = 0 then (1 : ℝ) • (u (s 0) * v (s 1) * A (s 0) (s 1))
      else 0) = fun s => cut b u (e2 N s).1 * A (e2 N s).1 (e2 N s).2 * v (e2 N s).2 := by
    funext s
    simp only [cut, e2_apply, one_smul]
    split_ifs <;> ring
  have f2 : (fun s : Fin 2 → JSlot N => if sCellPt b (s 1).1 = 0 then (1 : ℝ) • (u (s 0) * v (s 1) * A (s 0) (s 1))
      else 0) = fun s => u (e2 N s).1 * A (e2 N s).1 (e2 N s).2 * cut b v (e2 N s).2 := by
    funext s
    simp only [cut, e2_apply, one_smul]
    split_ifs <;> ring
  have s1 : Sm fun s : Fin 2 → JSlot N => cut b u (e2 N s).1 * A (e2 N s).1 (e2 N s).2 * v (e2 N s).2 :=
    t1.2.2.comp_inj (e2 N).injective
  have s2 : Sm fun s : Fin 2 → JSlot N => u (e2 N s).1 * A (e2 N s).1 (e2 N s).2 * cut b v (e2 N s).2 :=
    t2.2.2.comp_inj (e2 N).injective
  have hm := cell_move (ι := Fin 2) (w := fun _ => 1) hb (cv1_mul u v hu hv) hA (fun _ _ => rfl) 0 1 (fun c => by
    fin_cases c
    · show Sm fun s : Fin 2 → JSlot N => if sCellPt b (s 0).1 = 0 then (1 : ℝ) • (u (s 0) * v (s 1) * A (s 0) (s 1)) else 0
      rw [f1]; exact s1
    · show Sm fun s : Fin 2 → JSlot N => if sCellPt b (s 1).1 = 0 then (1 : ℝ) • (u (s 0) * v (s 1) * A (s 0) (s 1)) else 0
      rw [f2]; exact s2)
  have g1 : CG b 0 (fun _ => 1) (fun s : Fin 2 → JSlot N => u (s 0) * v (s 1) * A (s 0) (s 1)) = cs b u (av A v) := by
    rw [cs_pairs t1, ← (e2 N).tsum_eq (fun p => cut b u p.1 * A p.1 p.2 * v p.2)]
    exact congrArg tsum f1
  have g2 : CG b 1 (fun _ => 1) (fun s : Fin 2 → JSlot N => u (s 0) * v (s 1) * A (s 0) (s 1)) =
      cs b (av (tp A) u) v := by
    rw [cs_pairs' t2, ← (e2 N).tsum_eq (fun p => u p.1 * A p.1 p.2 * cut b v p.2)]
    exact congrArg tsum f2
  rw [← g1, ← g2]
  exact hm

end YMFlow.M3.Proofs.Compare
