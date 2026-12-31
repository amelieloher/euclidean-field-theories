module

public import YMFlow.M3.Proofs.Graphs.LogD
public import YMFlow.M3.Proofs.Graphs.Abs

/-!
# x.graphs, stage 6q: the vertices of `-log|det(𝔨𝒟(A))|` of the fine lattice as sums over all labels

`mLd` with one slot is `-Tr(𝒩𝒟_i)` (`mLd_one`), with two slots `-Tr(𝒩𝒟_{ij}) + Tr(𝒩𝒟_i𝒩𝒟_j)` (`mLd_two`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward
open scoped Classical

variable {N : ℕ}

theorem dM_off_link (b : ℕ) (X : Lie N) {d : ℕ} (js : Fin d → FLab N) {k : FLab N} (φ : GLab N) {r : Fin d} (h : (js r).1 ≠ k.1) :
    dM b X js k φ = 0 := by
  unfold dM
  rw [dV_one, show vDl (vL (fineX b X)) (List.ofFn js) k φ = fun _ => 0 from
    funext fun t => (gvf_one (fineX b X)).off_link (fun r => (js r).1) (fun r => (js r).2) k φ t h, tT_zero]

theorem dM_off_pt (b : ℕ) (X : Lie N) {d : ℕ} (js : Fin d → FLab N) {k : FLab N} {φ : GLab N} (h : φ.1 ∉ eQ k.1) : dM b X js k φ = 0 := by
  have h1 : k.1 ∉ YMFlow.Lib.Misc.sL φ.1 := fun q => h (by
    rcases (YMFlow.Lib.Misc.mem_Sx_iff).1 q with q | q
    · exact Finset.mem_insert.2 (.inl q.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 q.symm))
  unfold dM
  rw [dV_one, show vDl (vL (fineX b X)) (List.ofFn js) k φ = fun _ => 0 from
    funext fun t => (gvf_one (fineX b X)).off_supp _ k φ t h1, tT_zero]

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) [Nontrivial (CV N)]

/-- The labels of a link. -/
def lS (e : Link ℤ) : Finset (FLab N) := {e} ×ˢ Finset.univ

/-- The labels of the ends of a link. -/
def pS (e : Link ℤ) : Finset (GLab N) := eQ e ×ˢ Finset.univ

omit [Nontrivial (CV N)] in
theorem sum_lS (e : Link ℤ) (f : FLab N → T3) : ∑ k ∈ lS e, f k = ∑ a, f (e, a) := by
  unfold lS; rw [Finset.sum_product, Finset.sum_singleton]

omit [Nontrivial (CV N)] in
theorem sum_pS (e : Link ℤ) (f : GLab N → T3) : ∑ φ ∈ pS e, f φ = ∑ x ∈ eQ e, ∑ α, f (x, α) := by
  unfold pS; rw [Finset.sum_product]

omit [Nontrivial (CV N)] in
/-- The kernel of `𝒟_js` from the internal functions is supported at the link of a slot and its ends. -/
theorem dc_off {d : ℕ} (js : Fin d → FLab N) (r : Fin d) {k : FLab N} {φ : GLab N} (h : φ ∉ pS (js r).1 ∨ k ∉ lS (js r).1) :
    (if InCoarseZ K.b φ.1 then 0 else dM K.b X js k φ) = 0 := by
  by_cases q : (js r).1 = k.1
  · have h1 : φ ∉ pS (js r).1 := h.resolve_right fun z => z (Finset.mem_product.2 ⟨Finset.mem_singleton.2 q.symm, Finset.mem_univ _⟩)
    rw [dM_off_pt K.b X js fun z => h1 (Finset.mem_product.2 ⟨by rw [q]; exact z, Finset.mem_univ _⟩), ite_self]
  · rw [dM_off_link K.b X js φ q, ite_self]

theorem sum_T1 {d : ℕ} (js : Fin d → FLab N) (r : Fin d) :
    ∑' p : GLab N × FLab N, (mN K X).m p.1 p.2 * (if InCoarseZ K.b p.1.1 then 0 else dM K.b X js p.2 p.1) =
      T1 K.b (NM K X) (DM K X js) (js r).1 := by
  rw [tsum_eq_sum (s := pS (js r).1 ×ˢ lS (js r).1) fun p hp => by
    rw [dc_off K X js r (by rw [Finset.mem_product] at hp; exact not_and_or.1 hp), mul_zero], Finset.sum_product, sum_pS]
  unfold T1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sum_lS]
  split_ifs
  · simp
  · rfl

theorem sum_T2 (i j : FLab N) :
    ∑' p : GLab N × FLab N × GLab N × FLab N, (mN K X).m p.1 p.2.1 * vD1 K X i p.2.1 p.2.2.1 * (mN K X).m p.2.2.1 p.2.2.2 *
        vD1 K X j p.2.2.2 p.1 = T2 K.b (NM K X) (DM K X ![i]) (DM K X ![j]) i.1 j.1 := by
  have h1 : ∀ {k : FLab N} {φ : GLab N}, φ ∉ pS i.1 ∨ k ∉ lS i.1 → vD1 K X i k φ = 0 := fun h => dc_off K X ![i] 0 h
  have h2 : ∀ {k : FLab N} {φ : GLab N}, φ ∉ pS j.1 ∨ k ∉ lS j.1 → vD1 K X j k φ = 0 := fun h => dc_off K X ![j] 0 h
  rw [tsum_eq_sum (s := pS j.1 ×ˢ lS i.1 ×ˢ pS i.1 ×ˢ lS j.1) fun p hp => by
    simp only [Finset.mem_product, not_and_or] at hp
    rcases hp with hp | hp | hp | hp
    · rw [h2 (.inl hp), mul_zero]
    · rw [h1 (.inr hp), mul_zero, zero_mul, zero_mul]
    · rw [h1 (.inl hp), mul_zero, zero_mul, zero_mul]
    · rw [h2 (.inr hp), mul_zero]]
  rw [Finset.sum_product, sum_pS]
  unfold T2
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_product, sum_lS, sum_pS]
  rw [Finset.sum_congr rfl fun α _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : InCoarseZ K.b x
  · rw [if_pos (.inl hx)]
    have e : ∀ l α, vD1 K X j l (x, α) = 0 := fun l α => if_pos hx
    simp only [e, mul_zero, Finset.sum_const_zero]
  by_cases hy : InCoarseZ K.b y
  · rw [if_pos (.inr hy)]
    have e : ∀ l α, vD1 K X i l (y, α) = 0 := fun l α => if_pos hy
    simp only [e, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [if_neg (not_or.2 ⟨hx, hy⟩)]
  have e1 : ∀ l α, vD1 K X j l (x, α) = dM K.b X ![j] l (x, α) := fun l α => if_neg hx
  have e2 : ∀ l α, vD1 K X i l (y, α) = dM K.b X ![i] l (y, α) := fun l α => if_neg hy
  simp only [e1, e2]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  exact mul_assoc _ _ _

/-- **The vertex with one slot.** -/
theorem mLd_one (is : Fin 1 → FLab N) : mLd K X 1 is = -ghT K X (mN K X).m (is 0) := by
  refine congrArg Neg.neg ((sum_T1 K X is 0).symm.trans ?_)
  have e : is = ![is 0] := by funext r; rw [Subsingleton.elim r 0]; rfl
  rw [e]
  rfl

/-- **The vertex with two slots.** -/
theorem mLd_two (is : Fin 2 → FLab N) : mLd K X 2 is =
    -∑' p : GLab N × FLab N, (mN K X).m p.1 p.2 * vD2 K X (is 0) (is 1) p.2 p.1 +
      ∑' p : GLab N × FLab N × GLab N × FLab N, (mN K X).m p.1 p.2.1 * vD1 K X (is 0) p.2.1 p.2.2.1 * (mN K X).m p.2.2.1 p.2.2.2 *
        vD1 K X (is 1) p.2.2.2 p.1 := by
  refine congrArg₂ (· + ·) (congrArg Neg.neg ((sum_T1 K X is 0).symm.trans ?_)) (sum_T2 K X (is 0) (is 1)).symm
  have e : is = ![is 0, is 1] := by funext r; fin_cases r <;> rfl
  rw [e]
  rfl

end YMFlow.M3.Proofs.Graphs
