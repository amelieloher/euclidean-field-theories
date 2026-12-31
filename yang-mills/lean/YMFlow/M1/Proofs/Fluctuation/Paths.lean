module

public import YMFlow.M1.Proofs.Fluctuation.Tb
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Taylor.Taylor07

/-!
# Paths in the axial tree and finite pairings (helper of Fluctuation)

The path from the corner of a cell to a point of the cell in the axial tree `𝒯` (`inTree`), the
pairing of finitely supported fields with fields, the divergence of a field whose pairing with all
gradients vanishes, and the pairing of `curl* G` with a field.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-! ## The axial path -/

theorem sum_range_grad (s : Pt ℤ) (α : Dir) (n : ℕ) (φ : Pt ℤ → ℝ) :
    ∑ t ∈ Finset.range n, grad φ (s + (t : ℤ) • unit α, α) =
      φ (s + (n : ℤ) • unit α) - φ s := by
  have h := Finset.sum_range_sub (fun t : ℕ => φ (s + (t : ℤ) • unit α)) n
  simp only [Nat.cast_zero, zero_smul, add_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [grad, Link.tgt, Nat.cast_succ, add_smul, one_smul, add_assoc]

theorem sPt_step (r : Pt ℤ) :
    Lib.Taylor.sPt r 0 = 0 ∧ Lib.Taylor.sPt r 0 + r 0 • unit 0 = Lib.Taylor.sPt r 1 ∧ Lib.Taylor.sPt r 1 + r 1 • unit 1 = Lib.Taylor.sPt r 2 ∧
      Lib.Taylor.sPt r 2 + r 2 • unit 2 = Lib.Taylor.sPt r 3 ∧ Lib.Taylor.sPt r 3 + r 3 • unit 3 = r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext l <;> fin_cases l <;>
    simp [Lib.Taylor.sPt, unit]

theorem pathSum_grad (r : Pt ℤ) (hr : ∀ l, 0 ≤ r l) (φ : Pt ℤ → ℝ) :
    Lib.Taylor.pathSum r (grad φ) = φ r - φ 0 := by
  unfold Lib.Taylor.pathSum
  have h : ∀ α, ∑ t ∈ Finset.range (r α).toNat, grad φ (Lib.Taylor.pathL r α t) =
      φ (Lib.Taylor.sPt r α + r α • unit α) - φ (Lib.Taylor.sPt r α) := by
    intro α
    rw [show (fun t => grad φ (Lib.Taylor.pathL r α t)) = fun t : ℕ => grad φ (Lib.Taylor.sPt r α + (t : ℤ) • unit α, α)
      from rfl, sum_range_grad, Int.toNat_of_nonneg (hr α)]
  simp only [h, Fin.sum_univ_four]
  obtain ⟨h0, h1, h2, h3, h4⟩ := sPt_step r
  rw [h1, h2, h3, h4, h0]
  ring

/-- The path lies in the tree. -/
theorem pathL_inTree (b : ℕ) (r : Pt ℤ) (hr : ∀ l, 0 ≤ r l ∧ r l < b) (α : Dir) (t : ℕ)
    (ht : t < (r α).toNat) : inTree b (Lib.Taylor.pathL r α t) := by
  have ht' : (t : ℤ) + 1 ≤ r α := by
    have := Int.toNat_of_nonneg (hr α).1
    omega
  have hb := (hr α).2
  unfold inTree Lib.Taylor.pathL
  refine ⟨?_, fun l hl => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Lib.Taylor.sPt, lt_irrefl, if_false, unit,
      Pi.single_eq_same, mul_one, zero_add]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have h1 : ¬ l < α := fun h => absurd (lt_trans h hl) (lt_irrefl _)
    have h2 : α ≠ l := ne_of_lt hl
    simp [Lib.Taylor.sPt, h1, unit, Ne.symm h2]

theorem pathSum_eq_zero (b : ℕ) (r : Pt ℤ) (hr : ∀ l, 0 ≤ r l ∧ r l < b) (A : Field ℤ ℝ)
    (hA : ∀ e, inTree b e → A e = 0) : Lib.Taylor.pathSum r A = 0 :=
  Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun t ht =>
    hA _ (pathL_inTree b r hr α t (Finset.mem_range.1 ht))

/-! ## Finite pairings -/

/-- The field `Σ_{α,t} 1_{pathL r α t}`. -/
def pathF (r : Pt ℤ) (e : Link ℤ) : ℝ :=
  ∑ α, ∑ t ∈ Finset.range (r α).toNat, if e = Lib.Taylor.pathL r α t then 1 else 0

theorem pair_pathF (S : Finset (Link ℤ)) (r : Pt ℤ) (v : Pt ℤ)
    (hS : ∀ α, ∀ t < (r α).toNat, ((Lib.Taylor.pathL r α t).1 + v, (Lib.Taylor.pathL r α t).2) ∈ S) (A : Field ℤ ℝ) :
    ∑ e ∈ S, pathF r (e.1 - v, e.2) * A e = Lib.Taylor.pathSum r fun g => A (g.1 + v, g.2) := by
  classical
  unfold pathF Lib.Taylor.pathSum
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hiff : ∀ e : Link ℤ, ((e.1 - v, e.2) = Lib.Taylor.pathL r α t) ↔
      (e = ((Lib.Taylor.pathL r α t).1 + v, (Lib.Taylor.pathL r α t).2)) := by
    intro e
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  simp only [hiff, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' S]
  rw [if_pos (hS α t (Finset.mem_range.1 ht))]

theorem pair_ind (S : Finset (Link ℤ)) (e₀ : Link ℤ) (he : e₀ ∈ S) (A : Field ℤ ℝ) :
    ∑ e ∈ S, (if e = e₀ then (1 : ℝ) else 0) * A e = A e₀ := by
  classical
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' S, if_pos he]

theorem pair_TbKern (p : BlockParams) (S : Finset (Link ℤ)) (f : Link ℤ) (hS : Lib.Resolvent.readSet p f ⊆ S)
    (A : Field ℤ ℝ) : ∑ e ∈ S, p.TbKern f e * A e = p.Tb A f := by
  rw [Lib.Resolvent.Tb_eq_sum]
  refine (Finset.sum_subset hS fun e _ he => ?_).symm
  rw [Lib.Resolvent.TbKern_eq_zero p he, zero_mul]

/-! ## Divergence from the pairing with gradients -/

theorem tsum_ind_base (F : Field ℤ ℝ) (x : Pt ℤ) :
    ∑' e : Link ℤ, F e * (if e.1 = x then 1 else 0) = ∑ i : Dir, F (x, i) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image fun i : Dir => ((x, i) : Link ℤ))]
  · rw [Finset.sum_image fun i _ j _ h => (Prod.mk.inj h).2]
    simp
  · intro e he
    have : e.1 ≠ x := fun h => he (Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, by rw [← h]⟩)
    simp [this]

theorem tsum_ind_tgt (F : Field ℤ ℝ) (x : Pt ℤ) :
    ∑' e : Link ℤ, F e * (if Link.tgt e = x then 1 else 0) = ∑ i : Dir, F (x - unit i, i) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image fun i : Dir => ((x - unit i, i) : Link ℤ))]
  · rw [Finset.sum_image fun i _ j _ h => (Prod.mk.inj h).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Link.tgt]
  · intro e he
    have : Link.tgt e ≠ x := fun h => he (Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, by
      rw [← h]; simp [Link.tgt]⟩)
    simp only [this, if_false, mul_zero]

theorem divergence_eq_zero (F : Field ℤ ℝ) (S : Finset (Link ℤ)) (hF : ∀ e ∉ S, F e = 0)
    (h : ∀ φ : Pt ℤ → ℝ, ∑ e ∈ S, F e * grad φ e = 0) : divergence F = 0 := by
  classical
  funext x
  have h1 : ∑' e, F e * grad (fun y => if y = x then (1 : ℝ) else 0) e = 0 := by
    rw [tsum_eq_sum (s := S) fun e he => by rw [hF e he, zero_mul]]
    exact h _
  have h2 : (fun e => F e * grad (fun y => if y = x then (1 : ℝ) else 0) e) =
      fun e => F e * (if Link.tgt e = x then 1 else 0) - F e * (if e.1 = x then 1 else 0) := by
    funext e; simp only [grad]; ring
  have hs1 : Summable fun e : Link ℤ => F e * (if Link.tgt e = x then 1 else 0) :=
    summable_of_hasFiniteSupport ((S.finite_toSet).subset fun e he => by
      by_contra hc; exact he (by simp [hF e hc]))
  have hs2 : Summable fun e : Link ℤ => F e * (if e.1 = x then 1 else 0) :=
    summable_of_hasFiniteSupport ((S.finite_toSet).subset fun e he => by
      by_contra hc; exact he (by simp [hF e hc]))
  rw [h2, Summable.tsum_sub hs1 hs2, tsum_ind_tgt, tsum_ind_base] at h1
  unfold divergence
  rw [Finset.sum_sub_distrib]
  simpa using h1

/-! ## The pairing of `curl* G` -/

theorem curl_unitField_eq (e : Link ℤ) (q : Plaq ℤ) :
    curl (unitField e) q = unitField e (q.links 0) + unitField e (q.links 1) -
      unitField e (q.links 2) - unitField e (q.links 3) := rfl

theorem curl_eq_links (A : Field ℤ ℝ) (q : Plaq ℤ) :
    curl A q = A (q.links 0) + A (q.links 1) - A (q.links 2) - A (q.links 3) := rfl

theorem pair_curl (S : Finset (Link ℤ)) (q : Plaq ℤ) (hq : ∀ k, q.links k ∈ S) (A : Field ℤ ℝ) :
    ∑ e ∈ S, curl (unitField e) q * A e = curl A q := by
  classical
  have hu : ∀ l ∈ S, ∑ e ∈ S, unitField e l * A e = A l := by
    intro l hl
    simp only [unitField_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq S l A, if_pos hl]
  simp only [curl_unitField_eq, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hu _ (hq 0), hu _ (hq 1), hu _ (hq 2), hu _ (hq 3), curl_eq_links]

/-- The pairing of `curl* G` with a field, for `G` supported on a finite set `P` of plaquettes
whose links lie in `S`. -/
theorem pair_curlStar (S : Finset (Link ℤ)) (P : Finset (Plaq ℤ)) (G : Plaq ℤ → ℝ)
    (hG : ∀ q ∉ P, G q = 0) (hP : ∀ q ∈ P, ∀ k, q.links k ∈ S) (A : Field ℤ ℝ) :
    ∑ e ∈ S, curlStar G e * A e = ∑ q ∈ P, G q * curl A q := by
  classical
  have hcs : ∀ e, curlStar G e = ∑ q ∈ P, curl (unitField e) q * G q := by
    intro e
    unfold curlStar
    simp only [smul_eq_mul]
    have h1 : ∑ q ∈ plaqAround {e}, curl (unitField e) q * G q =
        ∑ q ∈ plaqAround {e} ∪ P, curl (unitField e) q * G q :=
      Finset.sum_subset Finset.subset_union_left fun q _ hq => by
        rw [curl_unitField_eq_zero hq, zero_mul]
    have h2 : ∑ q ∈ P, curl (unitField e) q * G q =
        ∑ q ∈ plaqAround {e} ∪ P, curl (unitField e) q * G q :=
      Finset.sum_subset Finset.subset_union_right fun q _ hq => by
        rw [hG q hq, mul_zero]
    rw [h1, h2]
  simp only [hcs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← pair_curl S q (hP q hq) A, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

end YMFlow.M1.Fluctuation
