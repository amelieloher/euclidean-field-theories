module

public import YMFlow.M3.Proofs.Ends.Glue

/-!
# l.ends, helper: vertices and lines on finite sets of slots, and partial sums of graphs

`Vx`: a covariant function of finitely many slots with exponential decay; `Tp`: a covariant function of polynomial growth. The sum over the
slots `J` of the product of a covariant function on `I ⊕ J` with a covariant function on `J` is covariant on `I` (`Cv.fold`), and it is a
vertex if the product decays (`Vx.fold`). The sum per cell of a density on `I ⊕ J` is the sum per cell of its sum over `J`
(`cs_fold`), and the two orders of summation agree (`cs_swap`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (phT)
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J : Type}

/-- A vertex: covariant, with exponential decay in the distances of the slots. -/
structure Vx [Fintype I] [DecidableEq I] (X : Lie N) (dS : SiteData S) (V : (I → S × LieIdx N) → T3) : Prop where
  cv : Cv X dS V
  fd : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A V

/-- A line: covariant, of polynomial growth. -/
structure Tp [Fintype I] [DecidableEq I] (X : Lie N) (dS : SiteData S) (G : (I → S × LieIdx N) → T3) : Prop where
  cv : Cv X dS G
  gb : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Gb dS K A G

theorem Vx.of_vok {m : ℕ} {V : Unit → (Fin m → S × LieIdx N) → T3} (h : VOk X dS V) (hF : SOk dS) (hE : FinCell dS) : Vx X dS (V ()) where
  cv := fun u s α => h.cv () u s α
  fd := by
    obtain ⟨c, hc, C, hC, K, hd⟩ := h.dec_unif hF hE
    exact ⟨c, hc, K, C, hC, Dec.fd (fun g r₀ r => hd () (fun r => (g r).1) (fun r => (g r).2) r₀ r) hC⟩

theorem Tp.of_kok {G : (Fin 2 → S × LieIdx N) → T3} (h : KOk X dS G) : Tp X dS G where
  cv := fun u s α => h.cv u s α
  gb := by
    obtain ⟨A, hA, K, h⟩ := h.gr
    refine ⟨K, A, hA, fun g => (h (fun r => (g r).1) fun r => (g r).2).trans (le_of_eq ?_)⟩
    unfold wg
    rw [Fin.prod_univ_two, mul_pow]

section Alg

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem Vx.tp [Nonempty I] {V : (I → S × LieIdx N) → T3} (h : Vx X dS V) : Tp X dS V where
  cv := h.cv
  gb := by obtain ⟨c, _, K, A, hA, h⟩ := h.fd; exact ⟨K, A, hA, h.gb⟩

theorem Cv.add {V W : (I → S × LieIdx N) → T3} (h : Cv X dS V) (h' : Cv X dS W) : Cv X dS fun g => V g + W g := fun u s α => by
  show V _ + W _ = _
  rw [h u s α, h' u s α, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ => (mul_add _ _ _).symm

theorem Cv.const {V : (I → S × LieIdx N) → T3} (h : Cv X dS V) (a : ℝ) : Cv X dS fun g => a • V g :=
  h.smul (w := fun _ => a) fun _ _ => rfl

theorem Vx.add {V W : (I → S × LieIdx N) → T3} (h : Vx X dS V) (h' : Vx X dS W) : Vx X dS fun g => V g + W g where
  cv := h.cv.add h'.cv
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
    obtain ⟨c', hc', K', A', hA', h'⟩ := h'.fd
    exact ⟨min c c', lt_min hc hc', max K K', A + A', add_nonneg hA hA',
      (h.weak hA (min_le_left _ _) (le_max_left _ _) le_rfl).add (h'.weak hA' (min_le_right _ _) (le_max_right _ _) le_rfl)⟩

theorem Vx.const {V : (I → S × LieIdx N) → T3} (h : Vx X dS V) (a : ℝ) : Vx X dS fun g => a • V g where
  cv := h.cv.const a
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
    exact ⟨c, hc, K + 0, A * |a|, mul_nonneg hA (abs_nonneg a), h.smul (K' := 0) (w := fun _ => a) (abs_nonneg a) fun g => by simp⟩

theorem Tp.add {V W : (I → S × LieIdx N) → T3} (h : Tp X dS V) (h' : Tp X dS W) : Tp X dS fun g => V g + W g where
  cv := h.cv.add h'.cv
  gb := by
    obtain ⟨K, A, hA, h⟩ := h.gb
    obtain ⟨K', A', hA', h'⟩ := h'.gb
    exact ⟨max K K', A + A', add_nonneg hA hA', (h.weak hA (le_max_left _ _) le_rfl).add (h'.weak hA' (le_max_right _ _) le_rfl)⟩

theorem Vx.equiv (e : I ≃ J) {V : (I → S × LieIdx N) → T3} (h : Vx X dS V) : Vx X dS fun g : J → S × LieIdx N => V fun r => g (e r) where
  cv := h.cv.equiv e
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
    exact ⟨c, hc, _, A, hA, h.pull hA e.surjective⟩

theorem Tp.equiv (e : I ≃ J) {V : (I → S × LieIdx N) → T3} (h : Tp X dS V) : Tp X dS fun g : J → S × LieIdx N => V fun r => g (e r) where
  cv := h.cv.equiv e
  gb := by
    obtain ⟨K, A, hA, h⟩ := h.gb
    exact ⟨_, A, hA, h.pull hA e⟩

theorem Tp.mul {V : (I → S × LieIdx N) → T3} {W : (J → S × LieIdx N) → T3} (h : Tp X dS V) (h' : Tp X dS W) :
    Tp X dS fun g : I ⊕ J → S × LieIdx N => V (fun r => g (.inl r)) * W fun r => g (.inr r) where
  cv := h.cv.mul h'.cv
  gb := by
    obtain ⟨K, A, hA, h⟩ := h.gb
    obtain ⟨K', A', hA', h'⟩ := h'.gb
    exact ⟨_, _, mul_nonneg hA hA', (h.pull hA Sum.inl).mul (h'.pull hA' Sum.inr) hA⟩

/-- The phases of finitely many slots are orthogonal. -/
theorem ph_orth_pi (u : Pt ℤ) (s : I → S) (β γ : I → LieIdx N) :
    ∑ α : I → LieIdx N, (∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) *
      (∏ r, tT fun t => phT X t u (dS.pos (s r)) (γ r) (α r)) = if β = γ then 1 else 0 := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    fun r a => (tT fun t => phT X t u (dS.pos (s r)) (β r) a) * tT fun t => phT X t u (dS.pos (s r)) (γ r) a]
  simp only [ph_orth]
  by_cases q : β = γ
  · subst q; simp
  · rw [if_neg q]
    obtain ⟨r, hr⟩ := Function.ne_iff.1 q
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-- One configuration of sites in the contraction over the slots `J`. -/
private theorem fold_site {V : (I ⊕ J → S × LieIdx N) → T3} {W : (J → S × LieIdx N) → T3} (hV : Cv X dS V) (hW : Cv X dS W) (u : Pt ℤ)
    (s : I → S) (α : I → LieIdx N) (t : J → S) :
    ∑ γ : J → LieIdx N, V (Sum.elim (fun r => (dS.shift u (s r), α r)) fun r => (dS.shift u (t r), γ r)) * W (fun r => (dS.shift u (t r), γ r)) =
      ∑ β : I → LieIdx N, (∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) *
        ∑ δ : J → LieIdx N, V (Sum.elim (fun r => (s r, β r)) fun r => (t r, δ r)) * W fun r => (t r, δ r) := by
  have e1 : ∀ γ : J → LieIdx N, V (Sum.elim (fun r => (dS.shift u (s r), α r)) fun r => (dS.shift u (t r), γ r)) =
      ∑ δ : J → LieIdx N, (∏ r, tT fun t' => phT X t' u (dS.pos (t r)) (δ r) (γ r)) * ∑ β : I → LieIdx N,
        (∏ r, tT fun t => phT X t u (dS.pos (s r)) (β r) (α r)) * V (Sum.elim (fun r => (s r, β r)) fun r => (t r, δ r)) := fun γ => by
    have h := hV u (Sum.elim s t) (Sum.elim α γ)
    have e0 : (fun r => (dS.shift u (Sum.elim s t r), Sum.elim α γ r)) =
        Sum.elim (fun r => (dS.shift u (s r), α r)) fun r => (dS.shift u (t r), γ r) := by funext r; rcases r with r | r <;> rfl
    rw [e0] at h
    rw [h, ← (Equiv.sumArrowEquivProdArrow I J (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e2 : (fun r => (Sum.elim s t r, (Equiv.sumArrowEquivProdArrow I J (LieIdx N)).symm (β, δ) r)) =
        Sum.elim (fun r => (s r, β r)) fun r => (t r, δ r) := by funext r; rcases r with r | r <;> rfl
    rw [e2, Fintype.prod_sum_type]
    simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
    ring
  simp only [e1, hW u t]
  rw [sum_orth (M := fun β α : J → LieIdx N => ∏ r, tT fun t' => phT X t' u (dS.pos (t r)) (β r) (α r)) (ph_orth_pi u t)]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => by ring

/-- A sum over labels as a sum over the sites of the sum over the colours. -/
theorem tsum_sites {f : (J → S × LieIdx N) → T3} (h : Sm f) :
    (Sm fun t : J → S => ∑ γ : J → LieIdx N, f fun r => (t r, γ r)) ∧ ∑' y, f y = ∑' t : J → S, ∑ γ : J → LieIdx N, f fun r => (t r, γ r) := by
  have h1 := h.comp_inj (Equiv.arrowProdEquivProdArrow J (fun _ => S) fun _ => LieIdx N).symm.injective
  have h2 := h1.colours
  refine ⟨h2.1, ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow J (fun _ => S) fun _ => LieIdx N).symm.tsum_eq]
  exact h2.2.symm

/-- **The contraction over the slots `J` is covariant.** -/
theorem Cv.fold (hF : SOk dS) {V : (I ⊕ J → S × LieIdx N) → T3} {W : (J → S × LieIdx N) → T3} (hV : Cv X dS V) (hW : Cv X dS W)
    (hs : ∀ x : I → S × LieIdx N, Sm fun y : J → S × LieIdx N => V (Sum.elim x y) * W y) :
    Cv X dS fun x => ∑' y : J → S × LieIdx N, V (Sum.elim x y) * W y := fun u s α => by
  have h1 := tsum_sites (hs fun r => (dS.shift u (s r), α r))
  refine h1.2.trans ?_
  let e : (J → S) ≃ (J → S) := (Equiv.refl J).arrowCongr (Equiv.ofBijective _ (hF.bij u))
  rw [← e.tsum_eq]
  refine (tsum_congr fun t => fold_site hV hW u s α t).trans ?_
  have h2 := fun β : I → LieIdx N => tsum_sites (hs fun r => (s r, β r))
  rw [Summable.tsum_finsetSum fun β _ => ((h2 β).1.mul_left _).summable]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [(h2 β).1.summable.tsum_mul_left]
  exact congrArg _ (h2 β).2.symm

/-- **The contraction over the slots `J` is a vertex**, if the product decays. -/
theorem Vx.fold [Nonempty I] (hF : SOk dS) (hw : IsWt (wS (N := N) dS)) {V : (I ⊕ J → S × LieIdx N) → T3} {W : (J → S × LieIdx N) → T3}
    (hV : Cv X dS V) (hW : Cv X dS W) (hD : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A fun g => V g * W fun r => g (.inr r)) :
    (∀ x : I → S × LieIdx N, Sm fun y : J → S × LieIdx N => V (Sum.elim x y) * W y) ∧
      Vx X dS fun x => ∑' y : J → S × LieIdx N, V (Sum.elim x y) * W y := by
  obtain ⟨c, hc, K, A, hA, hD⟩ := hD
  obtain ⟨c', hc', K', C, hC, h⟩ := Fd.fold N dS I J hw hc K
  obtain ⟨h1, h2⟩ := h A _ hA hD
  exact ⟨h1, Cv.fold hF hV hW h1, c', hc', K', C * A, mul_nonneg hC hA, h2⟩

/-! ## Sums per cell -/

omit [DecidableEq I] in
theorem sc_of_fd (hF : SOk dS) (hE : FinCell dS) (hC : CellPt dS cp) {D : (I → S × LieIdx N) → T3} {c : ℝ} (hc : 0 < c) {K : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hD : Fd dS c K A D) (k : I) : Sc cp k D := by
  haveI : Nonempty I := ⟨k⟩
  obtain ⟨c', hc', K', C, hC', h⟩ := Fd.dec N dS (I := I) hc K
  obtain ⟨B, _, h'⟩ := dec_cs N hF hE hC hc' K' k
  exact (h' _ D (mul_nonneg hC' hA) (h A D hA hD)).1

variable (N) in
omit [DecidableEq I] in
/-- The bound of a sum per cell, linear in the amplitude. -/
theorem fd_cs (hF : SOk dS) (hE : FinCell dS) (hC : CellPt dS cp) {c : ℝ} (hc : 0 < c) (K : ℕ) (k : I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : ℝ) (D : (I → S × LieIdx N) → T3), 0 ≤ A → Fd dS c K A D → n3 (cs cp k D) ≤ A * B := by
  haveI : Nonempty I := ⟨k⟩
  obtain ⟨c', hc', K', C, hC', h⟩ := Fd.dec N dS (I := I) hc K
  obtain ⟨B, hB, h'⟩ := dec_cs N hF hE hC hc' K' k
  exact ⟨C * B, mul_nonneg hC' hB, fun A D hA hD => ((h' _ D (mul_nonneg hC' hA) (h A D hA hD)).2).trans (le_of_eq (by ring))⟩

/-- **The two orders of summation agree**: the slot in the cell may be one of `I` or one of `J`. -/
theorem cs_swap (hF : SOk dS) (hE : FinCell dS) (hC : CellPt dS cp) {D : (I ⊕ J → S × LieIdx N) → T3} (hi : Inv dS D)
    (hD : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A D) (k : I) (j : J) :
    cs cp k (fun x => ∑' y : J → S × LieIdx N, D (Sum.elim x y)) = cs cp j fun y => ∑' x : I → S × LieIdx N, D (Sum.elim x y) := by
  obtain ⟨c, hc, K, A, hA, hD⟩ := hD
  have hk := sc_of_fd hF hE hC hc hA hD (.inl k)
  have hj := sc_of_fd hF hE hC hc hA hD (.inr j)
  rw [← (cs_iter hk).2, cs_move hF hC hi (.inr j) hk hj, ← cs_equiv (Equiv.sumComm I J) (.inr j) D]
  have h := sc_equiv (Equiv.sumComm I J) hj
  refine (cs_iter (k := j) h).2.trans (cs_congr fun y _ => tsum_congr fun x => congrArg D ?_)
  funext r; rcases r with r | r <;> rfl

end Alg

end YMFlow.M3.Proofs.Ends
