module

public import YMFlow.M3.Proofs.Ends.Merge

/-!
# l.ends, helper: the graphs with the line `r + g`, split by the number of gapped lines

Step 3 of the proof (B:607-612). `r` is a line of polynomial growth, `g` the gapped line. The quartic, the cubic and the tadpole graph with
the line `r + g` are expanded, and the terms with both kinds of lines are written as sums per cell of the merged vertices of `Merge` with
the lines `r` only.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J I₁ I₂ : Type}

theorem tsum_smul_T3 {ι : Type} {f : ι → T3} (hf : Sm f) (a : ℝ) : ∑' i, a • f i = a • ∑' i, f i := hf.summable.tsum_const_smul a

theorem mTs (a : ℝ) (x y : T3) : x * (a • y) = a • (x * y) := mul_smul_comm a x y

theorem smT (a : ℝ) (x y : T3) : (a • x) * y = a • (x * y) := by rw [mul_comm, mTs, mul_comm]

/-- Three lines, one for every pair of slots. -/
theorem L3_eq (L : Fin 3 → (Fin 2 → S × LieIdx N) → T3) (z : Fin 3 ⊕ Fin 3 → S × LieIdx N) :
    L3 L z = L 0 ![z (.inl 0), z (.inr 0)] * L 1 ![z (.inl 1), z (.inr 1)] * L 2 ![z (.inl 2), z (.inr 2)] := by
  unfold L3; rw [Fin.prod_univ_three]

/-- The weight of the cubic graph: invariant, symmetric, bounded, and vanishing for distant vertices. -/
structure CutOk (dS : SiteData S) (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ) : Prop where
  inv : ∀ u s, ψ (fun r => dS.shift u (s r)) = ψ s
  perm : ∀ (σ : Equiv.Perm (Fin 3)) s, ψ (fun r => s (Equiv.sumCongr σ σ r)) = ψ s
  le : ∀ s, |ψ s| ≤ 1
  cut : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ψ s ≠ 0 → ∀ a b, ∃ a' b', enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inr b))) ≤
    M + enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inl a'))) + enorm4 (dS.pos (s (.inr b)) - dS.pos (s (.inr b')))

/-- The cubic graph with the weight `ψ` and three lines. -/
@[expose] def cub (cp : S → Pt ℤ) (V : (Fin 3 → S × LieIdx N) → T3) (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ) (L : Fin 3 → (Fin 2 → S × LieIdx N) → T3) : T3 :=
  cs cp (.inl 0) fun z => ψ (fun r => (z r).1) • (VV V z * L3 L z)

/-- The quartic graph with two lines. -/
@[expose] def qua (cp : S → Pt ℤ) (V : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (L L' : (Fin 2 → S × LieIdx N) → T3) : T3 :=
  cs cp (.inl 0) fun z => V z * (L (fun r => z (.inl r)) * L' fun r => z (.inr r))

/-- The trace of a line with a vertex: the cubic part of the tadpole. -/
@[expose] def tad (V : (Fin 3 → S × LieIdx N) → T3) (L : (Fin 2 → S × LieIdx N) → T3) (i : S × LieIdx N) : T3 :=
  ∑' y : Fin 2 → S × LieIdx N, V ![i, y 0, y 1] * L y

/-- The pairing of two tadpoles by the gapped line, per cell. -/
@[expose] def pai (cp : S → Pt ℤ) (g : (Fin 2 → S × LieIdx N) → T3) (f h : S × LieIdx N → T3) : T3 := cs cp (0 : Fin 2) fun x => f (x 0) * g x * h (x 1)

variable {V : (Fin 3 → S × LieIdx N) → T3} {V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {p : S × LieIdx N → T3} {g r : (Fin 2 → S × LieIdx N) → T3}
  {ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ} {L : Fin 3 → (Fin 2 → S × LieIdx N) → T3}

theorem line_gb {G : (Fin 2 → S × LieIdx N) → T3} (h : Tp X dS G) (i : Fin 3) :
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Gb dS K A fun z : Fin 3 ⊕ Fin 3 → S × LieIdx N => G ![z (.inl i), z (.inr i)] := by
  obtain ⟨K, A, hA, h⟩ := h.gb
  refine ⟨Fintype.card (Fin 2) * K, A, hA, fun z => ?_⟩
  have e : (fun r => z ((![.inl i, .inr i] : Fin 2 → Fin 3 ⊕ Fin 3) r)) = ![z (.inl i), z (.inr i)] := by funext r; fin_cases r <;> rfl
  have h1 := h.pull hA (![.inl i, .inr i] : Fin 2 → Fin 3 ⊕ Fin 3) z
  exact (congrArg (fun y => n3 (G y)) e).symm.trans_le h1

theorem L3_tp (hL : ∀ i, Tp X dS (L i)) : Tp X dS (L3 L) where
  cv := Cv.prod fun r => (hL r).cv
  gb := by
    have h : ∀ i : Fin 3, ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Gb dS K A fun z : Fin 3 ⊕ Fin 3 → S × LieIdx N => L i ![z (.inl i), z (.inr i)] :=
      fun i => line_gb (hL i) i
    obtain ⟨K0, A0, h0, g0⟩ := h 0
    obtain ⟨K1, A1, h1, g1⟩ := h 1
    obtain ⟨K2, A2, h2, g2⟩ := h 2
    refine ⟨K0 + K1 + K2, _, mul_nonneg (mul_nonneg h0 h1) h2, fun z => ?_⟩
    rw [L3_eq]
    exact ((g0.mul g1 h0).mul g2 (mul_nonneg h0 h1)) z

/-! ## The densities of the cubic graphs -/

/-- With the gapped line in the first place. -/
theorem cub_dn_g (hV : Vx X dS V) (hL : ∀ i, Tp X dS (L i)) (hg : Vx X dS (L 0)) : Dn dS fun z => VV V z * L3 L z where
  inv := (vv_cv hV).inv (L3_tp hL).cv
  fd := by
    have h : ∀ i : Fin 3, ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Gb dS K A fun z : Fin 3 ⊕ Fin 3 → S × LieIdx N => L i ![z (.inl i), z (.inr i)] :=
      fun i => line_gb (hL i) i
    refine (((vvg_fe hV hg).mul (h 1)).mul (h 2)).congr fun z => ?_
    rw [L3_eq]; ring

/-- With a cutoff and any lines. -/
theorem cub_dn_cut (hV : Vx X dS V) (hL : ∀ i, Tp X dS (L i)) (hψ : CutOk dS ψ) : Dn dS fun z => ψ (fun r => (z r).1) • (VV V z * L3 L z) where
  inv := ((vv_cv hV).inv (L3_tp hL).cv).smul hψ.inv
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := hV.fd
    obtain ⟨M, hM, hcut⟩ := hψ.cut
    have hv : Fe dS fun z : Fin 3 ⊕ Fin 3 → S × LieIdx N => ψ (fun r => (z r).1) • VV V z := by
      refine ⟨c, hc, 3 * K + 3 * K, A * A * Real.exp (c * M), by positivity, fun z r s => ?_⟩
      have w0 : 0 ≤ wg dS z := zero_le_one.trans (one_le_wg z)
      have e1 : ∀ a a' : Fin 3, n3 (V fun r => z (.inl r)) ≤ A * wg dS z ^ (3 * K) * Real.exp (-(c * enorm4 (dS.pos (z (.inl a)).1 - dS.pos (z (.inl a')).1))) :=
        fun a a' => (h _ a a').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
          rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp (J := Fin 3) Sum.inl z) K) hA) (Real.exp_pos _).le)
      have e2 : ∀ a a' : Fin 3, n3 (V fun r => z (.inr r)) ≤ A * wg dS z ^ (3 * K) * Real.exp (-(c * enorm4 (dS.pos (z (.inr a)).1 - dS.pos (z (.inr a')).1))) :=
        fun a a' => (h _ a a').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
          rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp (J := Fin 3) Sum.inr z) K) hA) (Real.exp_pos _).le)
      have eP : 0 ≤ A * wg dS z ^ (3 * K) := mul_nonneg hA (pow_nonneg w0 _)
      have e0 : ∀ x : Dir → ℝ, Real.exp (-(c * enorm4 x)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (enorm4_nonneg x)))
      have eM : 1 ≤ Real.exp (c * M) := Real.one_le_exp (by positivity)
      rw [n3_smul]
      by_cases q : ψ (fun r => (z r).1) = 0
      · rw [q, abs_zero, zero_mul]; positivity
      have key : n3 (V fun r => z (.inl r)) * n3 (V fun r => z (.inr r)) ≤ (A * wg dS z ^ (3 * K)) * (A * wg dS z ^ (3 * K)) *
          (Real.exp (c * M) * Real.exp (-(c * enorm4 (dS.pos (z r).1 - dS.pos (z s).1)))) := by
        have mix : ∀ a b : Fin 3, n3 (V fun r => z (.inl r)) * n3 (V fun r => z (.inr r)) ≤ (A * wg dS z ^ (3 * K)) * (A * wg dS z ^ (3 * K)) *
            (Real.exp (c * M) * Real.exp (-(c * enorm4 (dS.pos (z (.inl a)).1 - dS.pos (z (.inr b)).1)))) := fun a b => by
          obtain ⟨a', b', hab⟩ := hcut _ q a b
          refine (mul_le_mul (e1 a a') (e2 b b') (n3_nonneg _) (mul_nonneg eP (Real.exp_pos _).le)).trans ?_
          rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg eP eP)
          have := mul_le_mul_of_nonneg_left hab hc.le
          linarith
        rcases r with r | r <;> rcases s with s | s
        · refine (mul_le_mul (e1 r s) ((e2 0 0).trans (mul_le_of_le_one_right eP (e0 _))) (n3_nonneg _) (mul_nonneg eP (Real.exp_pos _).le)).trans ?_
          have := mul_le_mul_of_nonneg_right eM (Real.exp_pos (-(c * enorm4 (dS.pos (z (.inl r)).1 - dS.pos (z (.inl s)).1)))).le
          rw [one_mul] at this
          calc _ = (A * wg dS z ^ (3 * K)) * (A * wg dS z ^ (3 * K)) * Real.exp (-(c * enorm4 (dS.pos (z (.inl r)).1 - dS.pos (z (.inl s)).1))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg eP eP)
        · exact mix r s
        · rw [YMFlow.Lib.Misc.enorm4_sub_comm]; exact mix s r
        · refine (mul_le_mul ((e1 0 0).trans (mul_le_of_le_one_right eP (e0 _))) (e2 r s) (n3_nonneg _) eP).trans ?_
          have := mul_le_mul_of_nonneg_right eM (Real.exp_pos (-(c * enorm4 (dS.pos (z (.inr r)).1 - dS.pos (z (.inr s)).1)))).le
          rw [one_mul] at this
          calc _ = (A * wg dS z ^ (3 * K)) * (A * wg dS z ^ (3 * K)) * Real.exp (-(c * enorm4 (dS.pos (z (.inr r)).1 - dS.pos (z (.inr s)).1))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg eP eP)
      refine (mul_le_mul (hψ.le _) ((n3_mul_le _ _).trans key) (n3_nonneg _) zero_le_one).trans (le_of_eq ?_)
      rw [pow_add]; ring
    refine (hv.mul (L3_tp hL).gb).congr fun z => ?_
    exact (smT _ _ _).symm

/-- **The order of the three lines does not matter.** -/
theorem cub_perm (hS : StOk N dS cp) (s3 : ∀ (σ : Equiv.Perm (Fin 3)) z, V (fun r => z (σ r)) = V z)
    (hψ : ∀ (σ : Equiv.Perm (Fin 3)) s, ψ (fun r => s (Equiv.sumCongr σ σ r)) = ψ s)
    (hd : Dn dS fun z => ψ (fun r => (z r).1) • (VV V z * L3 L z)) (σ : Equiv.Perm (Fin 3)) : cub cp V ψ (fun i => L (σ i)) = cub cp V ψ L := by
  unfold cub
  rw [← hd.relabel hS (Equiv.sumCongr σ.symm σ.symm) (.inl 0) (.inl 0)]
  refine cs_congr fun z _ => ?_
  have e1 : ψ (fun r => (z (Equiv.sumCongr σ.symm σ.symm r)).1) = ψ fun r => (z r).1 := hψ σ.symm fun r => (z r).1
  have e2 : VV V (fun r => z (Equiv.sumCongr σ.symm σ.symm r)) = VV V z :=
    congrArg₂ (· * ·) (s3 σ.symm fun r => z (.inl r)) (s3 σ.symm fun r => z (.inr r))
  have e3 : L3 L (fun r => z (Equiv.sumCongr σ.symm σ.symm r)) = L3 (fun i => L (σ i)) z := by
    unfold L3
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ => ?_
    show L (σ i) ![z (.inl (σ.symm (σ i))), z (.inr (σ.symm (σ i)))] = _
    rw [Equiv.symm_apply_apply]
  rw [e1, e2, e3]

/-- **The cubic graph with the line `r + g`.** -/
theorem cub_split (hS : StOk N dS cp) (hV : Vx X dS V) (s3 : ∀ (σ : Equiv.Perm (Fin 3)) z, V (fun r => z (σ r)) = V z) (hg : Vx X dS g)
    (hr : Tp X dS r) (hψ : CutOk dS ψ) : cub cp V ψ (fun _ => fun x => r x + g x) =
      cub cp V ψ ![r, r, r] + (3 : ℝ) • cub cp V ψ ![g, r, r] + (3 : ℝ) • cub cp V ψ ![g, r, g] + cub cp V ψ ![g, g, g] := by
  have tp : ∀ L : Fin 3 → (Fin 2 → S × LieIdx N) → T3, (∀ i, L i = r ∨ L i = g) → Dn dS fun z => ψ (fun r => (z r).1) • (VV V z * L3 L z) :=
    fun L h => cub_dn_cut hV (fun i => by rcases h i with q | q <;> rw [q]; exacts [hr, hg.tp]) hψ
  have hd : ∀ a b c : (Fin 2 → S × LieIdx N) → T3, (a = r ∨ a = g) → (b = r ∨ b = g) → (c = r ∨ c = g) →
      Dn dS fun z => ψ (fun r => (z r).1) • (VV V z * L3 ![a, b, c] z) := fun a b c ha hb hc => tp _ fun i => by fin_cases i <;> assumption
  have L' : r = r ∨ r = g := .inl rfl
  have R' : g = r ∨ g = g := .inr rfl
  have p1 : cub cp V ψ ![r, g, r] = cub cp V ψ ![g, r, r] := by
    rw [← cub_perm hS s3 hψ.perm (hd g r r R' L' L') (Equiv.swap 0 1)]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have p2 : cub cp V ψ ![r, r, g] = cub cp V ψ ![g, r, r] := by
    rw [← cub_perm hS s3 hψ.perm (hd g r r R' L' L') (Equiv.swap 0 2)]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have p3 : cub cp V ψ ![g, g, r] = cub cp V ψ ![g, r, g] := by
    rw [← cub_perm hS s3 hψ.perm (hd g r g R' L' R') (Equiv.swap 1 2)]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have p4 : cub cp V ψ ![r, g, g] = cub cp V ψ ![g, r, g] := by
    rw [← cub_perm hS s3 hψ.perm (hd g r g R' L' R') (Equiv.swap 0 1)]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have e : cub cp V ψ (fun _ => fun x => r x + g x) = cub cp V ψ ![r, r, r] + cub cp V ψ ![g, r, r] + (cub cp V ψ ![r, g, r] + cub cp V ψ ![r, r, g]) +
      (cub cp V ψ ![g, g, r] + cub cp V ψ ![g, r, g]) + (cub cp V ψ ![r, g, g] + cub cp V ψ ![g, g, g]) := by
    unfold cub
    have a1 := hd r r r L' L' L'
    have a2 := hd g r r R' L' L'
    have a3 := hd r g r L' R' L'
    have a4 := hd r r g L' L' R'
    have a5 := hd g g r R' R' L'
    have a6 := hd g r g R' L' R'
    have a7 := hd r g g L' R' R'
    have a8 := hd g g g R' R' R'
    rw [← a1.cs_add hS a2, ← a3.cs_add hS a4, ← a5.cs_add hS a6, ← a7.cs_add hS a8, ← (a1.add a2).cs_add hS (a3.add a4),
      ← ((a1.add a2).add (a3.add a4)).cs_add hS (a5.add a6), ← (((a1.add a2).add (a3.add a4)).add (a5.add a6)).cs_add hS (a7.add a8)]
    refine cs_congr fun z _ => ?_
    simp only [← smul_add]
    refine congrArg _ ?_
    simp only [L3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, p1, p2, p3, p4]
  module

end YMFlow.M3.Proofs.Ends
