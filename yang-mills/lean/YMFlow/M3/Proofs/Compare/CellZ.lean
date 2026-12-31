module

public import YMFlow.M3.Proofs.Compare.CellA

/-!
# l.compare: the cancellation (c) of l.twovertices for the composed line (Step 4)

The sum of `(e - x)_i Φ'''(e,s₁,s₂)𝒟(e,x)𝓘₀(x,y)` at `t = 0` against fields which are constant in space is the sum of `Φ'''` against three such
fields (`dK_sum`, `i0_sum`), which vanishes by the inversion.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ}

/-- The factor `(e - x)_i` at the first vertex. -/
@[expose] def pI (b : ℕ) (i : Dir) (c : Fin (4 + 3) → JSlot N) : ℝ :=
  dl c * ((jointSiteSites b).pos (c 3).1 i - (jointSiteSites b).pos (c 5).1 i)

/-- The component of a field which is constant in space. -/
private def cA (b : ℕ) (c : Option Dir → Lie N) (s : JSlot N) : ℝ := sLen b s.1 * inner ℝ (lieBasis N s.2) (c (sDir s.1))

private def EZ (p : (Fin 3 → JSlot N) × (JSlot N × JSlot N)) : Fin (4 + 3) → JSlot N :=
  ![p.1 0, p.2.2, p.1 2, p.1 1, p.1 1, p.2.1, p.2.1]

private theorem EZ_inj : Function.Injective (EZ (N := N)) := fun p p' h => by
  have h1 : ∀ r, EZ p r = EZ p' r := fun r => by rw [h]
  refine Prod.ext (funext fun r => ?_) (Prod.ext (h1 5) (h1 1))
  fin_cases r
  · exact h1 0
  · exact h1 3
  · exact h1 2

section Main

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (i : Dir) (cv : Fin 3 → Option Dir → Lie N)

private def pre (d : Fin 3 → JSlot N) : ℝ :=
  if sCellPt K.b (d 0).1 = 0 then vP K X W0 2 d 0 * (cA K.b (cv 0) (d 0) * cA K.b (cv 2) (d 2)) else 0

private def gZ (e : JSlot N) (q : JSlot N × JSlot N) : ℝ :=
  ((jointSiteSites K.b).pos e.1 i - (jointSiteSites K.b).pos q.1.1 i) * vD K.b X 0 ![e, q.1] 0 * (i0K K X ![q.1, q.2] 0 * cA K.b (cv 1) q.2)

private theorem EZ_at (p : (Fin 3 → JSlot N) × (JSlot N × JSlot N)) :
    cellSum0Summand K.b (fun c j => W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) c j) (pI K.b i) cv (EZ p) =
      pre K X W0 cv p.1 * gZ K X i cv (p.1 1) p.2 := by
  obtain ⟨d, x, y⟩ := p
  unfold cellSum0Summand pre
  by_cases h : sCellPt K.b (d 0).1 = 0
  · rw [if_pos h, if_pos (show sCellPt K.b (EZ (d, (x, y)) 0).1 = 0 from h), Fin.prod_univ_three]
    have e1 : W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) (EZ (d, (x, y))) = vP K X W0 2 d * vD K.b X 0 ![d 1, x] * i0K K X ![x, y] := by
      rw [W7_val]
      refine (if_pos rfl).trans (congrArg₂ (· * ·) ((if_pos rfl).trans (congrArg₂ (· * ·) ?_ rfl)) rfl)
      refine Eq.trans ?_ (vP_perm K X W0 2 (Equiv.swap 0 1) d)
      exact congrArg _ (funext fun r => by fin_cases r <;> rfl)
    have e2 : pI K.b i (EZ (d, (x, y))) = (jointSiteSites K.b).pos (d 1).1 i - (jointSiteSites K.b).pos x.1 i := by
      unfold pI dl
      rw [if_pos ⟨rfl, rfl⟩, one_mul]; rfl
    have e3 : W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) (EZ (d, (x, y))) 0 = vP K X W0 2 d 0 * vD K.b X 0 ![d 1, x] 0 * i0K K X ![x, y] 0 := by
      rw [e1, T3.mul_apply0, T3.mul_apply0]
    show pI K.b i (EZ (d, (x, y))) * W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) (EZ (d, (x, y))) 0 *
      (cA K.b (cv 0) (d 0) * cA K.b (cv 1) y * cA K.b (cv 2) (d 2)) = _
    rw [e2, e3]
    unfold gZ
    ring
  · rw [if_neg h, if_neg (show ¬sCellPt K.b (EZ (d, (x, y)) 0).1 = 0 from h), zero_mul]

private theorem EZ_range (c : Fin (4 + 3) → JSlot N)
    (h : cellSum0Summand K.b (fun c j => W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) c j) (pI K.b i) cv c ≠ 0) : c ∈ Set.range (EZ (N := N)) := by
  have hd : dl c ≠ 0 := fun h0 => h (by unfold cellSum0Summand pI; split_ifs <;> simp [h0])
  have hd' : c 3 = c 4 ∧ c 5 = c 6 := by by_contra q; exact hd (by unfold dl; rw [if_neg q])
  refine ⟨(![c 0, c 3, c 2], (c 5, c 1)), funext fun r => ?_⟩
  fin_cases r
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hd'.1
  · rfl
  · exact hd'.2

/-- The field at the second slot after the sums. -/
private def cN (i : Dir) (u : Lie N) : Option Dir → Lie N := fun o => Option.elim o 0 fun j => if j = i then -u else 0

private theorem gZ_sum (e : JSlot N) (h : Summable (gZ K X i cv e)) : ∑' q, gZ K X i cv e q = cA K.b (cN i (cv 1 none)) e := by
  rw [h.tsum_prod]
  let c : LieIdx N → ℝ := fun β => inner ℝ (lieBasis N β) (cv 1 none)
  have e1 : ∀ x : JSlot N, ∑' y : JSlot N, gZ K X i cv e (x, y) =
      ((jointSiteSites K.b).pos e.1 i - (jointSiteSites K.b).pos x.1 i) * vD K.b X 0 ![e, x] 0 * Sum.elim (fun _ => 0) (fun _ => c x.2) x.1 := fun x => by
    rw [← i0_sum K X x c, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    unfold gZ
    refine congrArg (((jointSiteSites K.b).pos e.1 i - (jointSiteSites K.b).pos x.1 i) * vD K.b X 0 ![e, x] 0 * ·) ?_
    obtain ⟨y | y, β⟩ := y
    · have hy : i0K K X ![x, (.inl y, β)] = 0 :=
        emb_off_r (j := Sum.inr) (j' := jcp K.b) (IzeroKer K X) _ (by rintro ⟨s, hs⟩; exact Sum.inr_ne_inl hs)
      show i0K K X ![x, (.inl y, β)] 0 * _ = i0K K X ![x, (.inl y, β)] 0 * _
      rw [hy]
      exact (zero_mul _).trans (zero_mul _).symm
    · exact congrArg (i0K K X ![x, (.inr y, β)] 0 * ·) (one_mul _)
  rw [tsum_congr e1]
  obtain ⟨e | e, α⟩ := e
  · rw [dK_sum K X e α i c]
    show _ = jlen K.b e * inner ℝ (lieBasis N α) (if jdir e = i then -cv 1 none else 0)
    split_ifs
    · rw [inner_neg_right, mul_one]; ring
    · rw [inner_zero_right]; ring
  · refine (tsum_congr fun x => ?_).trans (tsum_zero.trans ?_)
    · rw [dK_off K X (Or.inl ⟨e, rfl⟩), T3.zero_apply, mul_zero, zero_mul]
    · show (0 : ℝ) = 1 * inner ℝ (lieBasis N α) 0
      rw [inner_zero_right, mul_zero]

/-- **The cancellation (c)** for the vertex composed with `𝒟` and `𝓘₀`. -/
theorem cell_W7 (hs : Summable fun c => |cellSum0Summand K.b (fun c j => W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) c j) (pI K.b i) cv c|) :
    cellSum0 K.b (fun c j => W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) c j) (pI K.b i) cv = 0 := by
  have h1 : Summable fun p : (Fin 3 → JSlot N) × (JSlot N × JSlot N) => pre K X W0 cv p.1 * gZ K X i cv (p.1 1) p.2 := by
    refine (hs.of_abs.comp_injective EZ_inj).congr fun p => ?_
    exact EZ_at K X W0 i cv p
  let c' : Fin 3 → Option Dir → Lie N := ![cv 0, cN i (cv 1 none), cv 2]
  have h2 := cellSum0_jointPhiVert (k := 0) K X W0 (by decide) (p := fun _ => 1) (fun _ _ => rfl) (fun _ => rfl) c'
  unfold cellSum0 at h2 ⊢
  rw [← h2, ← EZ_inj.tsum_eq fun c hc => EZ_range K X W0 i cv c hc, tsum_congr (EZ_at K X W0 i cv), h1.tsum_prod]
  refine tsum_congr fun d => ?_
  refine (tsum_mul_left (a := pre K X W0 cv d) (f := gZ K X i cv (d 1))).trans ?_
  have e1 : pre K X W0 cv d * ∑' q, gZ K X i cv (d 1) q = pre K X W0 cv d * cA K.b (cN i (cv 1 none)) (d 1) := by
    by_cases h0 : pre K X W0 cv d = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [gZ_sum K X i cv (d 1) ((summable_mul_left_iff h0).1 (h1.prod_factor d))]
  rw [e1]
  unfold cellSum0Summand pre
  by_cases h : sCellPt K.b (d 0).1 = 0
  · rw [if_pos h, if_pos (show sCellPt K.b (d 0).1 = 0 from h), Fin.prod_univ_three]
    show _ = 1 * vP K X W0 2 d 0 * (cA K.b (cv 0) (d 0) * cA K.b (cN i (cv 1 none)) (d 1) * cA K.b (cv 2) (d 2))
    ring
  · rw [if_neg h, if_neg (show ¬sCellPt K.b (d 0).1 = 0 from h), zero_mul]

end Main

end YMFlow.M3.Proofs.Compare
