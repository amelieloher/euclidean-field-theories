module

public import YMFlow.M2.Proofs.OnEvent.Assemble
public import YMFlow.M2.Proofs.OnEvent.CubeT
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Misc.Misc12

/-!
# OnEvent: the derivatives of the polynomials `P_j` (09:322-328)

The iterated derivatives of the polynomial of a coordinate kernel, as sums over the remaining slots, on the torus
(`itC`) and for `CKern.polyDeriv`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open Finset YMFlow YMFlow.M2 MvPolynomial YMFlow.Lib.Gaussian

/-- The slots: the first ones from the list, the others from `t`. -/
def glue {σ : Type} {d k : ℕ} (L : List σ) (h : d = L.length + k) (t : Fin k → σ) (i : Fin d) : σ :=
  if hi : (i : ℕ) < L.length then L[(i : ℕ)] else t ⟨i - L.length, by omega⟩

theorem glue_cons {σ : Type} {d k : ℕ} (b : σ) (L : List σ) (h : d + 1 = (b :: L).length + k) (t : Fin k → σ) :
    glue (b :: L) h t = Fin.cons b (glue L (by simp at h; omega) t) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [glue]
  · simp only [glue, Fin.val_succ, List.length_cons, Fin.cons_succ]
    by_cases hi : (i : ℕ) < L.length
    · rw [dif_pos (by omega), dif_pos hi]; simp
    · rw [dif_neg (by omega), dif_neg hi]
      congr 1
      exact Fin.ext (by simp)

variable {N : ℕ} {Lc : ℕ+}

theorem itC_pderiv (b : Cs Lc N) : ∀ (L : List (Cs Lc N)) (p : MvPolynomial (Cs Lc N) ℝ),
    itC (b :: L) p = itC L (pderiv b p)
  | [], _ => rfl
  | a :: L, p => by
    rw [itC, itC, YMFlow.Lib.Gaussian.pderiv_comm, ← itC, itC_pderiv b L, itC]

theorem itC_C_mul (a : ℝ) : ∀ (L : List (Cs Lc N)) (p : MvPolynomial (Cs Lc N) ℝ), itC L (C a * p) = C a * itC L p
  | [], _ => rfl
  | b :: L, p => by rw [itC, itC_C_mul a L, pderiv_C_mul, itC]

theorem itC_sum {κ : Type*} (S : Finset κ) (L : List (Cs Lc N)) (p : κ → MvPolynomial (Cs Lc N) ℝ) :
    itC L (∑ k ∈ S, p k) = ∑ k ∈ S, itC L (p k) := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [itC, ih, map_sum]; rfl

theorem itC_add (L : List (Cs Lc N)) (p q : MvPolynomial (Cs Lc N) ℝ) : itC L (p + q) = itC L p + itC L q := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [itC, ih, map_add]; rfl

theorem itC_C (a : ℝ) {L : List (Cs Lc N)} (hL : L ≠ []) : itC L (C a) = 0 := by
  obtain ⟨b, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  rw [itC_pderiv, pderiv_C, itC_zero]

/-- The iterated derivative of the polynomial of a symmetric kernel. -/
theorem itC_polyK : ∀ (L : List (Cs Lc N)) {d : ℕ} {F : (Fin d → Cs Lc N) → ℝ} (_ : IsSymK F) (k : ℕ)
    (h : d = L.length + k),
    itC L (polyK F) = C ((d.factorial : ℝ) / k.factorial) * polyK fun t : Fin k → Cs Lc N => F (glue L h t)
  | [], d, F, _, k, h => by
    simp only [List.length_nil, zero_add] at h
    subst h
    rw [div_self (by positivity), C_1, one_mul, itC]
    congr 1
  | b :: L, d, F, hF, k, h => by
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at h; omega⟩
    have h' : d = L.length + k := by simp at h; omega
    rw [itC_pderiv, pderiv_polyK hF, itC_C_mul, itC_polyK L (symm_cons hF b) k h', ← mul_assoc, ← C_mul]
    congr 2
    · rw [Nat.factorial_succ]; push_cast; ring
    · funext t
      rw [glue_cons]

theorem itC_polyK_lt : ∀ (L : List (Cs Lc N)) {d : ℕ} {F : (Fin d → Cs Lc N) → ℝ} (_ : IsSymK F)
    (_ : d < L.length), itC L (polyK F) = 0
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | b :: L, 0, F, _, _ => by
    have e : polyK F = C (∑ s, F s) := by simp [polyK]
    rw [e, itC_C _ (by simp)]
  | b :: L, d + 1, F, hF, h => by
    rw [itC_pderiv, pderiv_polyK hF, itC_C_mul, itC_polyK_lt L (symm_cons hF b) (by simpa using h), mul_zero]

/-- The list of the derivatives. -/
abbrev wL {Co : Type} {l : ℕ} (es : Fin l → Co) (as : Fin l → LieIdx N) : List (Co × LieIdx N) :=
  List.ofFn fun i => (es i, as i)

/-- The remaining sum of a derivative of a polynomial. -/
def rest {Co : Type} {d l : ℕ} (F : CKern Co N d) (B : Co → Lie N) (es : Fin l → Co) (as : Fin l → LieIdx N)
    (h : l ≤ d) (cs : Fin (d - l) → Co) : ℝ :=
  ∑ γ : Fin (d - l) → LieIdx N, F.symC (glue (wL es as) (by simp; omega) fun r => (cs r, γ r)) *
    ∏ r, inner ℝ (lieBasis N (γ r)) (B (cs r))

/-- The summand of `CKern.polyDeriv` in directions of the basis. -/
theorem polyDerivTerm_eq {Co : Type} {d l : ℕ} (F : CKern Co N d) (B : Co → Lie N) (es : Fin l → Co)
    (as : Fin l → LieIdx N) (h : l ≤ d) (cs : Fin (d - l) → Co) :
    polyDerivTerm F B es (fun i => lieBasis N (as i)) cs = rest F B es as h cs := by
  classical
  unfold polyDerivTerm rest
  symm
  set ex : (Fin (d - l) → LieIdx N) → Fin d → LieIdx N := fun γ i =>
    if hi : (i : ℕ) < l then as ⟨i, hi⟩ else γ ⟨i - l, by omega⟩
  refine Finset.sum_of_injOn ex ?_ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun α _ hα => ?_) fun γ _ => ?_
  · intro γ _ γ' _ hγ
    funext r
    have := congrFun hγ ⟨l + r, by omega⟩
    simp only [ex] at this
    rw [dif_neg (by simp), dif_neg (by simp)] at this
    simpa using this
  · obtain ⟨i, hi, hne⟩ : ∃ i : Fin d, ∃ hi : (i : ℕ) < l, α i ≠ as ⟨i, hi⟩ := by
      by_contra hc
      push Not at hc
      refine hα ⟨fun r => α ⟨l + r, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), funext fun i => ?_⟩
      simp only [ex]
      split_ifs with hi
      · exact (hc i hi).symm
      · congr 1; exact Fin.ext (by simp; omega)
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp only [derivSlots, dif_pos hi]
    rw [(lieBasis N).inner_eq_ite, if_neg hne]
  · congr 1
    · congr 1
      funext i
      simp only [glue, List.length_ofFn, derivSlots, ex]
      split_ifs with hi
      · simp
      · simp
    · set g : ℕ → ℝ := fun i => if hi : i < d then
        inner ℝ (lieBasis N (ex γ ⟨i, hi⟩)) (derivSlots B es (fun i => lieBasis N (as i)) cs ⟨i, hi⟩).2 else 1
      have e1 : ∏ i : Fin d, inner ℝ (lieBasis N (ex γ i)) (derivSlots B es (fun i => lieBasis N (as i)) cs i).2 =
          ∏ i ∈ Finset.range d, g i := by
        rw [Finset.prod_range]
        exact Finset.prod_congr rfl fun i _ => by simp [g]
      have e2 : ∏ i ∈ Finset.range d, g i = ∏ r ∈ Finset.range (d - l), g (l + r) := by
        conv_lhs => rw [show d = l + (d - l) by omega]
        rw [Finset.prod_range_add, Finset.prod_eq_one fun i hi => ?_, one_mul]
        have hi' := Finset.mem_range.1 hi
        simp only [g, dif_pos (show i < d by omega), ex, dif_pos hi', derivSlots]
        rw [(lieBasis N).inner_eq_ite, if_pos rfl]
      rw [e1, e2, Finset.prod_range]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hr : l + (r : ℕ) < d := by have := r.2; omega
      simp only [g, dif_pos hr, ex, derivSlots]
      rw [dif_neg (by omega), dif_neg (by omega)]
      simp

/-- **The derivative of `B ↦ F[B^d]/d!` on the torus.** -/
theorem eval_itC_polyK {d l : ℕ} (F : CKern (Link (Torus Lc)) N d) (B : Field (Torus Lc) (Lie N))
    (es : Fin l → Link (Torus Lc)) (as : Fin l → LieIdx N) :
    eval (coordC B) (itC (wL es as) (C ((d.factorial : ℝ)⁻¹) * polyK F)) =
      if h : l ≤ d then ((d - l).factorial : ℝ)⁻¹ * ∑ cs, rest F B es as h cs else 0 := by
  have hs : IsSymK (symK F) := fun π s => by
    simp only [symK]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => by simp [Function.comp_assoc]
  rw [itC_C_mul, ← polyK_symK F]
  split_ifs with h
  · rw [itC_polyK (wL es as) hs (d - l) (by simp; omega), ← mul_assoc, ← C_mul, map_mul, eval_C, eval_polyK]
    congr 1
    · have : (d.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [← (Equiv.arrowProdEquivProdArrow (Fin (d - l)) (fun _ => Link (Torus Lc)) fun _ => LieIdx N).symm.sum_comp,
        Fintype.sum_prod_type]
      rfl
  · rw [itC_polyK_lt (wL es as) hs (by simp; omega), mul_zero, map_zero]

end YMFlow.M2.Proofs.OnEvent
