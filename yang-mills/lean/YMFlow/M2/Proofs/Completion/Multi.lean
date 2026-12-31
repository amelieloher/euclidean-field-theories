module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Iterated derivatives of multilinear maps of functions, at a point

Generic calculus for l.completion: for a continuous multilinear map `M` and smooth functions `f_i`,
* `ml_vanish`: if `f_i` vanishes to order `m_i` at `0`, then `D^k (M ∘ f)(0) = 0` for `k < Σ m_i`;
* `ml_bound`: `‖D^k (M ∘ f)(0)‖ ≤ ‖M‖ β^n (Σ λ_i)^k` if `‖D^j f_i(0)‖ ≤ β λ_i^j` for `j ≤ k`;
* `ml_top`: if `f_i(0) = 0`, then `D^n (M ∘ f)(0) v = Σ_σ M(i ↦ Df_i(0) (v (σ i)))`;
* `listProd_bound`: bounds for the derivatives of a product of a list of functions in a normed algebra.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem contDiff_mlComp {n : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) {f : Fin n → E → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun a => M (fun i => f i a)) :=
  M.contDiff.comp (contDiff_pi.2 hf)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem ml_snoc {n : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => F) G) (f : Fin (n + 1) → E → F) :
    (fun a => M (fun i => f i a)) = fun a =>
      (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (M.curryRight (fun i => f i.castSucc a))
        (f (Fin.last n) a) := by
  funext a
  simp only [ContinuousLinearMap.id_apply, ContinuousMultilinearMap.curryRight_apply]
  congr 1
  exact (Fin.snoc_init_self (fun i => f i a)).symm

private theorem le_infty (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

/-- **Vanishing.** If `D^j f_i(0) = 0` for `j < m_i`, then `D^k (M ∘ f)(0) = 0` for `k < Σ m_i`. -/
theorem ml_vanish : ∀ (n : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) (f : Fin n → E → F) (m : Fin n → ℕ),
    (∀ i, ContDiff ℝ ∞ (f i)) → (∀ i, ∀ j < m i, iteratedFDeriv ℝ j (f i) 0 = 0) →
    ∀ k < ∑ i, m i, iteratedFDeriv ℝ k (fun a => M (fun i => f i a)) 0 = 0
  | 0, _, _, _, _, _, _, _, _, k, hk => by simp at hk
  | n + 1, G, _, _, M, f, m, hf, hm, k, hk => by
    rw [ml_snoc]
    refine norm_le_zero_iff.1 ?_
    refine ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (contDiff_mlComp _ fun i => hf _) (hf _) 0 (le_infty k)
      ContinuousLinearMap.norm_id_le).trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Fin.sum_univ_castSucc] at hk
    by_cases h : i < ∑ j : Fin n, m j.castSucc
    · rw [ml_vanish n M.curryRight (fun j => f j.castSucc) (fun j => m j.castSucc)
        (fun j => hf _) (fun j => hm _) i h]
      simp
    · rw [hm (Fin.last n) (k - i) (by omega)]
      simp

/-- **Bound.** `‖D^k (M ∘ f)(0)‖ ≤ ‖M‖ β^n (Σ λ_i)^k` if `‖D^j f_i(0)‖ ≤ β λ_i^j` for `j ≤ k`. -/
theorem ml_bound : ∀ (n : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) (f : Fin n → E → F) (β : ℝ)
    (lam : Fin n → ℝ) (k : ℕ), (∀ i, ContDiff ℝ ∞ (f i)) → 0 ≤ β → (∀ i, 0 ≤ lam i) →
    (∀ i, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f i) 0‖ ≤ β * lam i ^ j) →
    ‖iteratedFDeriv ℝ k (fun a => M (fun i => f i a)) 0‖ ≤ ‖M‖ * β ^ n * (∑ i, lam i) ^ k
  | 0, G, _, _, M, f, β, lam, k, _, _, _, _ => by
    have hc : (fun a => M (fun i => f i a)) = fun _ => M (fun i => Fin.elim0 i) := by
      funext a
      congr 1
      funext i
      exact i.elim0
    rw [hc]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [norm_iteratedFDeriv_zero]
      exact (M.le_opNorm _).trans (by simp)
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp [zero_pow (by omega : k ≠ 0)]
  | n + 1, G, _, _, M, f, β, lam, k, hf, hβ, hlam, hd => by
    rw [ml_snoc]
    refine ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (contDiff_mlComp _ fun i => hf _) (hf _) 0 (le_infty k)
      ContinuousLinearMap.norm_id_le).trans ?_
    set L := ∑ j : Fin n, lam j.castSucc
    have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => hlam _
    have hM := norm_nonneg M
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun a => M.curryRight (fun j => f j.castSucc a)) 0‖ *
          ‖iteratedFDeriv ℝ (k - i) (f (Fin.last n)) 0‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (‖M‖ * β ^ n * L ^ i) *
            (β * lam (Fin.last n) ^ (k - i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have h1 := ml_bound n M.curryRight (fun j => f j.castSucc) β (fun j => lam j.castSucc) i
            (fun j => hf _) hβ (fun j => hlam _) (fun j j' hj' => hd _ j' (by omega))
          rw [ContinuousMultilinearMap.curryRight_norm] at h1
          have h2 := hd (Fin.last n) (k - i) (by omega)
          gcongr
      _ = ‖M‖ * β ^ (n + 1) * (∑ i, lam i) ^ k := by
          rw [Fin.sum_univ_castSucc, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- **The top derivative.** If `f_i(0) = 0` and `Df_i(0) = L_i`, then
`D^n (M ∘ f)(0) v = Σ_σ M(i ↦ L_i (v (σ i)))`. -/
theorem ml_top {n : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) (f : Fin n → E → F)
    (L : Fin n → E →L[ℝ] F) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (h0 : ∀ i, f i 0 = 0)
    (h1 : ∀ i, fderiv ℝ (f i) 0 = L i) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun a => M (fun i => f i a)) 0 v =
      ∑ σ : Equiv.Perm (Fin n), M (fun i => L i (v (σ i))) := by
  classical
  set r : Fin n → E → F := fun i a => f i a - L i a
  have hr : ∀ i, ContDiff ℝ ∞ (r i) := fun i => (hf i).sub (L i).contDiff
  set g : Finset (Fin n) → Fin n → E → F := fun s i => if i ∈ s then fun a => L i a else r i
  have hg : ∀ s i, ContDiff ℝ ∞ (g s i) := fun s i => by
    simp only [g]
    split_ifs
    · exact (L i).contDiff
    · exact hr i
  have hsplit : (fun a => M (fun i => f i a)) =
      fun a => ∑ s : Finset (Fin n), M (fun i => g s i a) := by
    funext a
    have : (fun i => f i a) = (fun i => L i a) + (fun i => r i a) := by
      funext i; simp [r]
    rw [this, M.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    funext i
    simp only [g, Finset.piecewise]
    split_ifs <;> rfl
  rw [hsplit, iteratedFDeriv_fun_sum_apply (fun s _ =>
    (contDiff_mlComp M (hg s)).contDiffAt.of_le (le_infty n))]
  rw [sum_apply, Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · have hu : (fun a => M (fun i => g Finset.univ i a)) =
        fun a => (M.compContinuousLinearMap L) (fun _ => a) := by
      funext a
      simp [g]
    rw [hu, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
    simp
  · intro s _ hs
    obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ s := by
      by_contra h
      push Not at h
      exact hs (Finset.eq_univ_of_forall h)
    have hv := ml_vanish n M (g s) (fun i => if i ∈ s then 1 else 2) (hg s) (fun i j hj => by
      simp only [g]
      split_ifs with hi
      · rw [if_pos hi] at hj
        have : j = 0 := by omega
        subst this
        ext x
        simp
      · rw [if_neg hi] at hj
        rcases Nat.lt_succ_iff.1 hj |>.lt_or_eq with h | h
        · have : j = 0 := by omega
          subst this
          ext x
          simp [r, h0]
        · subst h
          ext x
          rw [iteratedFDeriv_one_apply]
          simp only [zero_apply]
          have hd : fderiv ℝ (r i) 0 = 0 := by
            have := ((hf i).differentiable (by simp) 0).hasFDerivAt.sub (L i).hasFDerivAt
            rw [h1 i, sub_self] at this
            exact this.fderiv
          rw [hd]
          rfl) n (by
      have hle : ∀ i, 1 ≤ (if i ∈ s then 1 else 2) := fun i => by split_ifs <;> omega
      have h2 : ∑ _i : Fin n, (1 : ℕ) + 1 ≤ ∑ i, (if i ∈ s then 1 else 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _
          (Finset.mem_univ i₀), if_neg hi₀]
        have : ∑ x ∈ Finset.univ.erase i₀, (1 : ℕ) ≤
            ∑ x ∈ Finset.univ.erase i₀, (if x ∈ s then 1 else 2) :=
          Finset.sum_le_sum fun i _ => hle i
        omega
      simp at h2
      omega)
    rw [hv]
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Products of lists.** If `‖D^a g(0)‖ ≤ K^a` for `a ≤ j` and every factor `g` of the list,
`1 ≤ K` and `‖1‖ ≤ 1`, then `‖D^i (Π g)(0)‖ ≤ (n K)^i` for `i ≤ j`, `n` the length. -/
theorem listProd_bound {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (h1 : ‖(1 : A)‖ ≤ 1)
    (K : ℝ) (hK : 1 ≤ K) (j : ℕ) : ∀ (fs : List (E → A)), (∀ g ∈ fs, ContDiff ℝ ∞ g) →
    (∀ g ∈ fs, ∀ a ≤ j, ‖iteratedFDeriv ℝ a g 0‖ ≤ K ^ a) →
    ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun x => (fs.map fun g => g x).prod) 0‖ ≤ (fs.length * K) ^ i
  | [], _, _, i, _ => by
    simp only [List.map_nil, List.prod_nil, List.length_nil, CharP.cast_eq_zero, zero_mul]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      simpa using h1
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp [zero_pow (by omega : i ≠ 0)]
  | g :: fs, hc, hb, i, hi => by
    have hfs : ContDiff ℝ ∞ (fun x => (fs.map fun g => g x).prod) := by
      clear hb
      induction fs with
      | nil => simpa using contDiff_const
      | cons h t ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hc h (by simp)).mul (ih (fun g' hg' => hc g' (by
          rcases List.mem_cons.1 hg' with h' | h'
          · simp [h']
          · simp [h'])))
    have ih := listProd_bound h1 K hK j fs (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => hb g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine (norm_iteratedFDeriv_mul_le (hc g (by simp)) hfs 0 (le_infty i)).trans ?_
    have hK0 : 0 ≤ K := by linarith
    calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a g 0‖ *
          ‖iteratedFDeriv ℝ (i - a) (fun x => (fs.map fun g => g x).prod) 0‖
        ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * K ^ a * (fs.length * K) ^ (i - a) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
          gcongr
          · exact hb g (by simp) a (by omega)
          · exact ih (i - a) (by omega)
      _ = (((fs.length + 1 : ℕ) : ℝ) * K) ^ i := by
          rw [show (((fs.length + 1 : ℕ) : ℝ) * K) = K + fs.length * K by push_cast; ring, add_pow]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring

theorem contDiff_listProd {A : Type} [NormedRing A] [NormedAlgebra ℝ A] :
    ∀ (fs : List (E → A)), (∀ g ∈ fs, ContDiff ℝ ∞ g) →
    ContDiff ℝ ∞ (fun x => (fs.map fun g => g x).prod)
  | [], _ => by simpa using contDiff_const
  | g :: fs, hc => by
    simp only [List.map_cons, List.prod_cons]
    exact (hc g (by simp)).mul (contDiff_listProd fs fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))

/-- **First derivative of a product of a list** of functions with the value `1` at `0`. -/
theorem hasFDerivAt_listProd {A : Type} [NormedRing A] [NormedAlgebra ℝ A] :
    ∀ (fs : List ((E → A) × (E →L[ℝ] A))), (∀ p ∈ fs, HasFDerivAt p.1 p.2 0) →
    (∀ p ∈ fs, p.1 0 = 1) →
    HasFDerivAt (fun x => (fs.map fun p => p.1 x).prod) (fs.map fun p => p.2).sum 0
  | [], _, _ => by simpa using hasFDerivAt_const (1 : A) (0 : E)
  | p :: fs, hd, h1 => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have ih := hasFDerivAt_listProd fs (fun q hq => hd q (List.mem_cons_of_mem _ hq))
      (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
    have hp := hd p (by simp)
    have hv : (fs.map fun p => p.1 (0 : E)).prod = 1 := by
      have : ∀ q ∈ fs.map (fun p => p.1 (0 : E)), q = 1 := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact h1 r (List.mem_cons_of_mem _ hr)
      exact List.prod_eq_one this
    have := HasFDerivAt.mul' hp ih
    rw [h1 p (by simp), hv] at this
    convert this using 1
    · rfl
    rw [add_comm, one_smul]
    congr 1
    ext v
    simp

end YMFlow.M2.Proofs.Completion
