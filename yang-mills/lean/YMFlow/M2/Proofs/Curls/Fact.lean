module

public import YMFlow.M2.Proofs.Curls.Phi

/-!
# l.curls: the factorisation `F(A_1,…,A_l) = 𝓕(curl A_1,…,curl A_l)`

If the boundaries of `𝓕` in all slots give back the chain of `F` (for every tuple `Xs`), then at link
cubes `F(e_1,…,e_l)[Xs] = Σ_{p_s} Π_s sig(p_s,e_s) 𝓕(p_1,…,p_l)[Xs]` (`dall_expand`); summing over the
links and expanding `curl A_s(p) = Σ_e sig(p,e) A_s(e)` by multilinearity gives the factorisation.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Curls

open YMFlow

variable {N : ℕ}

theorem ite_support_eq (A : Link ℤ →₀ Lie N) (l : Link ℤ) :
    (if l ∈ A.support then A l else 0) = A l := by
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

/-- `curl A(p) = Σ_e sig(p,e) A(e)`. -/
theorem curl_eq_sum (A : Link ℤ →₀ Lie N) (p : Plaq ℤ) :
    curl (⇑A) p = ∑ e ∈ A.support, sig p e • A e := by
  simp only [sig, add_smul, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_support_eq]
  rfl

/-- A plaquette with a boundary link in `S` is one of the plaquettes around `S`. -/
theorem mem_plaqAround {S : Finset (Link ℤ)} {p : Plaq ℤ} {e : Link ℤ} (he : e ∈ S)
    (h : HasLink p e) : p ∈ plaqAround S := by
  unfold plaqAround
  rw [Finset.mem_filter, Finset.mem_biUnion]
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  rcases h with h | h | h | h <;> subst h
  · exact ⟨⟨_, he, Finset.mem_image.2 ⟨(0, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp⟩⟩, 0, he⟩
  · exact ⟨⟨_, he, Finset.mem_image.2 ⟨(1, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp⟩⟩, 1, he⟩
  · exact ⟨⟨_, he, Finset.mem_image.2 ⟨(2, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp⟩⟩, 2, he⟩
  · exact ⟨⟨_, he, Finset.mem_image.2 ⟨(0, ⟨(i, j), hij⟩), Finset.mem_univ _, by simp⟩⟩, 3, he⟩

/-- **The factorisation.** -/
theorem factorises {k : ℕ} (F : Form N (k + 2))
    (hmain : ∀ Xs : Fin (k + 2) → Lie N,
      bdS (Fin.last (k + 1)) (bdUp k (k + 1) ((mainG k).T (toCh F Xs))) = toCh F Xs) :
    PForm.Factorises F (phi N k F) := by
  classical
  intro A
  set P : Fin (k + 2) → Finset (Plaq ℤ) := fun s => plaqAround (A s).support
  unfold Form.evalFin PForm.evalCurl
  have hl : ∀ es ∈ Fintype.piFinset (fun i => (A i).support),
      F es (fun i => A i (es i)) = ∑ ps ∈ Fintype.piFinset P,
        (∏ s, sig (ps s) (es s)) * phi N k F ps (fun i => A i (es i)) := by
    intro es hes
    rw [← toCh_lc F _ es, ← hmain, dall_expand _ es P fun s p hp =>
      mem_plaqAround (Fintype.mem_piFinset.1 hes s) hp]
    rfl
  rw [Finset.sum_congr rfl hl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ps _ => ?_
  simp only [curl_eq_sum]
  rw [ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

end YMFlow.M2.Proofs.Curls
