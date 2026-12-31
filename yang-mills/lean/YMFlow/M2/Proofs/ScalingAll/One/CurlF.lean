module

public import YMFlow.M2.Proofs.ScalingAll.One.Curl4

/-!
# Part (i) of l.scaling: the coefficients of `F` through `𝓕`

`F(e_1,…,e_n) = Σ_{p_1,…,p_n} (∏_s curl 1_{e_s}(p_s)) 𝓕(p_1,…,p_n)` (`Factorises` on single-link
fields; a finite sum).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

/-- `cc p e = (curl 1_e)(p)`. -/
@[expose] def cc (p : Plaq ℤ) (e : Link ℤ) : ℝ := curl (unitField e) p

theorem curl_single (p : Plaq ℤ) (e : Link ℤ) (X : Lie N) :
    curl (⇑(Finsupp.single e X)) p = cc p e • X := by
  unfold cc curl unitField
  simp only [Finsupp.single_apply, Pi.single_apply, add_smul, sub_smul, ite_smul, one_smul, zero_smul]
  simp only [eq_comm]

theorem exists_link_of_cc {p : Plaq ℤ} {e : Link ℤ} (h : cc p e ≠ 0) : ∃ k, p.links k = e := by
  by_contra hne
  simp only [not_exists] at hne
  apply h
  unfold cc curl unitField
  have h0 := hne 0
  have h1 := hne 1
  have h2 := hne 2
  have h3 := hne 3
  simp only [Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem mem_plaqAround {p : Plaq ℤ} {e : Link ℤ} (h : ∃ k, p.links k = e) : p ∈ plaqAround {e} := by
  obtain ⟨k, hk⟩ := h
  unfold plaqAround
  rw [Finset.mem_filter]
  refine ⟨?_, ⟨k, by rw [hk]; exact Finset.mem_singleton_self e⟩⟩
  rw [Finset.singleton_biUnion, Finset.mem_image]
  obtain ⟨x, o⟩ := p
  subst hk
  fin_cases k
  · exact ⟨(0, o), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(1, o), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(2, o), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(0, o), Finset.mem_univ _, by simp [Plaq.links]⟩

theorem cc_eq_zero {p : Plaq ℤ} {e : Link ℤ} (h : p ∉ plaqAround {e}) : cc p e = 0 := by
  by_contra h'
  exact h (mem_plaqAround (exists_link_of_cc h'))

/-- **The coefficients of `F` through `𝓕`.** -/
theorem coef_curl {l : ℕ} {F : Form N l} {𝓕 : PForm N l} (hF : PForm.Factorises F 𝓕)
    (es : Fin l → Link ℤ) :
    F es = ∑ ps ∈ Fintype.piFinset (fun s => plaqAround {es s}), (∏ s, cc (ps s) (es s)) • 𝓕 ps := by
  ext Xs
  have h := hF (fun s => Finsupp.single (es s) (Xs s))
  rw [Form.evalFin_single] at h
  rw [h, _root_.sum_apply]
  unfold PForm.evalCurl
  simp only [curl_single]
  refine Finset.sum_subset ?_ ?_ |>.trans (Finset.sum_congr rfl fun ps _ => ?_)
  · intro ps hps
    rw [Fintype.mem_piFinset] at hps ⊢
    intro s
    have := hps s
    refine Finset.mem_of_subset ?_ this
    unfold plaqAround
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    obtain ⟨h1, k, hk⟩ := hq
    have hk' : q.links k = es s := Finset.mem_singleton.1 (Finsupp.support_single_subset hk)
    exact ⟨Finset.biUnion_subset_biUnion_of_subset_left _ (by
      intro e he; rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]
      exact Finset.mem_singleton_self _) h1, k, Finset.mem_singleton.2 hk'⟩
  · intro ps hps0 hps
    simp only [Fintype.mem_piFinset, not_forall] at hps
    obtain ⟨s, hs⟩ := hps
    have : Xs s = 0 := by
      by_contra hX
      apply hs
      rw [Finsupp.support_single _ hX]
      exact Fintype.mem_piFinset.1 hps0 s
    exact (𝓕 ps).map_coord_zero s (by simp [this])
  · rw [_root_.smul_apply, ContinuousMultilinearMap.map_smul_univ]

end YMFlow.M2.Proofs.ScalingAll
