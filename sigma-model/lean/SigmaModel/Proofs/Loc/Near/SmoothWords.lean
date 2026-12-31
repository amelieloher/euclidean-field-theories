module

public import SigmaModel.Proofs.Loc.Near.Ambient
public import SigmaModel.Proofs.Loc.Near.SmoothTerms
public import SigmaModel.Proofs.Obs.Loads.Walk

/-! Ordered derivatives and locality of each smooth term in `LocDerivativeNear`
(L2886–L2889 and L3002–L3008). -/

public section

namespace SigmaModel.LocNear

theorem jet_nonneg {G : Type} [AddCommGroup G] {n r : ℕ} (T : Periods G)
    (o : G) (Y : Finset (EdgeOf G)) (F : Config G n → ℝ)
    (q : Config G n) {u N : ℝ} (hu : 0 ≤ u) (hq : ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u)
    (h : T.JetLe r u o Y F N) : 0 ≤ N := by
  obtain ⟨a, ha, hb⟩ := h
  apply le_trans _ ha
  refine Finset.sum_nonneg fun m hm => ?_
  have h := hb m (by simpa using hm) q hq (fun _ _ => (0 : Skew n)) (by
    intro j x v
    simp [show 0 ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ by positivity])
  exact (norm_nonneg _).trans h

theorem smooth_word_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
      (T : Periods G) (o : G) (Y : Finset (EdgeOf G)) (F : Config G n → ℝ)
      (q : Config G n) (u N : ℝ), 0 < u → u ≤ 1 → (∀ e ∈ Y, ‖T.diff q e‖ < 4 * u) →
      T.JetLe k u o Y F N →
      (∀ (m : ℕ) (A : Fin m → G → Skew n),
        ContDiffAt ℝ k (fun z : Fin m → ℝ => F (rotateSpins A z q)) 0) →
      ∀ (word : LocWord G n), word.length = k → word.IsUnit →
      |locWordDeriv word F q| ≤ C * N * u⁻¹ ^ k := by
  classical
  obtain ⟨C, hC, hA⟩ := smooth_term_ambient k
  obtain ⟨C', hC', hw⟩ := Bg.RotWordAmbient.proof k hk
  refine ⟨C' * C, by positivity, ?_⟩
  intro G _ _ n T o Y F q u N hu hu1 hq hj hs word hlen hword
  obtain ⟨f, hf, hf', hbound⟩ := hA T o Y F q u N hu hu1 hq hj hs
  rw [ambient_word_jet word hword q F f hf (by rwa [hlen]), ← Real.norm_eq_abs]
  have hN := jet_nonneg T o Y F q hu.le hq hj
  have hz : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hu1
  have h := hw n f q (C * N * u⁻¹ ^ k) hf' (fun j _ hj =>
    (hbound j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hj) (by positivity)))
    word hlen (fun c hc => (hword c hc).2)
  exact h.trans_eq (by ring)

theorem word_zero_of_disjoint {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (T : Periods G) {k M : ℕ} {u δ : ℝ} (F : TermFamily ℝ n G)
    (hF : F.IsRegular T k M u 64 δ) (o : G) (P : Finset G) (Y : Finset (EdgeOf G))
    (q : Config G n) (word : LocWord G n) (hlen : 1 ≤ word.length) (hw : word.IsUnit)
    (hP : ∀ c ∈ word, c.1 ∉ P) :
    locWordDeriv word (F o P Y) q = 0 := by
  have he (z : Fin word.length → ℝ) : F o P Y (locSpinFlow word z q) = F o P Y q := by
    by_cases h : ∃ p, F o P Y p ≠ 0
    · obtain ⟨p, hp⟩ := h
      apply hF.isLocal o P Y
      intro x hx
      apply (spin_motion word hw z q ‖z‖ (norm_nonneg _)
        (fun j => (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ j)) x).2
      rintro hmem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
      exact hP c hc ((hF.supp o P Y (by intro hzero; exact hp (congrFun hzero p))).2.1 hx)
    · have hzero (p : Config G n) : F o P Y p = 0 := not_not.mp (fun hp => h ⟨p, hp⟩)
      rw [hzero, hzero]
  simp only [locWordDeriv, he]
  rw [iteratedFDeriv_const_of_ne (by omega : word.length ≠ 0)]
  rfl

end SigmaModel.LocNear
