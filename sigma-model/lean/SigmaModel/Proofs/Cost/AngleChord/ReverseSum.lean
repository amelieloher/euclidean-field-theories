module

public import SigmaModel.Proofs.Cost.AngleChord.Centering
public import SigmaModel.Proofs.Cost.AngleChord.OrthogonalSum

/-! The descending martingale estimate for a sequence of one-level tests, L5012–L5016. -/

public section

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.CostAngleChord

variable {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {Ag : ℕ → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The difference of the endpoint tests is bounded by the square sum of the centred
increments and the sum of their conditional means. -/
theorem reverse_test_bound (hn : 3 ≤ n) (hcompat : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (l h : ℕ) (hlh : l + h ≤ J) (q : ℝ) (hq : 2 ≤ q)
    (F : ∀ i : Fin (J + 1), Config (X.Grp i) n → E)
    (G : ∀ i : Fin J, Config (X.Grp (i + 1)) n → E)
    (hF : ∀ i, Measurable (F i))
    (hG : ∀ (i : Fin J), l ≤ i.val → i.val < l + h → Measurable (G i))
    (C a c : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hFB : ∀ i V, ‖F i V‖ ≤ C)
    (hGB : ∀ (i : Fin J), l ≤ i.val → i.val < l + h → ∀ V, ‖G i V‖ ≤ 2 * C)
    (hmean : ∀ (i : Fin J), l ≤ i.val → i.val < l + h → ∀ V, G i V =
      ∫ u, F i.castSucc u - F i.succ V ∂X.locBelow g b β i V)
    :
    let μ := X.locHistoryLaw (n := n) g b β J
    (∀ (i : Fin J), l ≤ i.val → i.val < l + h →
      lpNorm (fun v : X.LocHistory J n => F i.castSucc (v i.castSucc) -
        F i.succ (v i.succ)) (ENNReal.ofReal q) μ ≤ a) →
    (∀ (i : Fin J), l ≤ i.val → i.val < l + h →
      lpNorm (fun v : X.LocHistory J n => G i (v i.succ)) (ENNReal.ofReal q) μ ≤ c) →
    lpNorm (fun v : X.LocHistory J n =>
      F ⟨l, by omega⟩ (v ⟨l, by omega⟩) -
      F ⟨l + h, by omega⟩ (v ⟨l + h, by omega⟩)) (ENNReal.ofReal q) μ ≤
      Real.sqrt ((q - 1) * h) * (a + c) + h * c := by
  intro μ hDn hGn
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g Ag b β J X hcompat hr).1
  let idx (j : ℕ) (hj : j < h) : Fin J := ⟨l + h - 1 - j, by omega⟩
  let f (i : Fin J) (z : Config (X.Grp (i + 1)) n × Config (X.Grp i) n) :=
    F i.castSucc z.2 - F i.succ z.1
  let D (i : Fin J) (v : X.LocHistory J n) := f i (v i.succ, v i.castSucc)
  let W (j : ℕ) (v : X.LocHistory J n) :=
    if hj : j < h then G (idx j hj) (v (idx j hj).succ) else 0
  let U (j : ℕ) (v : X.LocHistory J n) :=
    if hj : j < h then D (idx j hj) v - W j v else 0
  have hmD (i : Fin J) : Measurable (D i) := by
    exact ((hF i.castSucc).comp (measurable_pi_apply i.castSucc)).sub
      ((hF i.succ).comp (measurable_pi_apply i.succ))
  have hmW (j : ℕ) : Measurable (W j) := by
    by_cases hj : j < h
    · simp only [W, dite_eq_left hj]
      exact (hG (idx j hj) (by dsimp [idx]; omega) (by dsimp [idx]; omega)).comp
        (measurable_pi_apply (idx j hj).succ)
    · simpa only [W, dite_eq_right hj] using (measurable_const (a := (0 : E)))
  have hmU (j : ℕ) : Measurable (U j) := by
    by_cases hj : j < h
    · simp only [U, dite_eq_left hj]
      exact (hmD (idx j hj)).sub (hmW j)
    · simpa only [U, dite_eq_right hj] using (measurable_const (a := (0 : E)))
  have hDB (i : Fin J) (v : X.LocHistory J n) : ‖D i v‖ ≤ 2 * C := by
    calc
      _ ≤ ‖F i.castSucc (v i.castSucc)‖ + ‖F i.succ (v i.succ)‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hFB _ _) (hFB _ _)
      _ = _ := by ring
  have hWB (j : ℕ) (v : X.LocHistory J n) : ‖W j v‖ ≤ 2 * C := by
    by_cases hj : j < h
    · simpa only [W, dite_eq_left hj] using hGB (idx j hj)
        (by dsimp [idx]; omega) (by dsimp [idx]; omega) (v (idx j hj).succ)
    · simp only [W, dite_eq_right hj, norm_zero]
      positivity
  have hUB (j : ℕ) (v : X.LocHistory J n) : ‖U j v‖ ≤ 4 * C := by
    by_cases hj : j < h
    · simp only [U, dite_eq_left hj]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hDB (idx j hj) v) (hWB j v)).trans_eq (by ring))
    · simp only [U, dite_eq_right hj, norm_zero]
      positivity
  have hmemD (i : Fin J) : MemLp (D i) (ENNReal.ofReal q) μ :=
    MemLp.of_bound (hmD i).aestronglyMeasurable _ (.of_forall (hDB i))
  have hmemW (j : ℕ) : MemLp (W j) (ENNReal.ofReal q) μ :=
    MemLp.of_bound (hmW j).aestronglyMeasurable _ (.of_forall (hWB j))
  have hmemU (j : ℕ) : MemLp (U j) (ENNReal.ofReal q) μ :=
    MemLp.of_bound (hmU j).aestronglyMeasurable _ (.of_forall (hUB j))
  have hWn (j : ℕ) (hj : j < h) : lpNorm (W j) (ENNReal.ofReal q) μ ≤ c := by
    simpa only [W, dite_eq_left hj] using
      hGn (idx j hj) (by dsimp [idx]; omega) (by dsimp [idx]; omega)
  have hUn (j : ℕ) (hj : j < h) : lpNorm (U j) (ENNReal.ofReal q) μ ≤ a + c := by
    simp only [U, dite_eq_left hj]
    refine (lpNorm_sub_le (hmemD (idx j hj)) (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))).trans ?_
    exact add_le_add (hDn (idx j hj) (by dsimp [idx]; omega)
      (by dsimp [idx]; omega)) (hWn j hj)
  have hzero (j : ℕ) (hj : j < h) :
      let S := ∑ k ∈ range j, U k
      (∫ v, ‖S v‖ ^ (q - 2) * inner ℝ (S v) (U j v) ∂μ) = 0 := by
    let S : X.LocHistory J n → E := ∑ k ∈ range j, U k
    have hmS : Measurable S := by
      have he : S = fun v => ∑ k ∈ range j, U k v := by
        funext v
        exact Finset.sum_apply v _ _
      rw [he]
      exact Finset.measurable_sum (range j) fun k _ => hmU k
    let T := fun v => ‖S v‖ ^ (q - 2) • S v
    have hT : X.IsLocFuture ((idx j hj).val + 1) T := by
      refine ⟨((Real.continuous_rpow_const (sub_nonneg.mpr hq)).measurable.comp
        hmS.norm).smul hmS, ?_⟩
      intro v v' hv
      have hS : S v = S v' := by
        simp only [S, Finset.sum_apply]
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have kh : k < h := hk'.trans hj
        have h₁ : v (idx k kh).castSucc = v' (idx k kh).castSucc :=
          hv _ (by dsimp [idx]; omega)
        have h₂ : v (idx k kh).succ = v' (idx k kh).succ :=
          hv _ (by dsimp [idx]; omega)
        simp only [U, W, dite_eq_left kh, D, f, h₁, h₂]
      simp only [T, hS]
    have hSB (v : X.LocHistory J n) : ‖S v‖ ≤ (j : ℝ) * (4 * C) := by
      simp only [S, Finset.sum_apply]
      exact (norm_sum_le _ _).trans (by
        calc
          _ ≤ ∑ _k ∈ range j, 4 * C := sum_le_sum fun k _ => hUB k v
          _ = _ := by simp)
    have hTB (v : X.LocHistory J n) : ‖T v‖ ≤ ((j : ℝ) * (4 * C)) ^ (q - 2) *
        ((j : ℝ) * (4 * C)) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hSB v) (sub_nonneg.mpr hq))
        (hSB v) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hfm : Measurable (f (idx j hj)) :=
      ((hF (idx j hj).castSucc).comp measurable_snd).sub
        ((hF (idx j hj).succ).comp measurable_fst)
    have hfB (z : Config (X.Grp ((idx j hj).val + 1)) n × Config (X.Grp (idx j hj)) n) :
        ‖f (idx j hj) z‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans ((add_le_add (hFB (idx j hj).castSucc z.2)
        (hFB (idx j hj).succ z.1)).trans_eq (by ring))
    have h := future_pairing_zero hn hcompat hr (idx j hj) T hT (f (idx j hj)) hfm
      (G (idx j hj)) (hG _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)) _ (2 * C) hTB
      hfB
      (hGB _ (by dsimp [idx]; omega) (by dsimp [idx]; omega))
      (hmean _ (by dsimp [idx]; omega) (by dsimp [idx]; omega))
    simpa only [U, dite_eq_left hj, W, D, T, real_inner_smul_left] using h
  have hsum := orthogonal_sum_bound μ q hq h U W (a + c) c (by positivity)
    (fun j _ => hmemU j) (fun j _ => hmemW j) hUn hWn hzero
  have htel (r : ℕ) (hr' : r ≤ h) (v : X.LocHistory J n) :
      (∑ j ∈ range r, (U j + W j)) v =
      F ⟨l + h - r, by omega⟩ (v ⟨l + h - r, by omega⟩) -
        F ⟨l + h, by omega⟩ (v ⟨l + h, by omega⟩) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, Pi.add_apply, ih (by omega)]
      have hrh : r < h := by omega
      simp only [Pi.add_apply, U, dite_eq_left hrh, sub_add_cancel, D, f]
      have h₁ : (idx r hrh).castSucc = (⟨l + h - (r + 1), by omega⟩ : Fin (J + 1)) :=
        Fin.ext (by dsimp [idx]; omega)
      have h₂ : (idx r hrh).succ = (⟨l + h - r, by omega⟩ : Fin (J + 1)) :=
        Fin.ext (by dsimp [idx]; omega)
      rw [h₁, h₂]
      abel
  have he : ∑ j ∈ range h, (U j + W j) = fun v =>
      F ⟨l, by omega⟩ (v ⟨l, by omega⟩) -
        F ⟨l + h, by omega⟩ (v ⟨l + h, by omega⟩) := by
    funext v
    have ht := htel h le_rfl v
    have ee : (⟨l + h - h, by omega⟩ : Fin (J + 1)) = ⟨l, by omega⟩ :=
      Fin.ext (by change l + h - h = l; omega)
    rw [ee] at ht
    exact ht
  rwa [he] at hsum

end SigmaModel.CostAngleChord
