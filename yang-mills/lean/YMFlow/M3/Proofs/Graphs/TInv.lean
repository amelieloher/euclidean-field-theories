module

public import YMFlow.M3.Proofs.Graphs.InvI
public import YMFlow.M3.Proofs.Graphs.TMor

/-!
# x.graphs, stage 6k: the inverse of the orthogonal gauge condition at `Ũ^{(t)}`

The series of `(𝒟_U(0)*𝒟_U(0))⁻¹` by insertion is the Laplace inverse `𝒮` of the fine lattice in the rotated coordinates (`sHm_eq`):
the identity `inv · 𝒟*𝒟 = 1` for the small fields of finite support gives the identity of the series, and the inverse is unique.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open YMFlow.Lib.Taylor (dD SmL sliceX fieldsL atI)
open scoped Classical Topology

variable {N : ℕ}

/-! ## `LL` from exponential decay -/

theorem ExD.ll {α β : Type} {p : α → Dir → ℝ} {q : β → Dir → ℝ} {A : α → β → T3} (h : ExD p q A) :
    LL (fun a => 1 + enorm4 (p a)) (fun b => 1 + enorm4 (q b)) A := by
  have key : ∀ {α β : Type} {p : α → Dir → ℝ} {q : β → Dir → ℝ} {A : α → β → T3}, ExD p q A →
      GD (fun a => 1 + enorm4 (p a)) (fun b => 1 + enorm4 (q b)) A := by
    intro α β p q A ⟨κ, hκ, C, hC, k, h⟩ K
    obtain ⟨B, hB, h1⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hκ K
    refine ⟨k + K, C * B, mul_nonneg hC hB, fun a b => ?_⟩
    have hd := Lib.Misc.enorm4_nonneg (p a - q b)
    have h2 : (1 + enorm4 (q b)) ^ K ≤ (1 + enorm4 (p a)) ^ K * (B * Real.exp (κ * enorm4 (p a - q b))) := by
      refine (pow_le_pow_left₀ (by linarith [Lib.Misc.enorm4_nonneg (q b)]) (w_le_dd (p a) (q b)) K).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (h1 _ hd) (pow_nonneg (by linarith [Lib.Misc.enorm4_nonneg (p a)]) _)
    have e1 : Real.exp (-(κ * enorm4 (p a - q b))) * Real.exp (κ * enorm4 (p a - q b)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have a0 := Lib.Misc.enorm4_nonneg (p a)
    calc n3 (A a b) * (1 + enorm4 (q b)) ^ K ≤ (C * (1 + enorm4 (p a)) ^ k * Real.exp (-(κ * enorm4 (p a - q b)))) *
          ((1 + enorm4 (p a)) ^ K * (B * Real.exp (κ * enorm4 (p a - q b)))) :=
          mul_le_mul (h a b) h2 (pow_nonneg (by linarith [Lib.Misc.enorm4_nonneg (q b)]) _) (by positivity)
      _ = C * B * (1 + enorm4 (p a)) ^ (k + K) * (Real.exp (-(κ * enorm4 (p a - q b))) * Real.exp (κ * enorm4 (p a - q b))) := by
          rw [pow_add]; ring
      _ = _ := by rw [e1, mul_one]
  exact ⟨key h, key h.tp⟩

/-! ## Small fields of finite support -/

theorem slice_small (l : List (Link ℤ × Lie N)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 (0 : Fin l.length → ℝ), ∀ e, ‖((0 : Field ℤ (Lie N)) + ∑ i, t i • fieldsL l i) e‖ < η := by
  have hc : Continuous fun t : Fin l.length → ℝ => ∑ i, |t i| * ‖(l.get i).2‖ := by fun_prop
  have h0 : ∑ i, |(0 : Fin l.length → ℝ) i| * ‖(l.get i).2‖ = 0 := by simp
  have h1 := hc.tendsto 0
  rw [h0] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hη)] with t ht e
  refine lt_of_le_of_lt ?_ ht
  rw [zero_add, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [fieldsL, atI_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem slice_flat (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (l : List (Link ℤ × Lie N)) :
    ∀ᶠ t in 𝓝 (0 : Fin l.length → ℝ), ∀ p, absSU (hol (expField ((0 : Field ℤ (Lie N)) + ∑ i, t i • fieldsL l i)) p) ≤ δ := by
  obtain ⟨η, hη, h⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN (show 0 < δ / 4 by linarith)
  filter_upwards [slice_small l hη] with t ht p
  have := YMFlow.Lib.Resolvent.absSU_hol_le hN (expField ((0 : Field ℤ (Lie N)) + ∑ i, t i • fieldsL l i)) (fun e => (h _ (ht e)).le) p
  linarith

/-! ## Finite sums for `𝒟` -/

theorem ker_ne {U : Field ℤ (YMFlow.SU N)} {i : FLab N} {φ : GLab N} (h : i.1 ∉ YMFlow.Lib.Misc.sL φ.1) : gaugeDKer U 0 i φ = 0 := by
  rw [YMFlow.Lib.Misc.mem_Sx_iff, not_or] at h
  rw [gaugeDKer_zero, if_neg h.2, if_neg fun q => h.1 q.1, sub_zero]

theorem ddz0 (U : Field ℤ (YMFlow.SU N)) (i : FLab N) (φ : GLab N) : gaugeDDerivZ U ![] i φ = gaugeDKer U 0 i φ :=
  dirDeriv_fin0 _ _ _

/-- The links of a point. -/
def lP (φ : GLab N) : Finset (FLab N) := YMFlow.Lib.Misc.sL φ.1 ×ˢ Finset.univ

/-- The neighbours of a point. -/
def nP (φ : GLab N) : Finset (GLab N) :=
  ((YMFlow.Lib.Misc.sL φ.1).image Prod.fst ∪ (YMFlow.Lib.Misc.sL φ.1).image Link.tgt) ×ˢ Finset.univ

theorem ker_lP {U : Field ℤ (YMFlow.SU N)} {i : FLab N} {φ : GLab N} (h : i ∉ lP φ) : gaugeDKer U 0 i φ = 0 :=
  ker_ne fun q => h (Finset.mem_product.2 ⟨q, Finset.mem_univ _⟩)

theorem ker_nP {U : Field ℤ (YMFlow.SU N)} {i : FLab N} {φ τ : GLab N} (h : τ ∉ nP φ) (hi : i ∈ lP φ) : gaugeDKer U 0 i τ = 0 := by
  refine ker_ne fun q => h (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
  have hi' := (Finset.mem_product.1 hi).1
  rcases (YMFlow.Lib.Misc.mem_Sx_iff).1 q with q | q
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hi', q⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hi', q⟩)

theorem dH_lP (b : ℕ) (X : Lie N) {i : FLab N} {φ : GLab N} (h : i ∉ lP φ) : dH b X ![] i φ = 0 := by
  unfold dH
  rw [show (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) ![] i φ) = fun _ => 0 from funext fun B => by rw [ddz0, ker_lP h],
    insC_const, zero_smul]

theorem dH_nP (b : ℕ) (X : Lie N) {i : FLab N} {φ τ : GLab N} (h : τ ∉ nP φ) (hi : i ∈ lP φ) : dH b X ![] i τ = 0 := by
  unfold dH
  rw [show (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) ![] i τ) = fun _ => 0 from funext fun B => by rw [ddz0, ker_nP h hi],
    insC_const, zero_smul]

/-! ## The series of the inverse -/

section Inv

variable {b : ℕ} {δ c : ℝ} {C : ℕ → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ b) (ptTarget (N := N) (InCoarseZ b) id) δ c C ⟨fun U τ i => gaugeDKer U 0 i τ, inv⟩) (hN : 0 < N)
  (hδ : 0 < δ) (hc0 : 0 < c) (hb : 0 < b) (X : Lie N)

include hc in
/-- The identity of the inverse at a small field, with finite sums. -/
theorem inv_fin {U : Field ℤ (YMFlow.SU N)} (hU : ∀ p, absSU (hol U p) ≤ δ) {φ φ' : GLab N} (h : ¬ InCoarseZ b φ.1) (h' : ¬ InCoarseZ b φ'.1) :
    ∑ τ ∈ nP φ', (if InCoarseZ b τ.1 then 0 else inv U φ τ * ∑ i ∈ lP φ', gaugeDKer U 0 i τ * gaugeDKer U 0 i φ') = if φ = φ' then 1 else 0 := by
  have h1 := (hc U hU).1 φ φ' h h'
  have e1 : ∀ τ : GLab N, ∑' i : FLab N, gaugeDKer U 0 i τ * gaugeDKer U 0 i φ' = ∑ i ∈ lP φ', gaugeDKer U 0 i τ * gaugeDKer U 0 i φ' := fun τ =>
    tsum_eq_sum fun i hi => by rw [ker_lP hi, mul_zero]
  refine Eq.trans (Eq.symm ((tsum_eq_sum (s := nP φ') fun τ hτ => ?_).trans (Finset.sum_congr rfl fun τ _ => ?_))) (h1.trans (by congr))
  · by_cases hh : InCoarseZ b τ.1
    · exact if_neg fun q => q hh
    · refine (if_pos hh).trans ((congrArg (inv U φ τ * ·) (e1 τ)).trans ?_)
      rw [Finset.sum_eq_zero fun i hi => by rw [ker_nP hτ hi, zero_mul], mul_zero]
  · by_cases hh : InCoarseZ b τ.1
    · rw [if_pos hh]; exact if_neg fun q => q hh
    · rw [if_neg hh]; exact (if_pos hh).trans (congrArg (inv U φ τ * ·) (e1 τ))

include hc hN hδ hc0 hb in
/-- **The identity of the series.** -/
theorem iH_id [Nonempty (LieIdx N)] {φ φ' : GLab N} (h : ¬ InCoarseZ b φ.1) (h' : ¬ InCoarseZ b φ'.1) :
    ∑ τ ∈ nP φ', (if InCoarseZ b τ.1 then 0 else iH inv b X φ τ * ∑ i ∈ lP φ', dH b X ![] i τ * dH b X ![] i φ') =
      if φ = φ' then 1 else 0 := by
  set A := magTildeA1 b X with hA
  have hD : ∀ i τ, IC (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) ![] i τ) A := fun i τ => ic_D _ _ _ _
  have hI : ∀ τ, IC (fI inv φ τ) A := fun τ => ic_inv hc hN hδ hc0 hb X φ τ
  have h1 := fun τ : GLab N => IC.sum (lP φ') (F := fun i B => gaugeDDerivZ (expField B) ![] i τ * gaugeDDerivZ (expField B) ![] i φ')
    fun i _ => (hD i τ).mul (hD i φ')
  have h2 : ∀ τ : GLab N, IC (fun B => if InCoarseZ b τ.1 then 0 else fI inv φ τ B *
        ∑ i ∈ lP φ', gaugeDDerivZ (expField B) ![] i τ * gaugeDDerivZ (expField B) ![] i φ') A ∧
      insC (fun B => if InCoarseZ b τ.1 then 0 else fI inv φ τ B *
        ∑ i ∈ lP φ', gaugeDDerivZ (expField B) ![] i τ * gaugeDDerivZ (expField B) ![] i φ') A =
        if InCoarseZ b τ.1 then 0 else iH inv b X φ τ * ∑ i ∈ lP φ', dH b X ![] i τ * dH b X ![] i φ' := fun τ => by
    by_cases hτ : InCoarseZ b τ.1
    · simp only [if_pos hτ]
      exact ⟨IC.const 0 A, by rw [insC_const, zero_smul]⟩
    · simp only [if_neg hτ]
      refine ⟨(hI τ).mul (h1 τ).1, ?_⟩
      rw [(hI τ).ins_mul (h1 τ).1, (h1 τ).2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      exact (hD i τ).ins_mul (hD i φ')
  have h3 := IC.sum (nP φ') fun τ _ => (h2 τ).1
  rw [Finset.sum_congr rfl fun τ _ => ((h2 τ).2).symm, ← h3.2]
  have h4 : EvS (fun B : Field ℤ (Lie N) => ∑ τ ∈ nP φ', if InCoarseZ b τ.1 then 0 else fI inv φ τ B *
      ∑ i ∈ lP φ', gaugeDDerivZ (expField B) ![] i τ * gaugeDDerivZ (expField B) ![] i φ') fun _ => if φ = φ' then 1 else 0 := fun l => by
    filter_upwards [slice_flat hN hδ l] with t ht
    have := inv_fin hc ht h h'
    simp only [← ddz0] at this
    exact this
  rw [h4.ins, insC_const]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- The series of the inverse on the internal functions. -/
def sHk (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (b : ℕ) (X : Lie N) (φ τ : GLab N) : T3 :=
  if InCoarseZ b φ.1 ∨ InCoarseZ b τ.1 then 0 else iH inv b X φ τ

include hc hN hδ hc0 hb in
theorem ll_sH [Nonempty (LieIdx N)] : LL (wS ptSites) (wS ptSites) (sHk inv b X) :=
  ((exd_inv hc hN hδ hc0 hb X).of_le fun φ τ => by
    unfold sHk
    split_ifs
    · rw [n3_zero]; exact n3_nonneg _
    · exact le_rfl).ll

/-- The series of the inverse as a local matrix. -/
def sHm [Nonempty (LieIdx N)] : Gw N ⟶ Gw N := ⟨sHk inv b X, ll_sH hc hN hδ hc0 hb X⟩

theorem sHm_J [Nonempty (LieIdx N)] : sHm hc hN hδ hc0 hb X ≫ mJ N b = sHm hc hN hδ hc0 hb X := hom_ext (funext fun φ => funext fun τ => by
  unfold mJ
  rw [comp_pr]
  by_cases h : InCoarseZ b τ.1
  · rw [if_neg (not_not.2 h)]
    exact (if_pos (Or.inr h) : sHk inv b X φ τ = 0).symm
  · rw [if_pos h])

theorem sHm_inv [Nonempty (LieIdx N)] (H : HaarChart N) :
    sHm hc hN hδ hc0 hb X ≫ tr' (dHm b hb X) ≫ dHm b hb X = mJ N b := hom_ext (funext fun φ => funext fun φ' => by
  have e0 : (sHm hc hN hδ hc0 hb X ≫ tr' (dHm b hb X) ≫ dHm b hb X).m φ φ' =
    ∑' τ : GLab N, sHk inv b X φ τ * ∑' i : FLab N, (dHm b hb X).m i τ * (dHm b hb X).m i φ' := rfl
  rw [e0, mJ, pr_m]
  simp only [dHm_eq b hb X H]
  by_cases h' : InCoarseZ b φ'.1
  · simp only [if_pos h', mul_zero, tsum_zero]
    rw [if_neg]
    rintro ⟨rfl, h⟩
    exact h h'
  simp only [if_neg h']
  by_cases h : InCoarseZ b φ.1
  · rw [if_neg fun q => q.2 h]
    refine (tsum_congr fun τ => ?_).trans tsum_zero
    rw [sHk, if_pos (.inl h), zero_mul]
  have e1 : ∀ τ : GLab N, ∑' i, (if InCoarseZ b τ.1 then 0 else dH b X ![] i τ) * dH b X ![] i φ' =
      ∑ i ∈ lP φ', (if InCoarseZ b τ.1 then 0 else dH b X ![] i τ) * dH b X ![] i φ' := fun τ =>
    tsum_eq_sum fun i hi => by rw [dH_lP b X hi, mul_zero]
  simp only [e1]
  rw [tsum_eq_sum (s := nP φ') fun τ hτ => by
    rw [Finset.sum_eq_zero fun i hi => by rw [dH_nP b X hτ hi, ite_self, zero_mul], mul_zero]]
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) ((iH_id hc hN hδ hc0 hb X h h').trans ?_)
  · by_cases hτ : InCoarseZ b τ.1
    · rw [sHk, if_pos (.inr hτ), zero_mul, if_pos hτ]
    · rw [sHk, if_neg (not_or.2 ⟨h, hτ⟩)]
      simp only [if_neg hτ]
  · by_cases q : φ = φ'
    · exact (if_pos q).trans (if_pos ⟨q, h⟩).symm
    · exact (if_neg q).trans (if_neg fun z => q z.1).symm)

variable [Nontrivial (CV N)]

theorem lap_H (H : HaarChart N) : LapInv (dHm b hb X) (mJ N b) (tr' (mPt b hb X) ≫ mS hb X ≫ mPt b hb X) := by
  have _ := H
  exact LapInv.rot (lapInv_D hb X) (mRt_r b hb X) (mPt_r b hb X) (mPt_l b hb X) (mJ_mPt b hb X)

/-- **The series of the inverse is the rotated Laplace inverse.** -/
theorem sHm_eq [Nonempty (LieIdx N)] (H : HaarChart N) : sHm hc hN hδ hc0 hb X = tr' (mPt b hb X) ≫ mS hb X ≫ mPt b hb X :=
  LapInv.uniq (lap_H hb X H) (sHm_J hc hN hδ hc0 hb X) (sHm_inv hc hN hδ hc0 hb X H)

end Inv

end YMFlow.M3.Proofs.Graphs
