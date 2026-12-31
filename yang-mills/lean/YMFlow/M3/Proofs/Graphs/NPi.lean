module

public import YMFlow.M3.Proofs.Graphs.TInv
public import YMFlow.M3.Proofs.Graphs.Pair
public import YMFlow.M3.Proofs.Graphs.GraphT

/-!
# x.graphs, stage 6l: `𝒩` and `Π` of the orthogonal gauge condition at `Ũ^{(t)}`

The series by insertion of `𝒩_U = (𝒟*𝒟)⁻¹𝒟*` and of `Π_U = 1 - 𝒟𝒩_U` are the matrices `𝒩` and `Π` of the fine lattice in the rotated
coordinates (`ins_nz`, `ins_pz`): for one pair of labels both are finite sums of products of entries of `𝒟` and of the inverse.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory Filter
open scoped Classical Topology

variable {N : ℕ}

theorem IC.sub {F G : Field ℤ (Lie N) → ℝ} {A : Field ℤ (Lie N)} (hF : IC F A) (hG : IC G A) :
    IC (fun B => F B - G B) A ∧ insC (fun B => F B - G B) A = insC F A - insC G A := by
  have h1 := (IC.const (-1) A).mul hG
  have e : (fun B => F B - G B) = fun B => F B + (-1) * G B := funext fun B => by ring
  refine ⟨e ▸ hF.add h1, ?_⟩
  rw [e, hF.ins_add h1, (IC.const (-1) A).ins_mul hG, insC_const, smul_one_mul_T3]
  refine T3.ext fun n => ?_
  simp [sub_eq_add_neg]

/-- The kernels of the orthogonal gauge condition. -/
def gk (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) : GaugeKernels ℤ N (GLab N) := ⟨fun U τ i => gaugeDKer U 0 i τ, inv⟩

/-- The target of the orthogonal gauge condition. -/
def tgo (N b : ℕ) : GaugeTarget ℤ N (GLab N) := ptTarget (InCoarseZ b) id

/-- The ends of a link. -/
def eP (i : FLab N) : Finset (GLab N) := {i.1.1, i.1.tgt} ×ˢ Finset.univ

theorem ker_eP {U : Field ℤ (YMFlow.SU N)} {i : FLab N} {φ : GLab N} (h : φ ∉ eP i) : gaugeDKer U 0 i φ = 0 :=
  ker_ne fun q => h (Finset.mem_product.2 ⟨by
    rcases (YMFlow.Lib.Misc.mem_Sx_iff).1 q with q | q
    · exact Finset.mem_insert.2 (.inl q.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 q.symm), Finset.mem_univ _⟩)

theorem dH_eP (b : ℕ) (X : Lie N) {i : FLab N} {φ : GLab N} (h : φ ∉ eP i) : dH b X ![] i φ = 0 := by
  unfold dH
  rw [show (fun B : Field ℤ (Lie N) => gaugeDDerivZ (expField B) ![] i φ) = fun _ => 0 from funext fun B => by rw [ddz0, ker_eP h],
    insC_const, zero_smul]

theorem nz_fin (b : ℕ) (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (U : Field ℤ (YMFlow.SU N)) (φ : GLab N) (i : FLab N) :
    gaugeNZ (tgo N b) (gk inv) b U φ i =
      if InCoarseZ b φ.1 then 0 else ∑ τ ∈ eP i, if InCoarseZ b τ.1 then 0 else inv U φ τ * gaugeDKer U 0 i τ := by
  unfold gaugeNZ
  by_cases h : InCoarseZ b φ.1
  · rw [if_pos h, if_pos h]
  rw [if_neg h, if_neg h]
  refine (tsum_eq_sum (s := eP i) fun τ hτ => ?_).trans (Finset.sum_congr rfl fun τ _ => ?_)
  · by_cases hh : InCoarseZ b τ.1
    · exact if_neg fun q => q hh
    · refine (if_pos hh).trans ?_
      show inv U φ τ * gaugeDKer U 0 i τ = 0
      rw [ker_eP hτ, mul_zero]
  · by_cases hh : InCoarseZ b τ.1
    · rw [if_pos hh]; exact if_neg fun q => q hh
    · rw [if_neg hh]; exact if_pos hh

theorem pz_fin (b : ℕ) (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (U : Field ℤ (YMFlow.SU N)) (i j : FLab N) :
    gaugeProjZ (tgo N b) (gk inv) b U i j = (if i = j then 1 else 0) -
      ∑ φ ∈ eP i, if InCoarseZ b φ.1 then 0 else gaugeDKer U 0 i φ * gaugeNZ (tgo N b) (gk inv) b U φ j := by
  unfold gaugeProjZ
  refine congrArg₂ _ (by congr) ((tsum_eq_sum (s := eP i) fun φ hφ => ?_).trans (Finset.sum_congr rfl fun φ _ => by congr))
  rw [ker_eP hφ, zero_mul, ite_self]

section Ser

variable {b : ℕ} {δ c : ℝ} {C : ℕ → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ b) (tgo N b) δ c C (gk inv)) (hN : 0 < N)
  (hδ : 0 < δ) (hc0 : 0 < c) (hb : 0 < b) (X : Lie N) [Nonempty (LieIdx N)]

/-- The matrix of the series of `𝒩`. -/
def nH : Gw N ⟶ Fw N := sHm hc hN hδ hc0 hb X ≫ tr' (dHm b hb X)

theorem nH_m (H : HaarChart N) (φ : GLab N) (i : FLab N) : (nH hc hN hδ hc0 hb X).m φ i =
    if InCoarseZ b φ.1 then 0 else ∑ τ ∈ eP i, if InCoarseZ b τ.1 then 0 else iH inv b X φ τ * dH b X ![] i τ := by
  have e0 : (nH hc hN hδ hc0 hb X).m φ i = ∑' τ : GLab N, sHk inv b X φ τ * (dHm b hb X).m i τ := rfl
  rw [e0]
  simp only [dHm_eq b hb X H]
  by_cases h : InCoarseZ b φ.1
  · rw [if_pos h]
    exact (tsum_congr fun τ => by rw [sHk, if_pos (.inl h), zero_mul]).trans tsum_zero
  rw [if_neg h, tsum_eq_sum (s := eP i) fun τ hτ => by rw [dH_eP b X hτ, ite_self, mul_zero]]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hh : InCoarseZ b τ.1
  · rw [if_pos hh, if_pos hh, mul_zero]
  · rw [if_neg hh, if_neg hh, sHk, if_neg (not_or.2 ⟨h, hh⟩)]

/-- **The series of `𝒩`.** -/
theorem ins_nz (H : HaarChart N) (φ : GLab N) (i : FLab N) :
    IC (fun B => gaugeNZ (tgo N b) (gk inv) b (expField B) φ i) (magTildeA1 b X) ∧
      insC (fun B => gaugeNZ (tgo N b) (gk inv) b (expField B) φ i) (magTildeA1 b X) = (nH hc hN hδ hc0 hb X).m φ i := by
  rw [nH_m hc hN hδ hc0 hb X H]
  simp only [nz_fin]
  by_cases h : InCoarseZ b φ.1
  · simp only [if_pos h]
    exact ⟨IC.const 0 _, by rw [insC_const, zero_smul]⟩
  simp only [if_neg h]
  have h1 : ∀ τ : GLab N, IC (fun B => if InCoarseZ b τ.1 then 0 else inv (expField B) φ τ * gaugeDKer (expField B) 0 i τ) (magTildeA1 b X) ∧
      insC (fun B => if InCoarseZ b τ.1 then 0 else inv (expField B) φ τ * gaugeDKer (expField B) 0 i τ) (magTildeA1 b X) =
        if InCoarseZ b τ.1 then 0 else iH inv b X φ τ * dH b X ![] i τ := fun τ => by
    by_cases hh : InCoarseZ b τ.1
    · simp only [if_pos hh]
      exact ⟨IC.const 0 _, by rw [insC_const, zero_smul]⟩
    · simp only [if_neg hh, ← ddz0]
      have a1 : IC (fI inv φ τ) (magTildeA1 b X) := ic_inv hc hN hδ hc0 hb X φ τ
      exact ⟨a1.mul (ic_D _ _ _ _), a1.ins_mul (ic_D _ _ _ _)⟩
  have h2 := IC.sum (eP i) fun τ _ => (h1 τ).1
  exact ⟨h2.1, h2.2.trans (Finset.sum_congr rfl fun τ _ => (h1 τ).2)⟩

/-- The matrix of the series of `Π`. -/
def pH : Fw N ⟶ Fw N := 𝟙 (Fw N) - dHm b hb X ≫ nH hc hN hδ hc0 hb X

/-- **The series of `Π`.** -/
theorem ins_pz (H : HaarChart N) (i j : FLab N) :
    IC (fun B => gaugeProjZ (tgo N b) (gk inv) b (expField B) i j) (magTildeA1 b X) ∧
      insC (fun B => gaugeProjZ (tgo N b) (gk inv) b (expField B) i j) (magTildeA1 b X) = (pH hc hN hδ hc0 hb X).m i j := by
  simp only [pz_fin]
  have h1 : ∀ φ : GLab N, IC (fun B => if InCoarseZ b φ.1 then 0 else gaugeDKer (expField B) 0 i φ *
        gaugeNZ (tgo N b) (gk inv) b (expField B) φ j) (magTildeA1 b X) ∧
      insC (fun B => if InCoarseZ b φ.1 then 0 else gaugeDKer (expField B) 0 i φ *
        gaugeNZ (tgo N b) (gk inv) b (expField B) φ j) (magTildeA1 b X) = (dHm b hb X).m i φ * (nH hc hN hδ hc0 hb X).m φ j := fun φ => by
    rw [dHm_eq b hb X H]
    by_cases hh : InCoarseZ b φ.1
    · simp only [if_pos hh]
      exact ⟨IC.const 0 _, by rw [insC_const, zero_smul, zero_mul]⟩
    · simp only [if_neg hh, ← ddz0]
      have a1 := ins_nz hc hN hδ hc0 hb X H φ j
      refine ⟨(ic_D _ _ _ _).mul a1.1, ?_⟩
      rw [← a1.2]
      exact (ic_D _ _ _ _).ins_mul a1.1
  have h2 := IC.sum (eP i) fun φ _ => (h1 φ).1
  have h3 := (IC.const (if i = j then 1 else 0) (magTildeA1 b X)).sub h2.1
  refine ⟨h3.1, h3.2.trans ?_⟩
  have e0 : (pH hc hN hδ hc0 hb X).m i j = (if i = j then 1 else 0) -
      ∑' φ : GLab N, (dHm b hb X).m i φ * (nH hc hN hδ hc0 hb X).m φ j := by
    unfold pH; rw [sub_m]; exact congrArg₂ _ ((congrFun (congrFun (id_m (Fw N)) i) j).trans (by unfold I3; congr)) rfl
  rw [e0, h2.2, insC_const, tsum_eq_sum (s := eP i) fun φ hφ => by rw [dHm_eq b hb X H, dH_eP b X hφ, ite_self, zero_mul]]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun φ _ => (h1 φ).2)
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

end Ser

/-! ## The rotation -/

section Rotn

variable {ε : ℝ} (K : Construction N ε) {δ c : ℝ} {C : ℕ → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ K.b) (tgo N K.b) δ c C (gk inv)) (hN : 0 < N)
  (hδ : 0 < δ) (hc0 : 0 < c) (X : Lie N) [Nonempty (LieIdx N)] [Nontrivial (CV N)] (H : HaarChart N)

include H in
theorem nH_eq : nH hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X =
    tr' (mPt K.b (YMFlow.Lib.Misc.K_b_pos K) X) ≫ mN K X ≫ mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X := by
  have h1 := sHm_eq hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X H
  unfold nH
  rw [h1]
  unfold dHm mN
  simp only [tr'_comp, tr'_tr', Category.assoc]
  rw [asc2 (mPt_r K.b (YMFlow.Lib.Misc.K_b_pos K) X), Category.id_comp]

include H in
theorem pH_eq : pH hc hN hδ hc0 (YMFlow.Lib.Misc.K_b_pos K) X =
    tr' (mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X) ≫ mP K X ≫ mRt K.b (YMFlow.Lib.Misc.K_b_pos K) X := by
  unfold pH
  rw [nH_eq K hc hN hδ hc0 X H]
  unfold dHm mN mP
  simp only [Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp]
  rw [asc2 (mPt_r K.b (YMFlow.Lib.Misc.K_b_pos K) X), Category.id_comp, mRt_l]

end Rotn

end YMFlow.M3.Proofs.Graphs
