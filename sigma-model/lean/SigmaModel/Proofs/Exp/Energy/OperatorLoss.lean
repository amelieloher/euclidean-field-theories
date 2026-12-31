module

public import SigmaModel.Proofs.Exp.Energy.FullFields
public import SigmaModel.Proofs.Exp.Energy.ResidualAlgebra

/-! Error bounds for replacing full operators by cuts (EnergyLowerAt, L1262–L1266). -/

public section

namespace SigmaModel.EnergyLowerAt

variable {I J H : Type}

/-- Absolute bounds of a kernel and a cut of it, in both directions. -/
structure ApproxKernel (K L : I → J → ℝ) (D τ : ℝ) : Prop where
  fullRow : RowAbs K D
  cutRow : RowAbs L D
  tailRow : RowAbs (fun i j => K i j - L i j) (D * τ)
  fullCol : RowAbs (kerT K) D
  cutCol : RowAbs (kerT L) D
  tailCol : RowAbs (fun j i => K i j - L i j) (D * τ)

theorem rowAbs_mono {K : I → J → ℝ} {r r' : ℝ} (h : RowAbs K r) (hr : r ≤ r') :
    RowAbs K r' := fun i => ⟨(h i).1, (h i).2.trans hr⟩

theorem ApproxKernel.absBound {K L : I → J → ℝ} {D τ : ℝ}
    (h : ApproxKernel K L D τ) (hD : 0 ≤ D) : ObsFold.AbsBound K := by
  refine ⟨D, D, hD, hD, ?_, ?_⟩
  · simpa only [RowAbs, zero_mul, Real.exp_zero, one_mul] using h.fullRow
  · simpa only [RowAbs, zero_mul, Real.exp_zero, one_mul, kerT] using h.fullCol

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem cut_action_error {K L : I → J → ℝ} {D τ b : ℝ}
    (h : ApproxKernel K L D τ) (hb : 0 ≤ b) (v : J → V) (hv : ∀ j, ‖v j‖ ≤ b) (i : I) :
    ‖act K v i - act L v i‖ ≤ D * τ * b := by
  rw [← act_kernel_sub h.fullRow h.cutRow hv]
  exact act_bound h.tailRow hb hv i

theorem cut_gram_error {K L : I → J → ℝ} {D τ b : ℝ}
    (h : ApproxKernel K L D τ) (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hb : 0 ≤ b)
    (v : J → V) (hv : ∀ j, ‖v j‖ ≤ b) (j : J) :
    ‖act (kerT K) (act K v) j - act (kerT L) (act L v) j‖ ≤ 2 * D ^ 2 * τ * b := by
  have hh : RowAbs (fun j i => kerT K j i - kerT L j i) (D * τ) := h.tailCol
  have hle := act_diff_bound h.fullCol h.cutCol hh (mul_nonneg hD hb)
    (mul_nonneg (mul_nonneg hD hτ) hb)
    (act_bound h.fullRow hb hv) (act_bound h.cutRow hb hv)
    (cut_action_error h hb v hv) j
  exact hle.trans (by ring_nf; rfl)

theorem cut_isometry_error {M M' : I → J → ℝ} {N N' : H → J → ℝ} {D τ b : ℝ}
    (hM : ApproxKernel M M' D τ) (hN : ApproxKernel N N' D τ)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hb : 0 ≤ b)
    (hex : ∀ i j, kerMul (kerT M) M i j + kerMul (kerT N) N i j = kerOne i j)
    (v : J → V) (hv : ∀ j, ‖v j‖ ≤ b) (j : J) :
    ‖v j - act (kerT M') (act M' v) j - act (kerT N') (act N' v) j‖ ≤
      4 * D ^ 2 * τ * b := by
  have he := exact_isometry_action_two (hM.absBound hD) (hN.absBound hD) hex v hb hv j
  rw [← he]
  have hh : act (kerT M) (act M v) j + act (kerT N) (act N v) j -
      act (kerT M') (act M' v) j - act (kerT N') (act N' v) j =
      (act (kerT M) (act M v) j - act (kerT M') (act M' v) j) +
      (act (kerT N) (act N v) j - act (kerT N') (act N' v) j) := by abel
  rw [hh]
  exact (norm_add_le _ _).trans
    ((add_le_add (cut_gram_error hM hD hτ hb v hv j) (cut_gram_error hN hD hτ hb v hv j)).trans
      (by ring_nf; rfl))

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem fullRows_cut_error (T : Periods G) (q : Config G n) (c₀ : ℝ)
    {K L : EdgeOf G → EdgeOf G → ℝ} {D τ : ℝ} (h : ApproxKernel K L D τ)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) (r : RowOf G) :
    ‖fullRows T K c₀ q r - fullRows T L c₀ q r‖ ≤ 2 * D * τ := by
  by_cases hr : r.1 = 0
  · simp only [fullRows, hr, ite_true, sub_self, norm_zero]
    positivity
  · simp only [fullRows, hr, ite_false]
    exact (cut_action_error h (by norm_num) (T.diff q) (chord_le_two T q) r.2).trans
      (by ring_nf; rfl)

theorem rowAbs_of_col_weighted {K : I → J → ℝ} {d : I → J → ℝ} {a r c : ℝ}
    (h : KernelLe d a K r c) (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) :
    RowAbs (kerT K) c :=
  rowAbs_of_weighted (d := fun j i => d i j) (r := c) (c := r)
    ⟨h.2, h.1⟩ ha (fun j i => hd i j)

theorem approx_of_cut {K L : I → J → ℝ} {d d' : I → J → ℝ} {a r c a' r' c' s D τ : ℝ}
    (h : KernelLe d a K r c) (hcut : CutBounds d' K L a' r' c' s)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hd : ∀ i j, 0 ≤ d i j) (hd' : ∀ i j, 0 ≤ d' i j)
    (hD : 0 ≤ D) (hr : r ≤ D) (hc : c ≤ D) (hr' : r' ≤ D) (hc' : c' ≤ D)
    (ht : Real.exp (-a' * s) ≤ τ) :
    ApproxKernel K L D τ := by
  refine ⟨rowAbs_mono (rowAbs_of_weighted h ha hd) hr,
    rowAbs_mono (rowAbs_of_weighted hcut.kept ha' hd') hr', ?_,
    rowAbs_mono (rowAbs_of_col_weighted h ha hd) hc,
    rowAbs_mono (rowAbs_of_col_weighted hcut.kept ha' hd') hc', ?_⟩
  · apply rowAbs_mono (rowAbs_of_weighted hcut.tail le_rfl (fun _ _ => le_rfl))
    exact (mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left ht hD])
  · apply rowAbs_mono (rowAbs_of_col_weighted hcut.tail le_rfl (fun _ _ => le_rfl))
    exact (mul_le_mul_of_nonneg_left hc' (Real.exp_pos _).le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left ht hD])

private theorem rowAbs_sum_middle {K : I ⊕ H → J → ℝ} {D : ℝ}
    (h₁ : RowAbs (fun i j => K (.inl i) j) D)
    (h₂ : RowAbs (fun h j => K (.inr h) j) D) : RowAbs K D := by
  intro i
  cases i with
  | inl i => exact h₁ i
  | inr h => exact h₂ h

private theorem rowAbs_sum_middle_col {K : I ⊕ H → J → ℝ} {D : ℝ}
    (h₁ : RowAbs (fun j i => K (.inl i) j) D)
    (h₂ : RowAbs (fun j h => K (.inr h) j) D) : RowAbs (kerT K) (2 * D) := by
  intro j
  have hf : Summable (fun i : I => ‖K (.inl i) j‖) := (h₁ j).1
  have hg : Summable (fun h : H => ‖K (.inr h) j‖) := (h₂ j).1
  let f : I ⊕ H → ℝ := fun i => ‖K i j‖
  have hf' : Summable (f ∘ Sum.inl) := hf
  have hg' : Summable (f ∘ Sum.inr) := hg
  change Summable f ∧ (∑' i, f i) ≤ 2 * D
  refine ⟨hf'.sum f hg', ?_⟩
  rw [hf'.tsum_sum hg']
  exact (add_le_add (h₁ j).2 (h₂ j).2).trans (by ring_nf; rfl)

theorem approx_sum_middle {K L : I ⊕ H → J → ℝ} {D τ : ℝ}
    (h₁ : ApproxKernel (fun i j => K (.inl i) j) (fun i j => L (.inl i) j) D τ)
    (h₂ : ApproxKernel (fun h j => K (.inr h) j) (fun h j => L (.inr h) j) D τ)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) : ApproxKernel K L (2 * D) τ := by
  refine ⟨rowAbs_mono (rowAbs_sum_middle h₁.fullRow h₂.fullRow) (by linarith),
    rowAbs_mono (rowAbs_sum_middle h₁.cutRow h₂.cutRow) (by linarith),
    rowAbs_mono (rowAbs_sum_middle (K := fun i j => K i j - L i j) h₁.tailRow h₂.tailRow)
      (by nlinarith only [mul_nonneg hD hτ]), ?_, ?_, ?_⟩
  · exact rowAbs_sum_middle_col h₁.fullCol h₂.fullCol
  · exact rowAbs_sum_middle_col h₁.cutCol h₂.cutCol
  · have h := rowAbs_sum_middle_col (K := fun i j => K i j - L i j) h₁.tailCol h₂.tailCol
    rw [show 2 * D * τ = 2 * (D * τ) by ring]
    exact h

theorem approx_mono {K L : I → J → ℝ} {D D' τ : ℝ} (h : ApproxKernel K L D τ)
    (hD : D ≤ D') (hτ : 0 ≤ τ) : ApproxKernel K L D' τ :=
  ⟨rowAbs_mono h.fullRow hD, rowAbs_mono h.cutRow hD,
    rowAbs_mono h.tailRow (mul_le_mul_of_nonneg_right hD hτ),
    rowAbs_mono h.fullCol hD, rowAbs_mono h.cutCol hD,
    rowAbs_mono h.tailCol (mul_le_mul_of_nonneg_right hD hτ)⟩

variable {G' : Type} [AddCommGroup G']

theorem cut_adjoint_error (T : Periods G) (T' : Periods G') (O P : StepOps G G')
    (c₀ : ℝ) (q : Config G n) (V : Config G' n) (mhat : G' → Amb n)
    {D τ : ℝ} (hD : 1 ≤ D) (hτ : 0 ≤ τ) (hc₀ : c₀ ≤ 1)
    (hex : O.IsExact T.step T'.step c₀)
    (hroot : ApproxKernel O.root P.root D τ) (hroot' : ApproxKernel O.root' P.root' D τ)
    (hM₁ : ApproxKernel (fun ρ r => O.isoM (.inl ρ) r) (fun ρ r => P.isoM (.inl ρ) r) D τ)
    (hM₂ : ApproxKernel (fun Y r => O.isoM (.inr Y) r) (fun Y r => P.isoM (.inr Y) r) D τ)
    (hQ : ObsFold.AbsBound O.avg) (hmean : ∀ Y, ‖act O.avg (fun x => (q x : Amb n)) Y‖ ≤ 1)
    (hmhat : ∀ Y, ‖mhat Y‖ ≤ 1) (r : RowOf G') :
    ‖act (fun r ρ => P.isoM (.inl ρ) r) (fullRows T P.root c₀ q) r +
      act (fun r Y => P.isoM (.inr Y) r) (fun Y => (V Y : Amb n) - mhat Y) r -
      fullRows T' P.root' c₀ V r -
      act (fun r Y => P.isoM (.inr Y) r)
        (fun Y => act O.avg (fun x => (q x : Amb n)) Y - mhat Y) r‖ ≤ 8 * D ^ 2 * τ := by
  have hD₀ : 0 ≤ D := by linarith
  have h₁ := act_diff_bound hM₁.fullCol hM₁.cutCol hM₁.tailCol
    (by positivity : 0 ≤ 2 * D) (by positivity : 0 ≤ 2 * D * τ)
    (fullRows_bound T O.root c₀ hD hc₀ hroot.fullRow q)
    (fullRows_bound T P.root c₀ hD hc₀ hroot.cutRow q)
    (fullRows_cut_error T q c₀ hroot hD₀ hτ) r
  let mean := act O.avg (fun x => (q x : Amb n))
  let v : G' → Amb n := fun Y => (V Y : Amb n) - mean Y
  let w : G' → Amb n := fun Y => mean Y - mhat Y
  have hv (Y : G') : ‖v Y‖ ≤ 2 := (norm_sub_le _ _).trans (by
    dsimp [v, mean]
    have h := hmean Y
    have hv : ‖(V Y : Amb n)‖ = 1 := by simp
    linarith)
  have hw (Y : G') : ‖w Y‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by dsimp [w, mean]; linarith [hmean Y, hmhat Y])
  have h₂ := act_diff_bound hM₂.fullCol hM₂.cutCol hM₂.tailCol
    (by norm_num : (0 : ℝ) ≤ 2) (le_refl 0) hv hv
    (fun Y => by rw [sub_self, norm_zero]) r
  have h₃ := fullRows_cut_error T' V c₀ hroot' hD₀ hτ r
  have hident := full_adjoint_identity T T' O c₀ q V hex
    (hroot.absBound hD₀) (hroot'.absBound hD₀)
    (hM₁.absBound hD₀) (hM₂.absBound hD₀) hQ r
  have he (Y : G') : (V Y : Amb n) - mhat Y = v Y + w Y := by dsimp [v, w]; abel
  simp only [he]
  have hadd := act_field_add hM₂.cutCol hv hw r
  unfold kerT at h₁ h₂ hadd
  rw [hadd]
  have heq :
      act (fun r ρ => P.isoM (Sum.inl ρ) r) (fullRows T P.root c₀ q) r +
        (act (fun r Y => P.isoM (Sum.inr Y) r) v r +
          act (fun r Y => P.isoM (Sum.inr Y) r) w r) -
        fullRows T' P.root' c₀ V r -
        act (fun r Y => P.isoM (Sum.inr Y) r) w r =
      -((act (fun r ρ => O.isoM (Sum.inl ρ) r) (fullRows T O.root c₀ q) r -
          act (fun r ρ => P.isoM (Sum.inl ρ) r) (fullRows T P.root c₀ q) r) +
        (act (fun r Y => O.isoM (Sum.inr Y) r) v r -
          act (fun r Y => P.isoM (Sum.inr Y) r) v r)) +
        (fullRows T' O.root' c₀ V r - fullRows T' P.root' c₀ V r) := by
    change act (fun r ρ => O.isoM (Sum.inl ρ) r) (fullRows T O.root c₀ q) r +
      act (fun r Y => O.isoM (Sum.inr Y) r) v r = fullRows T' O.root' c₀ V r at hident
    rw [← hident]
    abel
  change ‖_ - fullRows T' P.root' c₀ V r -
    act (fun r Y => P.isoM (.inr Y) r) w r‖ ≤ _
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  nlinarith only [mul_nonneg hτ (mul_nonneg hD₀ (show 0 ≤ D - 1 by linarith))]

theorem cutBounds_mono {K L : I → J → ℝ} {d : I → J → ℝ} {a r c r' c' s : ℝ}
    (h : CutBounds d K L a r c s) (hr : r ≤ r') (hc : c ≤ c') :
    CutBounds d K L a r' c' s := by
  constructor
  · exact ⟨fun i => ⟨(h.kept.1 i).1, (h.kept.1 i).2.trans hr⟩,
      fun j => ⟨(h.kept.2 j).1, (h.kept.2 j).2.trans hc⟩⟩
  · exact ⟨fun i => ⟨(h.tail.1 i).1, (h.tail.1 i).2.trans
      (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)⟩,
      fun j => ⟨(h.tail.2 j).1, (h.tail.2 j).2.trans
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)⟩⟩
  · exact h.range

end SigmaModel.EnergyLowerAt

