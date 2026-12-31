module

public import SigmaModel.Proofs.Step.FormalBounds.UniformLocality

/-!
# Uniform kernels and combined row types (L1904–L1933, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {p : BoundParams}

abbrev fineSite (d : BoundData p) : d.X → d.X := id

abbrev coarseBase (d : BoundData p) : d.X' → d.X :=
  d.I.fine.blockBase d.I.grid d.I.coarse

abbrev fineRowBase (d : BoundData p) : RowOf d.X → d.X := rowSite

abbrev coarseRowBase (d : BoundData p) : RowOf d.X' → d.X :=
  coarseBase d ∘ rowSite

abbrev fullRowBase (d : BoundData p) : RowOf d.X ⊕ d.X' → d.X :=
  Sum.elim rowSite (coarseBase d)

abbrev normalRowBase (d : BoundData p) : RowOf d.X' ⊕ d.X' → d.X :=
  fun h => coarseBase d (Sum.elim rowSite id h)

theorem uniform_cov (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) fineSite fineSite (fun d => d.I.ops.cov) :=
  ⟨p.B, p.B, p.c, hB, hB, hc, fun d => d.small.cov⟩

theorem uniform_avg (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) coarseBase fineSite (fun d => d.I.ops.avg) :=
  ⟨p.B, p.B, p.c, hB, hB, hc, fun d => d.small.avg⟩

theorem uniform_isoM (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) fullRowBase coarseRowBase (fun d => d.I.ops.isoM) :=
  ⟨p.B, p.B, p.c, hB, hB, hc, fun d => d.small.isoM⟩

theorem uniform_isoN (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) normalRowBase coarseRowBase (fun d => d.I.ops.isoN) := by
  have hl' : 0 < (p.l : ℝ) := by exact_mod_cast hl
  have hr := div_pos hc hl'
  refine ⟨p.B, p.B, p.c / p.l, hB, hB, hr, fun d => ?_⟩
  have hrc : p.c / p.l * (d.I.grid.side : ℝ) ≤ p.c := by
    rw [d.side_eq, div_mul_cancel₀ _ hl'.ne']
  have h := coarse_kernel_bound d.I d.lawful d.coarse (Sum.elim rowSite id) rowSite
    hr.le hrc d.small.isoN
  simpa only [normalRowBase, coarseRowBase, coarseBase, Function.comp_apply] using h

theorem uniform_rows (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) fineRowBase fineSite (fun d => d.I.rows) := by
  refine ⟨(√p.c₀ + p.B) * (2 * Real.exp p.c), (√p.c₀ + p.B) * (4 * Real.exp p.c),
    p.c, by positivity, by positivity, hc, ?_⟩
  intro d
  simpa only [fineRowBase, fineSite, id_eq, FormalInput.rows, d.c₀_eq] using
    rowKernel_full_bound d.I.fine (c₀ := d.I.c₀) hc.le hB d.small.root

theorem uniform_rows' (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) coarseRowBase coarseBase (fun d => d.I.rows') := by
  have hl' : 0 < (p.l : ℝ) := by exact_mod_cast hl
  have hr := div_pos hc hl'
  refine ⟨(√p.c₀ + p.B) * (2 * Real.exp p.c), (√p.c₀ + p.B) * (4 * Real.exp p.c),
    p.c / p.l, by positivity, by positivity, hr, ?_⟩
  intro d
  have hrc : p.c / p.l * (d.I.grid.side : ℝ) ≤ p.c := by
    rw [d.side_eq, div_mul_cancel₀ _ hl'.ne']
  have h := coarse_kernel_bound d.I d.lawful d.coarse rowSite id hr.le hrc
    (rowKernel_full_bound d.I.coarse (c₀ := d.I.c₀) hc.le hB d.small.root')
  simpa only [coarseRowBase, coarseBase, Function.comp_apply, FormalInput.rows', d.c₀_eq,
    id_eq] using h

theorem uniform_full (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) fullRowBase fineSite (fun d => d.I.full) := by
  refine ⟨(√p.c₀ + p.B) * (2 * Real.exp p.c) + p.B,
    (√p.c₀ + p.B) * (4 * Real.exp p.c) + p.B, p.c,
    by positivity, by positivity, hc, ?_⟩
  intro d
  simpa only [fullRowBase, fineSite, coarseBase, id_eq, d.c₀_eq] using
    full_kernel_bound d.I hc.le hB d.small

theorem uniform_prec (hc : 0 < p.c) (hB : 0 ≤ p.B) :
    UniformKernel (p := p) fineSite fineSite (fun d => d.I.prec) := by
  let K := ((√p.c₀ + p.B) * (4 * Real.exp p.c)) * ((√p.c₀ + p.B) * (2 * Real.exp p.c)) +
    p.B * p.B
  refine ⟨K, K, p.c, by dsimp [K]; positivity, by dsimp [K]; positivity, hc, ?_⟩
  intro d
  simpa only [fineSite, id_eq, d.c₀_eq, K] using prec_kernel_bound d.I hc.le hB d.small

theorem uniform_kernel_transpose {H J : BoundData p → Type} {s : SiteMap H} {t : SiteMap J}
    {A : ∀ d, H d → J d → ℝ} (hA : UniformKernel s t A) :
    UniformKernel t s (fun d => kerT (A d)) := by
  obtain ⟨R, C, r, hR, hC, hr, hA⟩ := hA
  exact ⟨C, R, r, hC, hR, hr, fun d => kernel_transpose d.I.fine (s d) (t d) (hA d)⟩

theorem uniform_vector_join {H J : BoundData p → Type} {s : SiteMap H} {t : SiteMap J}
    {U : ∀ d, H d → FormalVec d.X d.X'} {V : ∀ d, J d → FormalVec d.X d.X'}
    (hU : UniformVector s U) (hV : UniformVector t V) :
    UniformVector (fun d => Sum.elim (s d) (t d)) (fun d => Sum.elim (U d) (V d)) := by
  obtain ⟨K, D, r, hK, hD, hr, hU⟩ := hU
  obtain ⟨L, E, q, hL, hE, hq, hV⟩ := hV
  refine ⟨K + L, D + E, min r q, by positivity, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har Y x
  cases x with
  | inl x =>
    exact local_vector_mono ha hK (le_add_of_nonneg_right hL) (le_add_of_nonneg_right hE)
      (hU d a ha (har.trans (min_le_left _ _))) Y x
  | inr x =>
    exact local_vector_mono ha hL (le_add_of_nonneg_left hK) (le_add_of_nonneg_left hD)
      (hV d a ha (har.trans (min_le_right _ _))) Y x

end SigmaModel.FormalBoundsEstimates
