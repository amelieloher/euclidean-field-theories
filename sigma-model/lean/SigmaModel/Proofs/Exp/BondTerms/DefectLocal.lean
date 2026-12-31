module

public import SigmaModel.Proofs.Exp.BondTerms.DefectTransport

/-!
# Local defect rows at a bond or a plaquette (L1407, L1471)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G')

@[expose] def liftDefect (h : DefectRow X B) : RowOf Lattice ⊕ Lattice :=
  ((coarseSites X.T').rows.sum (coarseSites X.T')).lift (defectVal X B h)

@[expose] def HasAnchor (h : DefectRow X B) (o : G') : Prop :=
  ∃ a : Lattice, X.T'.proj a = o ∧ euclNorm (defectBase (liftDefect X B h) - a) ≤ 2

theorem bond_anchor (f : X.T'.bondsIn B) (i : Fin 2) (o : G')
    (ho : coarseEndWeight X.T' f.val o ≠ 0) : HasAnchor X B (Sum.inl (i, f)) o := by
  classical
  have h : f.val.1 = o ∨ X.T'.tip f.val = o := by
    by_contra hc
    push Not at hc
    simp [coarseEndWeight, hc.1, hc.2] at ho
  change ∃ a : Lattice, X.T'.proj a = o ∧ euclNorm (X.T'.lift f.val.1 - a) ≤ 2
  rcases h with h | h
  · exact ⟨X.T'.lift f.val.1, (X.T'.proj_lift _).trans h, by simp [euclNorm]⟩
  · refine ⟨X.T'.lift f.val.1 + unitStep f.val.2, ?_, ?_⟩
    · simpa [Periods.tip, Periods.step, X.T'.proj_lift] using h
    · rw [show X.T'.lift f.val.1 - (X.T'.lift f.val.1 + unitStep f.val.2) =
        -unitStep f.val.2 by abel, euclNorm_neg, norm_unit]
      norm_num

theorem plaquette_anchor (Y : X.T'.plaquettesIn B) (o : G')
    (ho : cornerWeight X.T' Y.val o ≠ 0) : HasAnchor X B (Sum.inr Y) o := by
  classical
  let y := X.T'.lift Y.val
  have h : Y.val = o ∨ Y.val + X.T'.step 0 = o ∨ Y.val + X.T'.step 1 = o ∨
      Y.val + X.T'.step 0 + X.T'.step 1 = o := by
    by_contra hc
    push Not at hc
    simp [cornerWeight, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at ho
  change ∃ a : Lattice, X.T'.proj a = o ∧ euclNorm (y - a) ≤ 2
  have ha (i : Fin 2) : euclNorm (y - (y + unitStep i)) ≤ 2 := by
    rw [show y - (y + unitStep i) = -unitStep i by abel, euclNorm_neg, norm_unit]
    norm_num
  rcases h with h | h | h | h
  · exact ⟨y, (X.T'.proj_lift _).trans h, by simp [euclNorm]⟩
  · exact ⟨y + unitStep 0, by simpa [y, Periods.step, X.T'.proj_lift] using h, ha 0⟩
  · exact ⟨y + unitStep 1, by simpa [y, Periods.step, X.T'.proj_lift] using h, ha 1⟩
  · refine ⟨y + unitStep 0 + unitStep 1, ?_, ?_⟩
    · simpa [y, Periods.step, X.T'.proj_lift] using h
    · rw [show y - (y + unitStep 0 + unitStep 1) = -(unitStep 0 + unitStep 1) by abel,
        euclNorm_neg]
      exact (euclNorm_add_le _ _).trans (by rw [norm_unit, norm_unit]; norm_num)

private theorem cutRange_le (M : ℕ) : 10 * (cutRange M : ℝ) ≤ M := by
  have h : 10 * cutRange M ≤ M := by
    rw [mul_comm, cutRange]
    exact (Nat.div_mul_le_self _ _).trans (Nat.div_le_self _ _)
  exact_mod_cast h

theorem defect_support (hg : X.g.IsLawful) (hM : 10 * (X.g.side : ℝ) ≤ X.M)
    (h : DefectRow X B) (o : G') (ha : HasAnchor X B h o)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ B) :
    ∀ r, X.cutO.isoN (liftDefect X B h) r ≠ 0 →
      projEdge X r.2 ∈ X.T'.bondsIn B ∧
        ∀ f, X.cutO.root' r.2 f ≠ 0 → projEdge X f ∈ X.T'.bondsIn B := by
  obtain ⟨a, ha, hdist⟩ := ha
  let s := (cutRange X.M : ℝ)
  let H := liftDefect X B h
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hM' : 10 ≤ (X.M : ℝ) / X.g.side := (le_div_iff₀ hl).mpr hM
  have hs : 10 * (s / X.g.side) ≤ (X.M : ℝ) / X.g.side := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (cutRange_le X.M) hl.le
  have hs0 : 0 ≤ s / X.g.side := by positivity
  have hsmall : 2 * (s / X.g.side) + 7 ≤ (X.M : ℝ) / X.g.side + 3 := by linarith
  have memB (e : EdgeOf Lattice) (he : euclNorm (e.1 - a) ≤ 2 * (s / X.g.side) + 6) :
      projEdge X e ∈ X.T'.bondsIn B := by
    have hmem := projected_bond_mem X.T' X.g (M := X.M) ha e (by linarith)
    classical
    unfold Periods.bondsIn at hmem ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hB (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1,
        Finset.mem_univ _⟩, hB (Finset.mem_filter.mp hmem).2⟩
  intro r hr
  have hrange : placeDist
      (Sum.elim (fun h : RowOf Lattice => X.g.coarsePlace h.2) X.g.plaquettePlace H)
      (X.g.coarsePlace r.2) ≤ s := by
    by_contra hn
    apply hr
    change (if _ ≤ s then X.O.isoN H r else 0) = 0
    rw [ite_eq_right hn]
  have hrad := defect_base_dist hg H r
  have h₁ : euclNorm (r.2.1 - defectBase H) ≤ s / X.g.side + 2 := by
    rw [← neg_sub, euclNorm_neg]
    have hh := div_le_div_of_nonneg_right hrange hl.le
    simp only [rowSite] at hrad
    linarith
  have h₂ : euclNorm (r.2.1 - a) ≤ s / X.g.side + 4 := by
    linarith [norm_sub_triangle r.2.1 (defectBase H) a]
  refine ⟨memB r.2 (by linarith), fun f hf => ?_⟩
  have hfrange : placeDist (X.g.coarsePlace r.2) (X.g.coarsePlace f) ≤ s := by
    by_contra hn
    apply hf
    change (if _ ≤ s then X.O.root' r.2 f else 0) = 0
    rw [ite_eq_right hn]
  have hf₁ : euclNorm (f.1 - r.2.1) ≤ s / X.g.side + 2 := by
    rw [← neg_sub, euclNorm_neg]
    have hh := div_le_div_of_nonneg_right hfrange hl.le
    linarith [root_base_dist hg r.2 f]
  exact memB f (by linarith [norm_sub_triangle f.1 r.2.1 a])

end SigmaModel.BondTerms
