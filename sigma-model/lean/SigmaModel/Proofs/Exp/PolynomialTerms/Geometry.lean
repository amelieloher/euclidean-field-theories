module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Support
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-! Grouped polynomial placements and anchor counts (L1642–L1646). -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] noncomputable def key {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :
    G' × Finset G' :=
  (X.T.blockOf X.g X.T' x, blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)))

@[expose] noncomputable def polySupport {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :=
  wide X.g X.T' X.M 20 (key X r x).2

theorem key_supp {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) (j : Fin 2) :
    X.supp (.term (.poly j) (key X r x).1 (key X r x).2 0) = polySupport X r x := by
  have hm : (key X r x).1 ∈ (key X r x).2 := Finset.mem_image_of_mem _
    (anchor_mem X r x)
  simp [StepOn.supp, StepLabel.IsMark, StepOn.place, polySupport, Finset.insert_eq_of_mem hm]

theorem key_conn (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hR : 8 ≤ 20 * (X.M : ℝ) / X.g.side + 3)
    {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) (j : Fin 2) :
    X.T'.Connected (X.supp (.term (.poly j) (key X r x).1 (key X r x).2 0)) := by
  rw [key_supp]
  exact wide_connected X.T (poly_sites_conn X r x) hg hc hR

theorem blockOf_mem_sites (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') {o : G'} {x : G}
    (hx : x ∈ X.sites {o}) : X.T.blockOf X.g X.T' x = o := by
  obtain ⟨Y,hY,hx⟩ := Finset.mem_biUnion.mp hx
  rw [Finset.mem_singleton] at hY
  subst Y
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  unfold Periods.siteOf
  rw [blockOf_project X.T hg hc, add_comm, hg.index_add,
    (ObsGrid.mem_block_iff_index hg _).mp hk, zero_add, X.T'.proj_lift]

theorem key_load (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM' : 1 ≤ X.M') (hM : X.M' ≤ X.M) (hMM : X.M ≤ 2*X.M')
    (C : ℝ) (hC : 0 < C)
    (hproj : ∀ (g : StepGrid) (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (T : Periods G) (T' : Periods G') (M M' : ℕ) (P : Finset G) (P' : Finset G'),
      g.IsLawful → T.IsCoarse g T' → 1 ≤ M → 1 ≤ M' → M ≤ 2*M' →
      (∀ Y ∈ P', ∃ x ∈ P, T'.graphDist (T.blockOf g T' x) Y ≤ 86*M') →
      (T'.load M' P' : ℝ) ≤ C * (1 + T.load M P / g.side))
    {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :
    (X.T'.load X.M' (polySupport X r x) : ℝ) ≤
      (64*C) * (1 + (polyRadius r : ℝ) / X.M') := by
  let Q := X.T.sites (X.polyEdges r x)
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hm' : (1 : ℝ) ≤ X.M' := by exact_mod_cast hM'
  have hmm : (X.M : ℝ) ≤ 2*X.M' := by exact_mod_cast hMM
  have hcov : ∀ Y ∈ polySupport X r x, ∃ z ∈ Q,
      X.T'.graphDist (X.T.blockOf X.g X.T' z) Y ≤ 86*X.M' := by
    intro Y hY
    obtain ⟨Z,hZ,hd⟩ := mem_wide_distance hY
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hZ
    refine ⟨z,hz,?_⟩
    have hd' : (20 * (X.M : ℝ)) / X.g.side ≤ 40 * X.M' := by
      calc
        _ ≤ 20 * (X.M : ℝ) := div_le_self (by positivity) hs
        _ ≤ _ := by linarith
    exact_mod_cast (show (X.T'.graphDist (X.T.blockOf X.g X.T' z) Y : ℝ) ≤
      86*X.M' by linarith)
  have hload := hproj X.g G G' X.T X.T' X.M X.M' Q (polySupport X r x)
    hg hc (hM'.trans hM) hM' hMM hcov
  have hf := fine_load_real X.T (anchor_mem X r x) (poly_sites_conn X r x)
    X.M (hM'.trans hM)
  have hcard : (Q.card : ℝ) ≤ 32*(polyRadius r : ℝ) := by
    exact_mod_cast poly_sites_card X r x
  have hf' : (X.T.load X.M Q : ℝ) ≤ 1 + 64 * (polyRadius r : ℝ) / X.M' := by
    refine hf.trans (add_le_add_right ?_ _)
    calc
      _ ≤ (64*(polyRadius r : ℝ)) / X.M := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        change 2 * (Q.card : ℝ) ≤ _
        linarith
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast hM)
  calc
    _ ≤ C * (1 + (X.T.load X.M Q : ℝ) / X.g.side) := hload
    _ ≤ C * (1 + (X.T.load X.M Q : ℝ)) := by gcongr; exact div_le_self (by positivity) hs
    _ ≤ C * (1 + (1 + 64 * (polyRadius r : ℝ) / X.M')) := by gcongr
    _ ≤ C * (64 + 64 * (polyRadius r : ℝ) / X.M') := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith
    _ = _ := by ring

theorem origin_distance {C : ℝ} (hC : 0 < C)
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤
        C * (1 + (polyRadius r : ℝ) / X.M'))
    (hM' : 1 ≤ X.M') {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G)
    {y : G'} (hy : y ∈ polySupport X r x) :
    (X.T'.graphDist y (key X r x).1 : ℝ) ≤ (3*C)*(X.M'+polyRadius r) := by
  have ho : (key X r x).1 ∈ polySupport X r x := by
    unfold polySupport
    apply mem_wide_of_graphDist
    · exact Finset.mem_image_of_mem _ (anchor_mem X r x)
    · change (X.T'.graphDist (X.T.blockOf X.g X.T' x) (X.T.blockOf X.g X.T' x) : ℝ) ≤ _
      rw [ObsLoads.graphDist_self, Nat.cast_zero]
      positivity
  have h₀ : (X.T'.graphDist y (key X r x).1 : ℝ) ≤
      3 * X.M' * X.T'.load X.M' (polySupport X r x) := by
    have hl := graphDist_le_of_load X.T' (h := X.T'.load X.M' (polySupport X r x))
      (ObsLoads.load_eligible hM' _).1 rfl hy ho
    have hl' : (X.T'.graphDist y (key X r x).1 : ℝ) ≤
        3 * ((X.M' : ℝ) * X.T'.load X.M' (polySupport X r x)) := by exact_mod_cast hl
    convert hl' using 1; ring
  refine h₀.trans ?_
  have hmp : (0 : ℝ) < X.M' := by exact_mod_cast hM'
  calc
    _ ≤ 3 * X.M' * (C * (1 + (polyRadius r : ℝ) / X.M')) := by gcongr; exact hload r x
    _ = _ := by field_simp

end SigmaModel.ExpPolynomialTerms

