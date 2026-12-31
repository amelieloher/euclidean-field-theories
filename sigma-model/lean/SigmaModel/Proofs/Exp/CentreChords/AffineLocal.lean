module

public import SigmaModel.Proofs.Exp.CentreChords.Stencil
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.FreeStep.Grid
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Affine values for CentreChords (L1323–L1329, L1378–L1395)

The parent observation term vanishes. The remaining terms are finite weighted
sums of fine and coarse differences, and fixed columns.
-/

@[expose] public section

namespace SigmaModel.CentreChords

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

theorem weighted_sum_congr {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (S T : Finset I) (a : I → ℝ) (f g : I → E)
    (h : ∀ i, a i ≠ 0 → (i ∈ S ↔ i ∈ T) ∧ f i = g i) :
    (∑ i ∈ S, a i • f i) = ∑ i ∈ T, a i • g i := by
  classical
  let S' := S.filter fun i => a i ≠ 0
  let T' := T.filter fun i => a i ≠ 0
  have he : S' = T' := by
    ext i
    simp only [S', T', Finset.mem_filter]
    exact and_congr_left fun hi => (h i hi).1
  have hs (A : Finset I) (F : I → E) :
      (∑ i ∈ A, a i • F i) = ∑ i ∈ A.filter (fun i => a i ≠ 0), a i • F i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a i = 0 <;> simp [hi]
  rw [hs S f, hs T g]
  exact Finset.sum_congr he fun i hi => by rw [(h i (Finset.mem_filter.mp hi).2).2]

theorem parent_site (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (Y : G')
    (k : Lattice) (hk : k ∈ X.g.block) :
    X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' Y k) = Y := by
  unfold Periods.siteOf
  rw [DriftHighPrediction.blockOf_project hg hc, add_comm, hg.index_add,
    (ObsGrid.mem_block_iff_index hg _).mp hk, zero_add, X.T'.proj_lift]

theorem mem_sites_iff (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (x : G) :
    x ∈ X.sites B ↔ X.T.blockOf X.g X.T' x ∈ B := by
  classical
  unfold StepOn.sites sitesOf
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨Y, hY, k, hk, rfl⟩
    rwa [parent_site X hg hc Y k hk]
  · intro hx
    obtain ⟨⟨Y, k⟩, rfl⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
    rw [ObsEnergy.blockSiteEquiv_apply, parent_site X hg hc Y k k.2] at hx
    exact ⟨Y, hx, k, k.2, (ObsEnergy.blockSiteEquiv_apply hg hc (Y, k)).symm⟩

theorem parent_chosen {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (V : Config G' n) (Y : G') :
    X.chosen (fun _ => none) (X.parent V) Y = (V Y : Amb n) := by
  have h : X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) =
      (V Y : Amb n) := by
    unfold StepGrid.mean
    calc
      _ = ∑ k ∈ X.g.block, X.g.weight k • (V Y : Amb n) := by
        apply Finset.sum_congr rfl
        intro k hk
        change (X.g.weight k • (V (X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' Y k)) : Amb n)) = _
        rw [parent_site X hg.lawful hc Y k hk]
      _ = _ := by rw [← Finset.sum_smul, FreeStep.weight_sum hg, one_smul]
  simp only [StepOn.chosen, h]
  simp

noncomputable def fineEval (s : StepState n G G') (r : RowOf G) : Amb n :=
  if r.1 = 0 then √X.S.c₀ • X.T.diff (X.parent s.V) r.2 else
    ∑ e ∈ X.edges s.B, X.ker.root r.2 e • X.T.diff (X.parent s.V) e

noncomputable def coarseEval (s : StepState n G G') (r : RowOf G') : Amb n :=
  if r.1 = 0 then √X.S.c₀ • X.T'.diff s.V r.2 else
    ∑ e ∈ X.T'.bondsIn s.B, X.ker.root' r.2 e • X.T'.diff s.V e

noncomputable def shiftEval (s : StepState n G G') (h : RowOf G ⊕ G') : Amb n :=
  ∑ i : Fin 2, ∑ f ∈ X.T'.bondsIn s.B, X.ker.isoM h (i, f) • coarseEval X s (i, f)

theorem fine_eval_eq (s : StepState n G G') (i : Fin 2) (e : X.edges s.B) :
    (X.quad s.B (X.parent s.V) s.V).X (i, e) = fineEval X s (i, e) := by
  simp only [StepOn.quad, StepOn.energyIn, EnergyData.X, fineEval]
  split_ifs
  · rfl
  · exact (Finset.sum_subtype (X.edges s.B) (fun _ => Iff.rfl)
      (fun f => X.ker.root e f • X.T.diff (X.parent s.V) f)).symm

theorem coarse_eval_eq (s : StepState n G G') (i : Fin 2) (e : X.T'.bondsIn s.B) :
    (X.quad s.B (X.parent s.V) s.V).ζ (i, e) = coarseEval X s (i, e) := by
  simp only [StepOn.quad, StepOn.energyIn, EnergyData.ζ, EnergyData.Long, Bool.false_eq_true,
    false_and, ite_false, one_smul, EnergyData.X', coarseEval]
  split_ifs
  · rfl
  · exact (Finset.sum_subtype (X.T'.bondsIn s.B) (fun _ => Iff.rfl)
      (fun f => X.ker.root' e f • X.T'.diff s.V f)).symm

theorem shift_eval_eq (s : StepState n G G') (ρ : (Fin 2 × X.edges s.B) ⊕ s.B) :
    (X.quad s.B (X.parent s.V) s.V).zw ρ =
      shiftEval X s (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) := by
  unfold EnergyData.zw shiftEval
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hh (f : X.T'.bondsIn s.B) := coarse_eval_eq X s i f
  simp_rw [hh]
  exact (Finset.sum_subtype (X.T'.bondsIn s.B) (fun _ => Iff.rfl)
    (fun f => X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (i, f) •
      coarseEval X s (i, f))).symm

theorem phys_eq_fine (s : StepState n G G') (r : RowOf G) (he : r.2 ∈ X.edges s.B) :
    X.phys s.B (X.parent s.V) s.V (Sum.inl r) =
      fineEval X s r - shiftEval X s (Sum.inl r) := by
  rcases r with ⟨i, e⟩
  simp only [StepOn.phys, dite_eq_left he, fine_eval_eq, shift_eval_eq, Sum.map_inl, Prod.map,
    id_eq]

theorem phys_eq_coarse {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (s : StepState n G G') (Y : G') (he : Y ∈ s.B) :
    X.phys s.B (X.parent s.V) s.V (Sum.inr Y) = -shiftEval X s (Sum.inr Y) := by
  simp only [StepOn.phys, dite_eq_left he, shift_eval_eq, Sum.map_inr]
  simp [StepOn.quad, StepOn.energyIn, parent_chosen X hg hc]


/-- Common unmarked data in a ball about a place. -/
structure LocalAgreement (s t : StepState n G G') (a : Lattice) (d : ℝ) : Prop where
  block : ∀ Y, X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) a ≤ d →
    Y ∈ s.B ∧ Y ∈ t.B ∧ s.V Y = t.V Y
  marks : ∀ b, X.T.placeDist b a ≤ d → ¬ X.Near s.m 3 b ∧ ¬ X.Near t.m 3 b

variable {X} {s t : StepState n G G'} {a : Lattice} {d : ℝ}

noncomputable def reach (X : StepOn 𝕜 n G G') : ℝ := cutRange X.M + X.g.side + 1

theorem reach_nonneg : 0 ≤ reach X := by unfold reach; positivity

private theorem side_le_reach : (X.g.side : ℝ) ≤ reach X := by
  unfold reach
  linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)]

private theorem cut_le_reach : (cutRange X.M : ℝ) ≤ reach X := by
  unfold reach
  linarith [Nat.cast_nonneg (α := ℝ) X.g.side]

private theorem near_mono (m : Finset (Mark G G')) {b : Lattice} {r r' : ℝ}
    (h : X.Near m r b) (hr : r ≤ r') : X.Near m r' b := by
  obtain ⟨k, hk, hd⟩ := h
  exact ⟨k, hk, hd.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))⟩

theorem site_agreement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : LocalAgreement X s t a d) (x : G)
    (hx : X.T.placeDist (X.T.sitePlace x) a + reach X ≤ d) :
    x ∈ X.free s.B s.m ∧ x ∈ X.free t.B t.m ∧ X.parent s.V x = X.parent t.V x := by
  classical
  have hR := side_le_reach (X := X)
  have hb := place_near_parent hg X.T X.T' hc x
  have hD := place_triangle X.T (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' x)))
    (X.T.sitePlace x) a
  rw [place_symm X.T _ (X.T.sitePlace x)] at hD
  obtain ⟨hs, ht, hv⟩ := h.block (X.T.blockOf X.g X.T' x) (by linarith)
  obtain ⟨hms, hmt⟩ := h.marks (X.T.sitePlace x) (by linarith [reach_nonneg (X := X)])
  exact ⟨Finset.mem_filter.mpr ⟨(mem_sites_iff X hg hc _ _).mpr hs, hms⟩,
    Finset.mem_filter.mpr ⟨(mem_sites_iff X hg hc _ _).mpr ht, hmt⟩, hv⟩

theorem fine_bond_agreement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : LocalAgreement X s t a d) (e : EdgeOf G)
    (he : X.T.placeDist (X.T.bondPlace e) a + 2 * reach X ≤ d) :
    e ∈ X.edges s.B ∧ e ∈ X.edges t.B ∧
      X.T.diff (X.parent s.V) e = X.T.diff (X.parent t.V) e := by
  have hR : 1 / 2 ≤ reach X := by
    unfold reach
    linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side]
  have hb := bond_place_near_base X.T e
  rw [place_symm] at hb
  obtain ⟨hs, ht, hv⟩ := site_agreement hg hc h e.1 (by
    linarith [place_triangle X.T (X.T.sitePlace e.1) (X.T.bondPlace e) a])
  obtain ⟨hs', ht', hv'⟩ := site_agreement hg hc h (X.T.tip e) (by
    linarith [place_triangle X.T (X.T.sitePlace (X.T.tip e)) (X.T.bondPlace e) a,
      fine_tip_place X e])
  have hm (u : StepState n G G') (h1 : e.1 ∈ X.free u.B u.m)
      (h2 : X.T.tip e ∈ X.free u.B u.m) : e ∈ X.edges u.B := by
    classical
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true]
    exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
  exact ⟨hm s hs hs', hm t ht ht', by simp only [Periods.diff, hv, hv']⟩

theorem coarse_bond_agreement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : LocalAgreement X s t a d) (e : EdgeOf G')
    (he : X.T.placeDist (coarseLoc X (0, e)) a + reach X ≤ d) :
    e ∈ X.T'.bondsIn s.B ∧ e ∈ X.T'.bondsIn t.B ∧ X.T'.diff s.V e = X.T'.diff t.V e := by
  have hR : (X.g.side : ℝ) / 2 ≤ reach X := by
    unfold reach
    linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side]
  obtain ⟨hd₀, hd₁⟩ := coarse_end_place X hc hg e
  obtain ⟨hs, ht, hv⟩ := h.block e.1 (by
    linarith [place_triangle X.T (X.g.blockPlace (X.T'.lift e.1)) (coarseLoc X (0, e)) a])
  obtain ⟨hs', ht', hv'⟩ := h.block (X.T'.tip e) (by
    linarith [place_triangle X.T (X.g.blockPlace (X.T'.lift (X.T'.tip e)))
      (coarseLoc X (0, e)) a])
  classical
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨⟨hs, hs'⟩, ⟨ht, ht'⟩, by simp only [Periods.diff, hv, hv']⟩

theorem fine_eval_agreement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : LocalAgreement X s t a d) (r : RowOf G)
    (hr : X.T.placeDist (X.T.bondPlace r.2) a + 3 * reach X ≤ d) :
    fineEval X s r = fineEval X t r := by
  have hR := reach_nonneg (X := X)
  unfold fineEval
  split_ifs
  · rw [(fine_bond_agreement hg hc h r.2 (by linarith)).2.2]
  · apply weighted_sum_congr
    intro e he
    have hd := fine_root_range X r.2 e he
    rw [place_symm] at hd
    have hR' := cut_le_reach (X := X)
    obtain ⟨hs, ht, hv⟩ := fine_bond_agreement hg hc h e (by
      linarith [place_triangle X.T (X.T.bondPlace e) (X.T.bondPlace r.2) a])
    exact ⟨iff_of_true hs ht, hv⟩

theorem coarse_eval_agreement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : LocalAgreement X s t a d) (r : RowOf G')
    (hr : X.T.placeDist (coarseLoc X r) a + 2 * reach X ≤ d) :
    coarseEval X s r = coarseEval X t r := by
  have hR := reach_nonneg (X := X)
  have hr' : X.T.placeDist (coarseLoc X (0, r.2)) a + 2 * reach X ≤ d := hr
  unfold coarseEval
  split_ifs
  · rw [(coarse_bond_agreement hg hc h r.2 (by linarith)).2.2]
  · apply weighted_sum_congr
    intro e he
    have hd := coarse_root_range X hc r.2 e he
    rw [place_symm] at hd
    have hR' := cut_le_reach (X := X)
    obtain ⟨hs, ht, hv⟩ := coarse_bond_agreement hg hc h e (by
      linarith [place_triangle X.T (coarseLoc X (0, e)) (coarseLoc X (0, r.2)) a])
    exact ⟨iff_of_true hs ht, hv⟩

theorem shift_eval_agreement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : LocalAgreement X s t a d) (r : RowOf G ⊕ G')
    (hr : X.T.placeDist (rowLoc X r) a + 3 * reach X ≤ d) :
    shiftEval X s r = shiftEval X t r := by
  have hR := reach_nonneg (X := X)
  unfold shiftEval
  apply Finset.sum_congr rfl
  intro i _
  apply weighted_sum_congr
  intro e he
  have hd := iso_range X hc r (i, e) he
  rw [place_symm] at hd
  have hR' := cut_le_reach (X := X)
  have hb : X.T.placeDist (coarseLoc X (i, e)) a + 2 * reach X ≤ d := by
    linarith [place_triangle X.T (coarseLoc X (i, e)) (rowLoc X r) a]
  have hb' : X.T.placeDist (coarseLoc X (0, e)) a + reach X ≤ d := by
    change X.T.placeDist (coarseLoc X (i, e)) a + reach X ≤ d
    linarith
  obtain ⟨hs, ht, _⟩ := coarse_bond_agreement hg hc h e hb'
  exact ⟨iff_of_true hs ht, coarse_eval_agreement hg hc h (i, e) hb⟩

theorem row_membership {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (h : LocalAgreement X s t a d) (r : RowOf G ⊕ G')
    (hr : X.T.placeDist (rowLoc X r) a + 3 * reach X ≤ d) :
    r ∈ X.rows s.B s.m ∧ r ∈ X.rows t.B t.m := by
  classical
  have hd : X.T.placeDist (rowLoc X r) a ≤ d := by linarith [reach_nonneg (X := X)]
  obtain ⟨hs, ht⟩ := h.marks (rowLoc X r) hd
  have hs' : ¬ X.Near s.m (5 / 2) (rowLoc X r) :=
    fun hn => hs (near_mono s.m hn (by norm_num))
  have ht' : ¬ X.Near t.m (5 / 2) (rowLoc X r) :=
    fun hn => ht (near_mono t.m hn (by norm_num))
  cases r with
  | inl r =>
    obtain ⟨hs₀, ht₀, _⟩ := fine_bond_agreement hg.lawful hc h r.2 (by
      change X.T.placeDist (rowLoc X (Sum.inl r)) a + 2 * reach X ≤ d
      linarith [reach_nonneg (X := X)])
    exact ⟨by simpa [StepOn.rows, rowLoc] using And.intro hs₀ hs',
      by simpa [StepOn.rows, rowLoc] using And.intro ht₀ ht'⟩
  | inr Y =>
    obtain ⟨hs₀, ht₀, _⟩ := h.block Y hd
    exact ⟨by simpa [StepOn.rows, rowLoc] using And.intro hs₀ hs',
      by simpa [StepOn.rows, rowLoc] using And.intro ht₀ ht'⟩

theorem affine_agreement {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (h : LocalAgreement X s t a d) (r : RowOf G ⊕ G')
    (hr : X.T.placeDist (rowLoc X r) a + 3 * reach X ≤ d) :
    X.affine s r = X.affine t r := by
  classical
  have hz (u : StepState n G G') (hu : ∀ b, X.T.placeDist b a ≤ d → ¬ X.Near u.m 3 b) :
      X.affine u r = X.phys u.B (X.parent u.V) u.V r := by
    unfold StepOn.affine
    rw [Finset.sum_eq_zero, add_zero]
    intro x hx
    have hn : X.rowK r x = 0 := by
      by_contra hn
      have hd := row_range X hc hg.lawful havg r x hn
      change X.T.placeDist (X.T.sitePlace x) (rowLoc X r) ≤ reach X at hd
      exact hu (X.T.sitePlace x) (by
        linarith [reach_nonneg (X := X), place_triangle X.T (X.T.sitePlace x) (rowLoc X r) a])
        (Finset.mem_filter.mp hx).2
    simp [hn]
  rw [hz s (fun b hb => (h.marks b hb).1), hz t (fun b hb => (h.marks b hb).2)]
  have hw := shift_eval_agreement hg.lawful hc h r hr
  cases r with
  | inl r =>
    obtain ⟨hs, ht, _⟩ := fine_bond_agreement hg.lawful hc h r.2 (by
      change X.T.placeDist (rowLoc X (Sum.inl r)) a + 2 * reach X ≤ d
      linarith [reach_nonneg (X := X)])
    rw [phys_eq_fine X s r hs, phys_eq_fine X t r ht, hw,
      fine_eval_agreement hg.lawful hc h r hr]
  | inr Y =>
    obtain ⟨hs, ht, _⟩ := h.block Y (by
      change X.T.placeDist (rowLoc X (Sum.inr Y)) a ≤ d
      linarith [reach_nonneg (X := X)])
    rw [phys_eq_coarse X hg hc s Y hs, phys_eq_coarse X hg hc t Y ht, hw]

theorem centre_agreement {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (h : LocalAgreement X s t a d) (x : G)
    (hx : X.T.placeDist (X.T.sitePlace x) a + 2 * X.range + 4 * reach X ≤ d) :
    X.mu s x = X.mu t x ∧ X.predicted s x = X.predicted t x := by
  have hR := reach_nonneg (X := X)
  have hr := Nat.cast_nonneg (α := ℝ) X.range
  obtain ⟨hs, ht, hv⟩ := site_agreement hg.lawful hc h x (by linarith)
  have hlocal (y : G) (hy : X.T.dist x y ≤ 2 * X.range) :
      X.T.placeDist (X.T.sitePlace y) a + 4 * reach X ≤ d := by
    have ht := place_triangle X.T (X.T.sitePlace y) (X.T.sitePlace x) a
    rw [site_place_dist, ObsEnergy.dist_symm X.T y x] at ht
    linarith
  have hm : X.mu s x = X.mu t x := by
    apply mu_congr X s t x hs ht
    · intro y hy
      obtain ⟨hs, ht, _⟩ := site_agreement hg.lawful hc h y (by linarith [hlocal y hy])
      exact iff_of_true hs ht
    · intro y hy
      exact (site_agreement hg.lawful hc h y (by
        linarith [hlocal y (by linarith)])).2.2
    · intro y hy
      apply centreSource_congr
      intro r hn
      have hd := row_range X hc hg.lawful havg r y hn
      rw [place_symm] at hd
      have hD := place_triangle X.T (rowLoc X r) (X.T.sitePlace y) a
      have hdist : X.T.placeDist (rowLoc X r) a + 3 * reach X ≤ d := by
        have hl := hlocal y (by linarith)
        change X.T.placeDist (rowLoc X r) (X.T.sitePlace y) ≤ reach X at hd
        linarith
      obtain ⟨hs, ht⟩ := row_membership hg hc h r hdist
      exact ⟨iff_of_true hs ht, affine_agreement hg hc havg h r hdist⟩
  exact ⟨hm, by rw [StepOn.predicted, StepOn.predicted, hv, hm]⟩

end SigmaModel.CentreChords


