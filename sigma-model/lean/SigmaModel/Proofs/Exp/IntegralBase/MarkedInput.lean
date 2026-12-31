module

public import SigmaModel.Proofs.Exp.IntegralBase.EnergyConst

/-! Readout of the compulsory factor for SelectionIntegralBase, L1437–L1444 and L1501. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (q' : Config G n)

private theorem agree_from_marks {a : Lattice} {r t : ℝ}
    (h : ∀ x, X.Near s.m 20 (X.T.sitePlace x) → q' x = s.q x)
    (ha : X.Near s.m t a) (ht : t * X.M + r ≤ 20 * X.M) :
    AgreeNear X s q' a r := by
  intro x hx
  obtain ⟨k,hk,hk'⟩ := ha
  apply h
  refine ⟨k,hk, (torus_place_triangle X.T _ a _).trans ?_⟩
  rw [torus_place_symm X.T (X.T.sitePlace x) a]
  linarith

private theorem mark_rowStat_congr (ρ : RowOf G ⊕ G')
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) :
    X.rowStat {s with q := q'} ρ = X.rowStat s ρ := by
  dsimp only [StepOn.rowStat]
  rw [resid_q_congr X s q' hfix]

private theorem assigned_q_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (A : G' → Option Lattice)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x)
    (hnear : ∀ x, X.Near s.m 20 (X.T.sitePlace x) → q' x = s.q x) :
    X.assigned {s with q := q'} A = X.assigned s A := by
  classical
  let D := X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)
  let D' := X.energyIn s.B (decide (hasOutput s.m)) q' s.V (X.chosen A q')
  obtain ⟨hC,hZ,hN⟩ := energy_output_projections X s q' (decide (hasOutput s.m)) A
  have hC' : D'.C = D.C := hC
  have hZ' : D'.Z = D.Z := hZ
  have hN' : D'.N = D.N := hN
  let sel := fun ρ : RowOf G ⊕ G' =>
    if ρ ∈ X.rows s.B s.m then ‖X.affineAt s (X.coord s.V s.q) ρ‖ ^ 2 / 2 else 0
  let sel' := fun ρ : RowOf G ⊕ G' =>
    if ρ ∈ X.rows s.B s.m then ‖X.affineAt {s with q := q'} (X.coord s.V q') ρ‖ ^ 2 / 2 else 0
  have hsel (ρ : RowOf G ⊕ G')
      (hρ : X.Near s.m 5 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ))) :
      sel' ρ = sel ρ := by
    have h := agree_from_marks X s q' hnear hρ
      (r := (cutRange X.M : ℝ) + X.g.side + 1)
      (by linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M), Nat.cast_nonneg (α:=ℝ) X.M])
    simp only [sel', sel, affineAt_near_congr X s q' hg hc havg ρ hfix h]
  have he : (∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
      (D'.F e - ∑ i, sel' (Sum.inl (i,e)))) =
      ∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
        (D.F e - ∑ i, sel (Sum.inl (i,e))) := by
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : X.Near s.m 5 (X.T.bondPlace e)
    · have hF := energy_F_congr X s q' (decide (hasOutput s.m)) A e hR hu X.M
        (by linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M), Nat.cast_nonneg (α:=ℝ) X.g.side])
        hmask (agree_from_marks X s q' hnear h (by linarith [Nat.cast_nonneg (α:=ℝ) X.M]))
      have hs : ∑ i, sel' (Sum.inl (i,e)) = ∑ i, sel (Sum.inl (i,e)) :=
        Finset.sum_congr rfl fun i _ => hsel (Sum.inl (i,e)) h
      change X.within s.m 5 (X.T.bondPlace e) (D'.F e - _) = _
      rw [show D'.F e = D.F e from hF, hs]
    · simp [StepOn.within,h]
  have hY : (∑ Y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift Y))
      (D'.B Y - sel' (Sum.inr Y))) =
      ∑ Y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift Y))
        (D.B Y - sel (Sum.inr Y)) := by
    apply Finset.sum_congr rfl
    intro Y hY
    by_cases h : X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))
    · have hB := energy_B_congr X s q' hg (decide (hasOutput s.m)) A Y (hA Y)
        (agree_from_marks X s q' hnear h (by
          linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M), Nat.cast_nonneg (α:=ℝ) X.M]))
      change X.within s.m 5 (X.g.blockPlace (X.T'.lift Y)) (D'.B Y - _) = _
      rw [show D'.B Y = D.B Y from hB,hsel (Sum.inr Y) h]
    · simp [StepOn.within,h]
  have hf : (∑ f : X.T'.bondsIn s.B, X.within s.m 5
      (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
      (D'.C f + D'.U f + D'.Z f + ∑ i, D'.N (Sum.inl (i,f)))) =
      ∑ f : X.T'.bondsIn s.B, X.within s.m 5
        (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
        (D.C f + D.U f + D.Z f + ∑ i, D.N (Sum.inl (i,f))) := by
    apply Finset.sum_congr rfl
    intro f hf
    by_cases h : X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
    · have hU := energy_U_congr X s q' hg hc (decide (hasOutput s.m)) A f hA
        (agree_from_marks X s q' hnear h (by linarith [Nat.cast_nonneg (α:=ℝ) X.M]))
      rw [show D'.U f = D.U f from hU,hC',hZ',hN']
    · simp [StepOn.within,h]
  have hr : (∑ ρ ∈ X.rows s.B s.m, X.within s.m 8
      (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ)) (X.rowStat {s with q := q'} ρ)) =
      ∑ ρ ∈ X.rows s.B s.m, X.within s.m 8
        (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ)) (X.rowStat s ρ) := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [mark_rowStat_congr X s q' ρ hfix]
  change (∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
      (D'.F e - ∑ i, sel' (Sum.inl (i,e)))) +
    (∑ Y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift Y)) (D'.B Y - sel' (Sum.inr Y))) +
    (∑ f : X.T'.bondsIn s.B, X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
        (D'.C f + D'.U f + D'.Z f + ∑ i, D'.N (Sum.inl (i,f)))) +
    (∑ Y : X.T'.plaquettesIn s.B,
      X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1)) (D'.N (Sum.inr Y))) +
    (∑ ρ ∈ X.rows s.B s.m, X.within s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ))
      (X.rowStat {s with q := q'} ρ)) = _
  rw [he,hY,hf,hr,hN']
  rfl

private theorem markTests_q_congr (hg : X.g.IsLawful) (act : Finset (EdgeOf G))
    (A : G' → Option Lattice) (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (hnear : ∀ x, X.Near s.m 20 (X.T.sitePlace x) → q' x = s.q x) :
    X.markTests {s with q := q'} act A = X.markTests s act A := by
  classical
  dsimp only [StepOn.markTests]
  apply congrArg (· * _)
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro e he
    have h := (Finset.mem_filter.mp he).2
    have hq := chord_near_congr X s q' e
      (agree_from_marks X s q' hnear h (by linarith [Nat.cast_nonneg (α:=ℝ) X.M]))
    simp [StepOn.profile,hq]
  · apply Finset.prod_congr rfl
    intro Y hY
    have h := (Finset.mem_filter.mp hY).2
    have h' := agree_from_marks X s q' hnear h (r := X.g.side) (by linarith)
    have hc := chosen_near_congr X s q' hg A Y (hA Y) h'
    have hm : X.g.mean (fun k => (q' (X.T.siteOf X.g X.T' Y k) : Amb n)) =
        X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
      unfold StepGrid.mean
      apply Finset.sum_congr rfl
      intro k hk
      simp only [h' _ (site_block_distance X hg Y hk)]
    simp [StepOn.profile,StepOn.choiceWeight,hc,hm]

theorem marked_q_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (act : Finset (EdgeOf G)) (A : G' → Option Lattice)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x)
    (hnear : ∀ x, X.Near s.m 20 (X.T.sitePlace x) → q' x = s.q x) :
    X.marked {s with q := q'} act A = X.marked s act A := by
  classical
  have htest := markTests_q_congr X s q' hg act A hA
    (by linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)]) hnear
  have hass := assigned_q_congr X s q' hg hc havg A hA hR hu hM hmask hfix hnear
  have hA' : (∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x),
      X.cutA (X.turnSq s.V q' x) * (inner ℝ (X.parent s.V x : Amb n) (q' x))⁻¹) =
      ∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x),
        X.cutA (X.turnSq s.V s.q x) * (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹ := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨_,k,hk,hd⟩ := Finset.mem_filter.mp hx
    simp only [StepOn.turnSq, hnear x ⟨k,hk,hd.trans (by linarith [Nat.cast_nonneg (α:=ℝ) X.M])⟩]
  have hB' : (∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 20 (X.T.sitePlace x),
      X.cutB (X.turnSq s.V q' x)) =
      ∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 20 (X.T.sitePlace x),
        X.cutB (X.turnSq s.V s.q x) := by
    apply Finset.prod_congr rfl
    intro x hx
    simp only [StepOn.turnSq, hnear x (Finset.mem_filter.mp hx).2]
  dsimp only [StepOn.marked]
  rw [hass,htest,hA',hB']

end SigmaModel.IntegralBase



