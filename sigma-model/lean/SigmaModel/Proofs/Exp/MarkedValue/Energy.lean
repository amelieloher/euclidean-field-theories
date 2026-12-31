module

public import SigmaModel.Proofs.Exp.MarkedValue.Masks
public import SigmaModel.Proofs.Obs.Window.Finite

/-!
# Assigned squares for MarkedValue (L1235–L1237, L1433, L1566–L1570)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
variable {A : G' → Option Lattice}

noncomputable abbrev E (X : StepOn 𝕜 n G G') (s : StepState n G G') (A : G' → Option Lattice) :=
  X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)

noncomputable abbrev Q (X : StepOn 𝕜 n G G') (s : StepState n G G') := X.quad s.B s.q s.V

private theorem cutRange_le (M : ℕ) : (cutRange M : ℝ) ≤ (M : ℝ) / 2 := by
  unfold cutRange
  have h : M / 10 ^ 5 / 10 ≤ M / 2 := by omega
  have h' : 2 * (M / 2) ≤ M := by omega
  have h'' : ((M / 10 ^ 5 / 10 : ℕ) : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast h
  have ht : (2 : ℝ) * (M / 2 : ℕ) ≤ M := by exact_mod_cast h'
  linarith

private theorem zeta_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hu' : 0 < X.u')
    (hs : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side)
    (hp : X.IsPlaced s) (ht : X.IsMarked s A)
    (f : X.T'.bondsIn s.B) (hn : X.Near s.m 6 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)))
    (hf : ¬ X.Near s.m 2 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))) (i : Fin 2) :
    (E X s A).ζ (i, f) = (Q X s).ζ (i, f) := by
  by_cases ho : hasOutput s.m
  · have hn' := near_mono X s (by norm_num : (6 : ℝ) ≤ 14) hn
    have h := ht.output f f.property hn'
    rw [ite_eq_left ho] at h
    have hshort : ‖X.T'.diff s.V f‖ ≤ X.u' := by
      apply not_lt.mp
      intro hlong
      apply hf
      exact mark_near X s _ (h.mpr hlong) 2 (by norm_num)
    have hm := output_mask hg hc hM hR hu' hs ht ho hp hn hf
    unfold EnergyData.ζ EnergyData.Long
    simp only [StepOn.quad, StepOn.energyIn]
    simp [ho, not_lt_of_ge hshort, hm, EnergyData.X']
  · unfold EnergyData.ζ EnergyData.Long
    simp [StepOn.quad, StepOn.energyIn, ho, EnergyData.X']

def liftedRow (h : (Fin 2 × X.edges s.B) ⊕ s.B) : RowOf G ⊕ G' :=
  Sum.map (Prod.map id Subtype.val) Subtype.val h

theorem zw_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hu' : 0 < X.u')
    (hs : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side)
    (hp : X.IsPlaced s) (ht : X.IsMarked s A)
    (h : (Fin 2 × X.edges s.B) ⊕ s.B)
    (hn : X.Near s.m 5 (rowPos X (liftedRow h)))
    (hf : ¬ X.Near s.m (5 / 2) (rowPos X (liftedRow h))) :
    (E X s A).zw h = (Q X s).zw h := by
  unfold EnergyData.zw
  apply sum_congr rfl
  rintro ⟨i, f⟩ _
  change X.ker.isoM (liftedRow h) (i, f.val) • (E X s A).ζ (i, f) =
    X.ker.isoM (liftedRow h) (i, f.val) • (Q X s).ζ (i, f)
  by_cases hzero : X.ker.isoM (liftedRow h) (i, f.val) = 0
  · simp [hzero]
  · have hd := isoM_near hc hzero
    have hcut := cutRange_le X.M
    have hnear : X.Near s.m 6 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)) :=
      near_transfer hn (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
    have hfar : ¬ X.Near s.m 2 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2)) := by
      intro h
      apply hf
      rw [place_symm] at hd
      exact near_transfer h (by linarith)
    rw [zeta_eq hg hc hM hR hu' hs hp ht f hnear hfar i]

theorem row_value {F : Config G' n → ℝ} {N : ℝ} (h : JetAt 8 X.u' F s.V N) :
    |F s.V| ≤ N := by
  let A : Fin 0 → G' → Skew n := fun i => i.elim0
  have hV (z : Fin 0 → ℝ) : rotateSpins A z s.V = s.V := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  have hF : (fun z => F (rotateSpins A z s.V)) = fun _ => F s.V :=
    funext fun z => congrArg F (hV z)
  simpa only [hF, iteratedFDeriv_zero_apply, Real.norm_eq_abs] using
    h.2 0 (Nat.zero_le _) A (fun i => i.elim0)

theorem row_rest_lower {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hM : 20 * (X.g.side : ℝ) ≤ X.M) (hu : 0 < X.u) (hWu : 0 < X.W * X.u)
    {C : ℝ} (hC : A₀ 0 * X.g.side ≤ C) (hD : C * X.u ≤ 1 / 4)
    (hKc : 2 * C + 2 * X.W < X.Kc) {act : Finset (EdgeOf G)}
    (ht : X.markTests s act A ≠ 0) (hp : X.IsPlaced s) (hgood : X.IsGoodAtMarks s)
    {N : ℝ} (hSq : ∀ o : G', let U := wide X.g X.T' X.M 1 {o}
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
      (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
        X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
      ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
        JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V N)
    (h : RowOf G ⊕ G') (hh : h ∈ X.rows s.B s.m) (hn : X.Near s.m 5 (rowPos X h)) :
    -N ≤ X.rowRest s h := by
  have ⟨hsub, hG⟩ := row_wide_good hg.lawful hc hM h hn hp hgood
  have ⟨_, hsmall⟩ := row_chart_support hg hc hM hu hWu hC hD hKc ht hp h hh hn
  have hK : 0 ≤ X.Kc * X.u := by
    have hC' := hD
    have hside := hg.lawful.side_pos
    obtain ⟨_, _, hm, _, _, _, _⟩ := hg.path 0
      ((ObsGrid.mem_block_iff_index hg.lawful _).2 hg.lawful.origin) 0
      ((ObsGrid.mem_block_iff_index hg.lawful _).2 hg.lawful.origin)
    have hc₀ : 0 ≤ C := (Nat.cast_nonneg _).trans (hm.trans hC)
    nlinarith
  have hS : X.IsSmall s (wide X.g X.T' X.M 1 {rowBlock X h}) := by
    intro x hx hx'
    have hh := hsmall x hx'
    have h₁ : (X.Kc * X.u) ^ 2 ≤ (3 * X.Kc * X.u) ^ 2 := by
      apply (sq_le_sq₀ hK (by linarith)).2
      linarith
    exact hh.le.trans h₁
  exact (abs_le.mp (row_value (hSq (rowBlock X h) hsub hG hS
    (fun x _ hx => hsmall x hx) h hh (row_at h)))).1

theorem fine_selected_square (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hc₀ : 0 ≤ X.S.c₀) (hu : 0 < X.u)
    (hu' : 0 < X.u') (hmask : X.S.rStar * Real.log (2 / X.u) ≤ X.M)
    (hs : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side)
    (hp : X.IsPlaced s) (ht : X.IsMarked s A) (e : X.edges s.B)
    (hn : X.Near s.m 5 (X.T.bondPlace e))
    (hf : ¬ X.Near s.m (5 / 2) (X.T.bondPlace e)) :
    (E X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i, e.val))‖ ^ 2 / 2 := by
  have hmask' := fine_mask hg hc hM hR hu hmask hp ht hn hf
  have hm : Sum.inl e.val ∉ s.m := fun h => hf (mark_near X s _ h (5 / 2) (by norm_num))
  have hshort := (ht.fine' e e.property hm (near_mono X s (by norm_num) hn)).trans
    (show X.u / 2 ≤ X.u by linarith)
  have hz (i : Fin 2) : (E X s A).zw (Sum.inl (i, e)) = (Q X s).zw (Sum.inl (i, e)) :=
    zw_eq hg hc hM hR hu' hs hp ht _ hn hf
  have hphys (i : Fin 2) : X.phys s.B s.q s.V (Sum.inl (i, e.val)) =
      (E X s A).X (i, e) - (E X s A).zw (Sum.inl (i, e)) := by
    rw [StepOn.phys, dite_eq_left e.property, hz]
    rfl
  have hnorm : ‖(E X s A).X (0, e)‖ ^ 2 = X.S.c₀ * ‖X.T.diff s.q e‖ ^ 2 := by
    change ‖√X.S.c₀ • X.T.diff s.q e‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hc₀]
  unfold EnergyData.F
  change surrogate X.S.c₀ X.S.dStar X.u ‖X.T.diff s.q e‖ +
      X.T.mask X.S.rStar X.u s.q e * (‖(E X s A).X (1, e)‖ ^ 2 / 2) -
      ∑ i, inner ℝ ((E X s A).zw (Sum.inl (i, e))) ((E X s A).X (i, e)) +
      (∑ i, ‖(E X s A).zw (Sum.inl (i, e))‖ ^ 2) / 2 = _
  rw [surrogate, ite_eq_left hshort, hmask', one_mul]
  simp only [hphys, Fin.sum_univ_two, norm_sub_sq_real]
  rw [real_inner_comm ((E X s A).X (0, e)), real_inner_comm ((E X s A).X (1, e))]
  linarith

theorem block_selected_square (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hu' : 0 < X.u')
    (hs : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side)
    (hp : X.IsPlaced s) (ht : X.IsMarked s A) (Y : s.B)
    (hn : X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)))
    (hf : ¬ X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y))) (hA : A Y = none) :
    (E X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y.val)‖ ^ 2 / 2 := by
  have hz : (E X s A).zw (Sum.inr Y) = (Q X s).zw (Sum.inr Y) :=
    zw_eq hg hc hM hR hu' hs hp ht _ hn hf
  rw [EnergyData.B, StepOn.phys, dite_eq_left Y.property, hz]
  change ‖(s.V Y : Amb n) - X.chosen A s.q Y - (Q X s).zw (Sum.inr Y)‖ ^ 2 / 2 =
    ‖(s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y - (Q X s).zw (Sum.inr Y)‖ ^ 2 / 2
  simp [StepOn.chosen, hA]

theorem fine_assigned_lower {N : ℝ} (hN : 0 ≤ N)
    (hRest : ∀ h ∈ X.rows s.B s.m, X.Near s.m 5 (rowPos X h) → -N ≤ X.rowRest s h)
    (hSquare : ∀ e : X.edges s.B, X.Near s.m 5 (X.T.bondPlace e) →
      ¬ X.Near s.m (5 / 2) (X.T.bondPlace e) →
      (E X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i, e.val))‖ ^ 2 / 2)
    (e : X.edges s.B) :
    let sel := fun h : RowOf G ⊕ G' =>
      if h ∈ X.rows s.B s.m then ‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2 / 2 else 0
    X.within s.m 5 (X.T.bondPlace e) ((E X s A).F e - ∑ i, sel (Sum.inl (i, e.val))) ≥
      X.within s.m (5 / 2) (X.T.bondPlace e) ((E X s A).F e) -
        X.within s.m 5 (X.T.bondPlace e) (2 * N) := by
  intro sel
  by_cases hn : X.Near s.m 5 (X.T.bondPlace e)
  · by_cases hf : X.Near s.m (5 / 2) (X.T.bondPlace e)
    · have hsel (i : Fin 2) : sel (Sum.inl (i, e.val)) = 0 := by
        have hh : Sum.inl (i, e.val) ∉ X.rows s.B s.m := fun h => row_far h hf
        exact ite_eq_right hh
      simp [StepOn.within, hn, hf, hsel]
      linarith
    · have hmem (i : Fin 2) : Sum.inl (i, e.val) ∈ X.rows s.B s.m := by
        exact mem_filter.mpr ⟨mem_disjSum.mpr (Or.inl ⟨(i, e.val), mem_product.mpr
          ⟨mem_univ _, e.property⟩, rfl⟩), hf⟩
      have hsel (i : Fin 2) : sel (Sum.inl (i, e.val)) =
          ‖X.affineAt s (X.coord s.V s.q) (Sum.inl (i, e.val))‖ ^ 2 / 2 :=
        ite_eq_left (hmem i)
      have h₀ := hRest _ (hmem 0) hn
      have h₁ := hRest _ (hmem 1) hn
      rw [StepOn.rowRest] at h₀ h₁
      simp only [StepOn.within, hn, hf, ite_true, ite_false, hSquare e hn hf,
        Fin.sum_univ_two, hsel]
      linarith
  · have hf : ¬ X.Near s.m (5 / 2) (X.T.bondPlace e) :=
      fun hf => hn (near_mono X s (by norm_num) hf)
    simp [StepOn.within, hn, hf]

theorem block_assigned_lower {N : ℝ} (hN : 0 ≤ N)
    (hRest : ∀ h ∈ X.rows s.B s.m, X.Near s.m 5 (rowPos X h) → -N ≤ X.rowRest s h)
    (hSquare : ∀ Y : s.B, X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)) →
      ¬ X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y)) →
      (E X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y.val)‖ ^ 2 / 2)
    (Y : s.B) :
    let sel := fun h : RowOf G ⊕ G' =>
      if h ∈ X.rows s.B s.m then ‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2 / 2 else 0
    X.within s.m 5 (X.g.blockPlace (X.T'.lift Y)) ((E X s A).B Y - sel (Sum.inr Y.val)) ≥
      X.within s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y)) ((E X s A).B Y) -
        X.within s.m 5 (X.g.blockPlace (X.T'.lift Y)) N := by
  intro sel
  by_cases hn : X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))
  · by_cases hf : X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y))
    · have hh : Sum.inr Y.val ∉ X.rows s.B s.m := fun h => row_far h hf
      have hsel : sel (Sum.inr Y.val) = 0 := ite_eq_right hh
      simp [StepOn.within, hn, hf, hsel, hN]
    · have hmem : Sum.inr Y.val ∈ X.rows s.B s.m :=
        mem_filter.mpr ⟨mem_disjSum.mpr (Or.inr ⟨Y.val, Y.property, rfl⟩), hf⟩
      have hsel : sel (Sum.inr Y.val) = ‖X.affineAt s (X.coord s.V s.q) (Sum.inr Y.val)‖ ^ 2 / 2 :=
        ite_eq_left hmem
      have h := hRest _ hmem hn
      rw [StepOn.rowRest] at h
      simp only [StepOn.within, hn, hf, ite_true, ite_false, hSquare Y hn hf, hsel]
      linarith
  · have hf : ¬ X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y)) :=
      fun hf => hn (near_mono X s (by norm_num) hf)
    simp [StepOn.within, hn, hf]

theorem assigned_lower {N : ℝ} (hN : 0 ≤ N)
    (hRest : ∀ h ∈ X.rows s.B s.m, X.Near s.m 5 (rowPos X h) → -N ≤ X.rowRest s h)
    (hFine : ∀ e : X.edges s.B, X.Near s.m 5 (X.T.bondPlace e) →
      ¬ X.Near s.m (5 / 2) (X.T.bondPlace e) →
      (E X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i, e.val))‖ ^ 2 / 2)
    (hBlock : ∀ Y : s.B, X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)) →
      ¬ X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y)) →
      (E X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y.val)‖ ^ 2 / 2) :
    X.unselected s A -
        (2 * N * ((X.edges s.B).filter fun e => X.Near s.m 5 (X.T.bondPlace e)).card +
          N * (s.B.filter fun Y => X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))).card) ≤
      X.assigned s A := by
  have hf := sum_le_sum (s := univ) fun e _ => fine_assigned_lower hN hRest hFine e
  have hb := sum_le_sum (s := univ) fun Y _ => block_assigned_lower hN hRest hBlock Y
  simp only [sum_sub_distrib] at hf hb
  have hsum {ι : Type} (S : Finset ι) (loc : ι → Lattice) (v : ℝ) :
      ∑ x : S, X.within s.m 5 (loc x) v =
        v * (S.filter fun x => X.Near s.m 5 (loc x)).card := by
    rw [ObsWindow.sum_sites S (fun x => X.within s.m 5 (loc x) v)]
    unfold StepOn.within
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum (X.edges s.B) X.T.bondPlace (2 * N)] at hf
  rw [hsum s.B (fun Y => X.g.blockPlace (X.T'.lift Y)) N] at hb
  have hstat : 0 ≤ ∑ h ∈ X.rows s.B s.m, X.within s.m 8 (rowPos X h) (X.rowStat s h) :=
    sum_nonneg fun h _ => by unfold StepOn.within StepOn.rowStat; split <;> positivity
  unfold StepOn.assigned StepOn.unselected
  dsimp only at hf hb ⊢
  linarith

end SigmaModel.MarkedValue
