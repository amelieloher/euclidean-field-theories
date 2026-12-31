module

public import SigmaModel.Proofs.Exp.MarkedJet.AffinePower
public import SigmaModel.Proofs.Exp.MarkedJet.Geometry

/-! # MarkedJet: a polynomial jet budget for the assigned exponent (L1576) -/

public section

namespace SigmaModel.MarkedJets

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n m : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')
  (A : Fin m → G' → Skew n) (V : Config G' n) (B : ℝ)

private abbrev JP (d : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : (Fin m → ℝ) → W) : Prop := JetPower 8 0 B d f

/-- The finite counts of entries appearing in the assigned exponent. -/
structure AssignedCountBudget : Prop where
  fine : ((X.edges s.B).filter fun e => X.Near s.m 5 (X.T.bondPlace e)).card ≤ B ^ 4
  block : (s.B.filter fun Y => X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))).card ≤ B ^ 4
  coarse : ((X.T'.bondsIn s.B).filter fun f =>
    X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1, f.2))).card ≤ B ^ 4
  plaid : ((X.T'.plaquettesIn s.B).filter fun Y =>
    X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y))).card ≤ B ^ 4
  row : ((X.rows s.B s.m).filter fun h =>
    X.Near s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))).card ≤ B ^ 4

private theorem subtype_filter_card {I : Type} (S : Finset I) (p : I → Prop) :
    ((Finset.univ : Finset S).filter fun x : S => p x).card = (S.filter p).card := by
  have he : ((Finset.univ : Finset S).filter fun x : S => p x).image Subtype.val = S.filter p := by
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨j, hj, hp, rfl⟩
      exact ⟨hj, hp⟩
    · rintro ⟨hi, hp⟩
      exact ⟨i, hi, hp, rfl⟩
  rw [← he, card_image_of_injective _ Subtype.val_injective]

private theorem within_sum_power {I : Type} (S : Finset I) (a : I → Lattice)
    (t : ℝ) (k : ℕ) (f : I → (Fin m → ℝ) → ℝ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ S, JP B k (f i))
    (hcount : ((S.filter fun i => X.Near s.m t (a i)).card : ℝ) ≤ B ^ 4) :
    JP B (4 + k) (fun z => ∑ i ∈ S, X.within s.m t (a i) (f i z)) := by
  have he : (fun z => ∑ i ∈ S, X.within s.m t (a i) (f i z)) =
      fun z => ∑ i ∈ S.filter (fun i => X.Near s.m t (a i)), f i z := by
    funext z
    simp only [StepOn.within, Finset.sum_filter]
  rw [he]
  have h := JetPower.weighted (e := 4) (S.filter (fun i => X.Near s.m t (a i))) f
    (fun _ => (1 : ℝ)) hB (fun i hi => hf i (mem_filter.mp hi).1) (by simpa using hcount)
  simpa using h

private theorem norm_sq_half {d : ℕ} {f : (Fin m → ℝ) → Amb n}
    (hf : JP B d f) (hB : 0 ≤ B) :
    JP B (d + d) (fun z => ‖f z‖ ^ 2 / 2) := by
  have h : JP B (d + d) (fun z => ‖f z‖ ^ 2) := by
    have hh : JP B (d + d) (fun y => inner ℝ (f y) (f y)) :=
      JetPower.bilinear (innerSL ℝ) (norm_innerSL_le ℝ) hf hf hB
    simpa only [real_inner_self_eq_norm_sq] using hh
  have hh := JetPower.const_smul (e := 0) (1 / 2 : ℝ) (by norm_num) h hB
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

variable (hB : 2 ≤ B) (hV : ∀ y : G', JetPower 8 (0 : Fin m → ℝ) B 1
  (fun z : Fin m → ℝ => (rotateSpins A z V y : Amb n)))
variable {C : ℕ → ℝ} (hg : X.g.IsRegular C) (hT : X.T.IsCoarse X.g X.T')
  (hc₀ : |√X.S.c₀| ≤ B) (hk : RegionalKernelBudget X s.B B) (ha : AffineBudget X s B)
  (hcut : ∀ x, JetPower 8 (0 : Fin m → ℝ) B 74
    (fun z => X.cutA (X.turnSq (rotateSpins A z V) s.q x)))

include hB hV hg hT hc₀ hk ha hcut in
private theorem selected_power (h : RowOf G ⊕ G') : JP B 162
    (fun z => if h ∈ X.rows s.B s.m then
      ‖X.affineAt {s with V := rotateSpins A z V} (X.coord (rotateSpins A z V) s.q) h‖ ^ 2 / 2
      else 0) := by
  by_cases hh : h ∈ X.rows s.B s.m
  · simp only [ite_eq_left hh]
    exact norm_sq_half B (affineAt_power X s A V B hB hV hg hT hc₀ hk ha hcut
      4 (fun z => X.coord (rotateSpins A z V) s.q) (coord_power X s A V B hB hV) h)
      (by linarith)
  · simp only [ite_eq_right hh]
    exact JetPower.const _ (by simp; positivity)

include hB hV hg hT hc₀ hk ha hcut in
private theorem stationary_power (h : RowOf G ⊕ G') :
    JP B 180 (fun z => X.rowStat {s with V := rotateSpins A z V} h) := by
  unfold StepOn.rowStat StepOn.resid
  exact norm_sq_half B (affineAt_power X s A V B hB hV hg hT hc₀ hk ha hcut
    88 (fun z x => X.mu {s with V := rotateSpins A z V} x)
    (mu_power X s A V B hB hV hg hT hc₀ hk ha hcut) h) (by linarith)

include hB hV hg hT hc₀ hk ha hcut in
theorem assigned_power (a : G' → Option Lattice) (hm : ¬ hasOutput s.m)
    (hc : |X.S.c₀| ≤ B) (hds : |X.S.dStar| ≤ B) (hu : |X.u| ≤ B)
    (hd : ∀ Y, ‖X.chosen a s.q Y‖ ≤ B) (hcount : AssignedCountBudget X s B) :
    JetPower 8 (0 : Fin m → ℝ) B 188
      (fun z => X.assigned {s with V := rotateSpins A z V} a) := by
  let D := fun z : Fin m → ℝ => X.energyIn s.B false s.q (rotateSpins A z V) (X.chosen a s.q)
  let sel := fun z : Fin m → ℝ => fun h : RowOf G ⊕ G' =>
    if h ∈ X.rows s.B s.m then
      ‖X.affineAt {s with V := rotateSpins A z V} (X.coord (rotateSpins A z V) s.q) h‖ ^ 2 /
        2 else 0
  have hB₀ : 0 ≤ B := by linarith
  have hB₁ : 1 ≤ B := by linarith
  obtain ⟨hF, hBlock, hU, hZ, hN⟩ :=
    regional_energy_power X A V B s.B s.q (X.chosen a s.q) hB hV hc₀ hc hds hu hd hk
  have hsel (h : RowOf G ⊕ G') : JP B 162 (fun z => sel z h) :=
    selected_power X s A V B hB hV hg hT hc₀ hk ha hcut h
  unfold StepOn.assigned
  dsimp only
  simp only [decide_eq_false hm]
  change JP B 188 (fun z : Fin m → ℝ =>
    (∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
      ((D z).F e - ∑ i, sel z (.inl (i, e)))) +
    (∑ Y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift Y))
      ((D z).B Y - sel z (.inr Y))) +
    (∑ f : X.T'.bondsIn s.B, X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
      ((D z).C f + (D z).U f + (D z).Z f + ∑ i, (D z).N (.inl (i, f)))) +
    (∑ Y : X.T'.plaquettesIn s.B, X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1))
      ((D z).N (.inr Y))) +
    ∑ h ∈ X.rows s.B s.m, X.within s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))
      (X.rowStat {s with V := rotateSpins A z V} h))
  have hFine (e : X.edges s.B) : JP B 180 (fun z => (D z).F e - ∑ i, sel z (.inl (i, e))) := by
    have hs := JetPower.weighted (e := 1) Finset.univ (fun i z => sel z (.inl (i, e)))
      (fun _ => (1 : ℝ)) hB₀ (fun i _ => hsel (.inl (i, e))) (by simpa using hB)
    have hh : JP B 163 (fun z => ∑ i, sel z (.inl (i, e))) := by simpa using hs
    exact ((hF e).sub hh hB).mono hB₁ (by decide)
  have hB' (Y : s.B) : JP B 180 (fun z => (D z).B Y - sel z (.inr Y)) :=
    ((hBlock Y).sub (hsel (.inr Y)) hB).mono hB₁ (by decide)
  have hCoarse (f : X.T'.bondsIn s.B) : JP B 180 (fun z =>
      (D z).C f + (D z).U f + (D z).Z f + ∑ i, (D z).N (.inl (i, f))) := by
    have hC : JP B 0 (fun z => (D z).C f) := by
      simp only [D, EnergyData.C, EnergyData.Long, StepOn.energyIn, Bool.false_eq_true,
        false_and, ite_false]
      exact JetPower.const _ (by simp)
    have hs := JetPower.weighted (e := 1) Finset.univ (fun i z => (D z).N (.inl (i, f)))
      (fun _ => (1 : ℝ)) hB₀ (fun i _ => hN (.inl (i, f))) (by simpa using hB)
    have hh : JP B 12 (fun z => ∑ i, (D z).N (.inl (i, f))) := by simpa using hs
    exact (((hC.add (hU f) hB).add (hZ f) hB).add hh hB).mono hB₁ (by decide)
  have hP (Y : X.T'.plaquettesIn s.B) : JP B 180 (fun z => (D z).N (.inr Y)) :=
    (hN (.inr Y)).mono hB₁ (by decide)
  have h₁ : JP B 184 (fun z => ∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
      ((D z).F e - ∑ i, sel z (.inl (i, e)))) :=
    within_sum_power X s B Finset.univ _ _ _ _ hB₀ (fun e _ => hFine e)
      (by rw [subtype_filter_card (X.edges s.B) (fun e => X.Near s.m 5 (X.T.bondPlace e))]
          exact hcount.fine)
  have h₂ : JP B 184 (fun z => ∑ Y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift Y))
      ((D z).B Y - sel z (.inr Y))) :=
    within_sum_power X s B Finset.univ _ _ _ _ hB₀ (fun Y _ => hB' Y)
      (by rw [subtype_filter_card s.B (fun Y => X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)))]
          exact hcount.block)
  have h₃ : JP B 184 (fun z => ∑ f : X.T'.bondsIn s.B,
      X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
        ((D z).C f + (D z).U f + (D z).Z f + ∑ i, (D z).N (.inl (i, f)))) :=
    within_sum_power X s B Finset.univ _ _ _ _ hB₀ (fun f _ => hCoarse f)
      (by rw [subtype_filter_card (X.T'.bondsIn s.B) (fun f =>
          X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1, f.2)))]
          exact hcount.coarse)
  have h₄ : JP B 184 (fun z => ∑ Y : X.T'.plaquettesIn s.B,
      X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1)) ((D z).N (.inr Y))) :=
    within_sum_power X s B Finset.univ _ _ _ _ hB₀ (fun Y _ => hP Y)
      (by rw [subtype_filter_card (X.T'.plaquettesIn s.B) (fun Y =>
          X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y)))]
          exact hcount.plaid)
  have h₅ : JP B 184 (fun z => ∑ h ∈ X.rows s.B s.m,
      X.within s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))
        (X.rowStat {s with V := rotateSpins A z V} h)) :=
    within_sum_power X s B _ _ _ _ _ hB₀
      (fun h _ => stationary_power X s A V B hB hV hg hT hc₀ hk ha hcut h) hcount.row
  exact (((h₁.add h₂ hB).add h₃ hB).add h₄ hB).add h₅ hB

/-- The counts in the assigned exponent follow from the fixed-radius place estimates. -/
theorem assigned_count_budget (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hB : 5 ≤ B) (hM : 100 * ((X.M : ℝ) + 1) ≤ B) (hj : (s.m.card : ℝ) ≤ B) :
    AssignedCountBudget X s B := by
  have hB₀ : 0 ≤ B := by linarith
  have hbase (t : ℝ) (ht : t ≤ 20) :
      (s.m.card : ℝ) * (2 * (⌈2 * (t * X.M) + 2⌉₊ : ℝ) + 1) ^ 2 ≤ B ^ 3 := by
    have hc : ⌈2 * (t * X.M) + 2⌉₊ ≤ 40 * X.M + 2 := by
      apply Nat.ceil_le.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg X.M : (0 : ℝ) ≤ X.M)]
    have hc' : (⌈2 * (t * X.M) + 2⌉₊ : ℝ) ≤ 40 * (X.M : ℝ) + 2 := by exact_mod_cast hc
    have he : 2 * (⌈2 * (t * X.M) + 2⌉₊ : ℝ) + 1 ≤ B := by linarith
    rw [show B ^ 3 = B * B ^ 2 by ring]
    gcongr
  have hf (t : ℝ) (ht : t ≤ 20) :
      (((X.edges s.B).filter fun e => X.Near s.m t (X.T.bondPlace e)).card : ℝ) ≤ 2 * B ^ 3 := by
    unfold StepOn.Near
    refine (fine_bond_near_card X.T X.T' X.g (X.edges s.B) s.m (t * X.M)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbase t ht) zero_le_two
  have hb (t : ℝ) (ht : t ≤ 20) :
      ((s.B.filter fun Y => X.Near s.m t (X.g.blockPlace (X.T'.lift Y))).card : ℝ) ≤ B ^ 3 := by
    unfold StepOn.Near
    exact (block_near_card X.T X.T' X.g hg hc s.B s.m (t * X.M)).trans (hbase t ht)
  have hco :
      (((X.T'.bondsIn s.B).filter fun f =>
        X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.1, f.2))).card : ℝ) ≤ 2 * B ^ 3 := by
    unfold StepOn.Near
    refine (coarse_bond_near_card X.T X.T' X.g hg hc (X.T'.bondsIn s.B) s.m (5 * X.M)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbase 5 (by norm_num)) zero_le_two
  have hpl :
      (((X.T'.plaquettesIn s.B).filter fun Y =>
        X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y))).card : ℝ) ≤ B ^ 3 := by
    unfold StepOn.Near
    exact (plaquette_near_card X.T X.T' X.g hg hc (X.T'.plaquettesIn s.B) s.m
      (5 * X.M)).trans (hbase 5 (by norm_num))
  have hrow :
      (((X.rows s.B s.m).filter fun h =>
        X.Near s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))).card : ℝ) ≤ 5 * B ^ 3 := by
    let S := ((Finset.univ : Finset (Fin 2)) ×ˢ
      (X.edges s.B).filter (fun e => X.Near s.m 8 (X.T.bondPlace e))).disjSum
      (s.B.filter fun Y => X.Near s.m 8 (X.g.blockPlace (X.T'.lift Y)))
    have hsub : (X.rows s.B s.m).filter (fun h =>
        X.Near s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))) ⊆ S := by
      intro h hh
      have hm := Finset.mem_filter.mp hh
      have hrows := (Finset.mem_filter.mp hm.1).1
      cases h with
      | inl ρ =>
        have he : ρ.2 ∈ X.edges s.B := by simpa using hrows
        have hn : X.Near s.m 8 (X.T.bondPlace ρ.2) := hm.2
        simp [S, he, hn]
      | inr Y =>
        have hY : Y ∈ s.B := by simpa using hrows
        have hn : X.Near s.m 8 (X.g.blockPlace (X.T'.lift Y)) := hm.2
        simp [S, hY, hn]
    calc
      _ ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := by
        dsimp [S]
        rw [Finset.card_disjSum, Finset.card_product]
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith [hf 8 (by norm_num), hb 8 (by norm_num)]
  have hb4 : 5 * B ^ 3 ≤ B ^ 4 := by
    rw [show B ^ 4 = B * B ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right hB (pow_nonneg hB₀ 3)
  have h2 : 2 * B ^ 3 ≤ 5 * B ^ 3 := by gcongr; norm_num
  have h1' : B ^ 3 ≤ 5 * B ^ 3 := by nlinarith [pow_nonneg hB₀ 3]
  exact ⟨(hf 5 (by norm_num)).trans (h2.trans hb4),
    (hb 5 (by norm_num)).trans (h1'.trans hb4), hco.trans (h2.trans hb4),
    hpl.trans (h1'.trans hb4), hrow.trans hb4⟩

end SigmaModel.MarkedJets

