module

public import SigmaModel.Proofs.Exp.MarkedValue.Energy
public import SigmaModel.Proofs.Exp.MarkedValue.Counts
public import SigmaModel.Proofs.Exp.MarkedValue.Factor
public import SigmaModel.Proofs.Exp.MarkedValue.Normalization
public import SigmaModel.Proofs.Exp.MarkedValue.Scales

/-!
# Estimate at a fixed step for MarkedValue (L1566–L1576)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
variable {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

private theorem reference_member (X : StepData) (x : Lattice) :
    x ∈ planeBall x (3 * X.range + 3) := by
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    change x i - (⌈(3 : ℝ) * X.range + 3⌉₊ : ℤ) ≤ x i
    omega
  · intro i
    change x i ≤ x i + (⌈(3 : ℝ) * X.range + 3⌉₊ : ℤ)
    omega
  · simp [euclNorm]
    positivity

private theorem normalization_bounds {K Kp D : ℝ} (hn : 1 ≤ n) (hKp : 1 ≤ Kp)
    (hKn : (n : ℝ) * Kp ≤ K)
    (hd : IsSiteDist X.T.dist D) (hd' : IsSiteDist Periods.plane.dist D)
    (hP : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (hP' : IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range) :
    (∀ x : G, |X.nuFree n (X.T.lift x)| ≤ K) ∧
      ∀ x ∈ X.free s.B s.m, |X.nu s.B s.m x| ≤ K := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have hc' : ((n : ℝ) - 1) / 2 ≤ n := by linarith
  have h (v : ℝ) (hv : |v| ≤ Kp) : |((n : ℝ) - 1) / 2 * v| ≤ K := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul hc' hv (abs_nonneg _) (Nat.cast_nonneg _)).trans hKn
  refine ⟨fun x => h _ (window_log_bound hKp hd' hP' (Nat.cast_nonneg _)
    (reference_member X.toStepData _)), fun x hx => h _ (window_log_bound hKp hd hP
      (Nat.cast_nonneg _) hx)⟩

theorem energy_absorb {K Ks Ke D : ℝ} {m : ℕ} (hK : 1 ≤ K) (hKe : 1 ≤ Ke)
    (hKs : 1 ≤ Ks) (hEK : Ke ≤ K) (hSK : Ks ≤ K) (hDK : D * 24 ^ 2 ≤ K)
    (hD : 0 ≤ D) (hd : IsSiteDist X.T.dist D)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hside : (X.g.side : ℝ) ≤ X.M)
    (h : X.toStepData.IsLarge (m + 4) (1000 * K ^ 4))
    (he : Ke⁻¹ * X.u ^ 2 * s.m.card ≤ X.unselected s A)
    (hr : ∀ h ∈ X.rows s.B s.m, X.Near s.m 5 (rowPos X h) →
      -(Ks * X.big ^ m * X.u ^ 4) ≤ X.rowRest s h)
    (hFine : ∀ e : X.edges s.B, X.Near s.m 5 (X.T.bondPlace e) →
      ¬ X.Near s.m (5 / 2) (X.T.bondPlace e) →
      (E X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i, e.val))‖ ^ 2 / 2)
    (hBlock : ∀ Y : s.B, X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)) →
      ¬ X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y)) →
      (E X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y.val)‖ ^ 2 / 2) :
    K⁻¹ / 2 * X.u ^ 2 * s.m.card ≤ X.assigned s A := by
  let N := Ks * X.big ^ m * X.u ^ 4
  let J := K * (X.M : ℝ) ^ 2 * s.m.card
  have hbig : 1 ≤ X.big := h.normal.big
  have hN : 0 ≤ N := by positivity
  have hJ : 0 ≤ J := by positivity
  have hu := h.ratioU.1
  have hMbig : (X.M : ℝ) ≤ X.big := by
    unfold StepData.big
    linarith [h.one_le_p]
  have h₁ := edge_count (s := s) hd hD hg hside (X.edges s.B) (t := 5) (by norm_num)
  have h₂ := block_count (s := s) hd hD hg hc hside s.B (t := 5) (by norm_num)
  have hDK' : D * 24 ^ 2 * (X.M : ℝ) ^ 2 * s.m.card ≤ J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK (sq_nonneg _)) (Nat.cast_nonneg _)
  have h₁' : (((X.edges s.B).filter fun e => X.Near s.m 5 (X.T.bondPlace e)).card : ℝ) ≤ 2 * J := by
    linarith
  have h₂' : ((s.B.filter fun Y => X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))).card : ℝ) ≤ J :=
    h₂.trans hDK'
  have henergy := assigned_lower hN hr hFine hBlock
  have herror : 5 * N * J ≤ K⁻¹ / 2 * X.u ^ 2 * s.m.card := by
    calc
      _ ≤ 5 * (K * X.big ^ m * X.u ^ 4) * J := by
        dsimp [N]
        gcongr
      _ ≤ 5 * (K * X.big ^ m * X.u ^ 4) * (K * X.big ^ 2 * s.m.card) := by
        dsimp [J]
        gcongr
      _ = (5 * K ^ 2 * X.big ^ (m + 2) * X.u ^ 2) * (X.u ^ 2 * s.m.card) := by
        rw [pow_add]
        ring
      _ ≤ (1 / (2 * K)) * (X.u ^ 2 * s.m.card) :=
        mul_le_mul_of_nonneg_right (square_absorb hK h) (by positivity)
      _ = _ := by ring
  have he' : K⁻¹ * X.u ^ 2 * s.m.card ≤ X.unselected s A :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hKe)).mpr hEK)
      (sq_nonneg _)) (Nat.cast_nonneg _)).trans he
  have hf' := mul_le_mul_of_nonneg_left h₁' (by positivity : 0 ≤ 2 * N)
  have hb' := mul_le_mul_of_nonneg_left h₂' hN
  change X.unselected s A -
    (2 * N * (((X.edges s.B).filter fun e => X.Near s.m 5 (X.T.bondPlace e)).card : ℝ) +
      N * ((s.B.filter fun Y => X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))).card : ℝ)) ≤
        X.assigned s A at henergy
  linarith

theorem step_bound {K Ke Ks Kp D C : ℝ} {m : ℕ}
    (hn : 3 ≤ n) (hK : 1 ≤ K) (hKe : 1 ≤ Ke) (hKs : 1 ≤ Ks) (hKp : 1 ≤ Kp)
    (hEK : Ke ≤ K) (hSK : Ks ≤ K) (hKn : (n : ℝ) * Kp ≤ K)
    (hDK : D * 24 ^ 2 ≤ K) (hD : 0 ≤ D)
    (hvolK : volumeConst n ≤ K) (hCK : C ≤ K) (hC₀ : 0 ≤ C)
    (hKcK : X.Kc ≤ K) (hKc : 2 * C + 2 * X.W < X.Kc) (hW : 0 < X.W)
    (hsideK : (X.g.side : ℝ) ≤ K) (hRK : X.S.rStar ≤ K) (hR : 0 < X.S.rStar)
    (hc₀ : 0 ≤ X.S.c₀) {A₀ : ℕ → ℝ}
    (hg : X.g.IsRegular A₀) (hC : A₀ 0 * X.g.side ≤ C)
    (hc : X.T.IsCoarse X.g X.T') (hd : IsSiteDist X.T.dist D)
    (hd' : IsSiteDist Periods.plane.dist D)
    (hP : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (hP' : IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (h : X.toStepData.IsLarge (m + 4) (1000 * K ^ 4))
    (hlog : Real.log X.b ≤ X.M + 2)
    (hE : X.IsMarked s A → Ke⁻¹ * X.u ^ 2 * s.m.card ≤ X.unselected s A)
    (hSq : ∀ o : G', let U := wide X.g X.T' X.M 1 {o}
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
      (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
        X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
      ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
        JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V (Ks * X.big ^ m * X.u ^ 4))
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) (hp : X.IsPlaced s)
    (hgood : X.IsGoodAtMarks s)
    (hout : hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) :
    |X.marked s act A| ≤ Real.exp (-X.p ^ 2 / (16 * K) * s.m.card) := by
  by_cases ht : X.markTests s act A = 0
  · simp [StepOn.marked, ht, Real.exp_nonneg]
  have hu := h.ratioU.1
  have hu' := hu.trans_le h.ratioU.2.1
  have hWu := mul_pos hW hu
  have hM : 20 * (X.g.side : ℝ) ≤ X.M :=
    (mul_le_mul_of_nonneg_left hsideK (by norm_num)).trans (range_large hK h)
  have hside : (X.g.side : ℝ) ≤ X.M := by linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  have hD' : C * X.u ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hCK hu.le).trans (u_small hK h)
  have hKu : 0 < X.Kc * X.u := mul_pos (by linarith) hu
  have hsmall : X.Kc * X.u ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hKcK hu.le).trans (u_small hK h)
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have hbig := h.normal.big
  have hm := mask_large hK h hR.le hRK hsideK hg.lawful.side_pos
  have hmarked := is_marked hg hc hside hu hWu hA hp hgood hout ht
  have hr := row_rest_lower hg hc hM hu hWu hC hD' hKc ht hp hgood hSq
  have hFine := fine_selected_square hg.lawful hc hside hR hc₀ hu hu' hm.1 hm.2 hp hmarked
  have hBlock (Y : s.B) (hn : X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)))
      (hf : ¬ X.Near s.m (5 / 2) (X.g.blockPlace (X.T'.lift Y))) :=
      block_selected_square hg.lawful hc hside hR hu' hm.2 hp hmarked Y hn hf (by
        have hmem : Sum.inr Y.val ∈ X.rows s.B s.m :=
          mem_filter.mpr ⟨mem_disjSum.mpr (Or.inr ⟨Y.val, Y.property, rfl⟩), hf⟩
        have hh := (row_chart_support hg hc hM hu hWu hC hD' hKc ht hp _ hmem hn).1
        apply hh Y
        apply (wide_mem_iff hg.lawful hc X.M 1 (by norm_num) _ _).mpr
        have hh' : Y.val = rowBlock X (Sum.inr Y.val) := row_at (X := X) (Sum.inr Y.val)
        rw [← hh']
        refine (place_bound_zero X.T _ _).trans ?_
        simp [euclNorm]
        positivity)
  have henergy := energy_absorb hK hKe hKs hEK hSK hDK hD hd hg.lawful hc hside h
    (hE hmarked) hr hFine hBlock
  obtain ⟨hconst, hwin⟩ := normalization_bounds (s := s) (by omega) hKp hKn hd hd' hP hP'
  let J := K * (X.M : ℝ) ^ 2 * s.m.card
  let B := volumeConst n * (1 + (X.M : ℝ))
  have hcount (S : Finset G) (t : ℝ) (ht : t ≤ 20) :
      ((S.filter fun x => X.Near s.m t (X.T.sitePlace x)).card : ℝ) ≤ J :=
    (site_count (s := s) hd hD hg.lawful hside S ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK (sq_nonneg _))
        (Nat.cast_nonneg _))
  have hf : ((X.fixed s.B s.m).card : ℝ) ≤ J :=
    hcount (X.sites s.B) 3 (by norm_num)
  have hvol := log_gaussVol_bound (by omega : 1 ≤ n) h.normal.strength (Nat.cast_nonneg _) hlog
  have hB : 0 ≤ B := mul_nonneg (volumeConst_pos n).le (by positivity)
  have hfactor := factor_bound (act := act) hg hA hKu hsmall hb (by omega) hB (zero_le_one.trans hK)
    hvol hconst hwin hf (hcount _ 4 (by norm_num)) (hcount _ 14 (by norm_num))
  refine hfactor.trans (Real.exp_le_exp.mpr ?_)
  have hM₁ : (1 : ℝ) ≤ X.M := by linarith [range_large hK h]
  have hBK : B ≤ K * (1 + (X.M : ℝ)) := mul_le_mul_of_nonneg_right hvolK (by positivity)
  have hcost : (B + 3 * K + 1) * J ≤ X.p ^ 2 / (16 * K) * s.m.card := by
    have h₁ : B + 3 * K + 1 ≤ 10 * K * (X.M : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hM₁)]
    calc
      _ ≤ (10 * K * X.M) * J := mul_le_mul_of_nonneg_right h₁ (by dsimp [J]; positivity)
      _ = (10 * K ^ 2 * (X.M : ℝ) ^ 3) * s.m.card := by dsimp [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (volume_absorb hK h) (Nat.cast_nonneg _)
  have he₁ := mul_le_mul_of_nonneg_left henergy hb.le
  have he₂ := mul_le_mul_of_nonneg_right (strength_gain h)
    (show 0 ≤ K⁻¹ / 8 * s.m.card by positivity)
  have he₃ : X.p ^ 2 / (8 * K) * s.m.card ≤ X.b * X.assigned s A := by
    calc
      _ = X.p ^ 2 * (K⁻¹ / 8 * s.m.card) := by ring
      _ ≤ _ := he₂
      _ = X.b * (K⁻¹ / 2 * X.u ^ 2 * s.m.card) := by ring
      _ ≤ _ := he₁
  have he₄ : X.p ^ 2 / (8 * K) * s.m.card = 2 * (X.p ^ 2 / (16 * K) * s.m.card) := by ring
  rw [he₄] at he₃
  change -X.b * X.assigned s A + (B + 3 * K + 1) * J ≤ _
  rw [neg_div, neg_mul]
  linarith only [he₃, hcost]

end SigmaModel.MarkedValue
