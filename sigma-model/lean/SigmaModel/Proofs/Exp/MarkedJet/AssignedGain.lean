module

public import SigmaModel.Proofs.Exp.MarkedValue.StepBound

/-! # MarkedJet: the assigned energy and bare normalization (L1566–L1576) -/

public section

namespace SigmaModel.MarkedJets

open Classical Finset MarkedValue
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
variable {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

/-- The energy lower bound used before multiplying by the profile factors. -/
theorem assigned_gain {K Ke Ks D C : ℝ} {m : ℕ}
    (hK : 1 ≤ K) (hKe : 1 ≤ Ke) (hKs : 1 ≤ Ks)
    (hEK : Ke ≤ K) (hSK : Ks ≤ K) (hDK : D * 24 ^ 2 ≤ K) (hD : 0 ≤ D)
    (hCK : C ≤ K) (_hKcK : X.Kc ≤ K) (hKc : 2 * C + 2 * X.W < X.Kc) (hW : 0 < X.W)
    (hsideK : (X.g.side : ℝ) ≤ K) (hRK : X.S.rStar ≤ K) (hR : 0 < X.S.rStar)
    (hc₀ : 0 ≤ X.S.c₀) {A₀ : ℕ → ℝ}
    (hg : X.g.IsRegular A₀) (hC : A₀ 0 * X.g.side ≤ C)
    (hc : X.T.IsCoarse X.g X.T') (hd : IsSiteDist X.T.dist D)
    (h : X.toStepData.IsLarge (m + 4) (1000 * K ^ 4))
    (hE : X.IsMarked s A → Ke⁻¹ * X.u ^ 2 * s.m.card ≤ X.unselected s A)
    (hSq : ∀ o : G', let U := wide X.g X.T' X.M 1 {o}
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
      (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
        X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
      ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
        JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V (Ks * X.big ^ m * X.u ^ 4))
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) (hp : X.IsPlaced s)
    (hgood : X.IsGoodAtMarks s)
    (hout : hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k)))
    (ht : X.markTests s act A ≠ 0) :
    K⁻¹ / 2 * X.u ^ 2 * s.m.card ≤ X.assigned s A := by
  have hu := h.ratioU.1
  have hu' := hu.trans_le h.ratioU.2.1
  have hWu := mul_pos hW hu
  have hM : 20 * (X.g.side : ℝ) ≤ X.M :=
    (mul_le_mul_of_nonneg_left hsideK (by norm_num)).trans (range_large hK h)
  have hside : (X.g.side : ℝ) ≤ X.M := by linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  have hD' : C * X.u ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hCK hu.le).trans (u_small hK h)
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
  exact energy_absorb hK hKe hKs hEK hSK hDK hD hd hg.lawful hc hside h
    (hE hmarked) hr hFine hBlock

/-- The scalar logarithm in the exponential of the compulsory factor. -/
@[expose] noncomputable def markedExponent (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (A : G' → Option Lattice) : ℝ :=
    -X.b * X.assigned s A - ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
      ∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
        (X.nu s.B s.m x - X.nuFree n (X.T.lift x))

/-- The exponential envelope before multiplying by the profile and chart cutoffs.
The factor exp of the chart count allows an upper bound exp 1 per chart. -/
theorem bare_factor_bound {K B V J : ℝ}
    (hb : 0 < X.b) (hn : 0 < n) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hvol : -Real.log (gaussVol n X.b) ≤ B)
    (hconst : ∀ x, |X.nuFree n (X.T.lift x)| ≤ V)
    (hwin : ∀ x ∈ X.free s.B s.m, |X.nu s.B s.m x| ≤ V)
    (hf : ((X.fixed s.B s.m).card : ℝ) ≤ J)
    (h4 : (((X.free s.B s.m).filter fun x => X.Near s.m 4 (X.T.sitePlace x)).card : ℝ) ≤ J)
    (h14 : (((X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x)).card : ℝ) ≤ J)
    (he : X.p ^ 2 / (8 * K) * s.m.card ≤ X.b * X.assigned s A)
    (hc : (B + 3 * V + 1) * J ≤ X.p ^ 2 / (16 * K) * s.m.card) :
    (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card * Real.exp (markedExponent X s A) *
      Real.exp (((X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x)).card) ≤
        Real.exp (-X.p ^ 2 / (16 * K) * s.m.card) := by
  have hvol' : (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card ≤ Real.exp (B * J) := by
    have hp := gaussVol_pos hn hb
    rw [← Real.exp_log (inv_pos.mpr hp), ← Real.exp_nat_mul, Real.log_inv]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ((X.fixed s.B s.m).card : ℝ) * B :=
        mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_comm B J]; exact mul_le_mul_of_nonneg_right hf hB
  have hv₁ : -(∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x)) ≤ V * J := by
    rw [← sum_neg_distrib]
    calc
      _ ≤ ∑ _x ∈ X.fixed s.B s.m, V :=
        sum_le_sum fun x _ => by linarith [(abs_le.mp (hconst x)).1]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm V J]
        exact mul_le_mul_of_nonneg_right hf hV
  have hv₂ : (∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
      (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) ≤ 2 * V * J := by
    unfold StepOn.within
    rw [← sum_filter]
    calc
      _ ≤ ∑ _x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 4 (X.T.sitePlace x)), 2 * V :=
        sum_le_sum fun x hx => by
          linarith [(abs_le.mp (hwin x (mem_filter.mp hx).1)).2, (abs_le.mp (hconst x)).1]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm (2 * V) J]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hexp : Real.exp (markedExponent X s A) ≤
      Real.exp (-X.b * X.assigned s A + 3 * V * J) := by
    apply Real.exp_le_exp.mpr
    unfold markedExponent
    linarith
  refine (mul_le_mul (mul_le_mul hvol' hexp (Real.exp_pos _).le (Real.exp_pos _).le)
    (Real.exp_le_exp.mpr h14) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hE : X.p ^ 2 / (8 * K) * s.m.card = 2 * (X.p ^ 2 / (16 * K) * s.m.card) := by ring
  rw [hE] at he
  rw [neg_div, neg_mul]
  nlinarith only [he, hc]

end SigmaModel.MarkedJets
