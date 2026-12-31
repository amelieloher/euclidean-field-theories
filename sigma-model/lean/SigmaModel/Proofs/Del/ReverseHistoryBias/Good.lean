module

public import SigmaModel.Statements.Del.ReverseBias
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import SigmaModel.Proofs.Del.ReverseHistoryBias.Covariance
import SigmaModel.Proofs.Del.ReverseHistoryBias.Density
import SigmaModel.Proofs.Del.ReverseHistoryBias.Moves
import SigmaModel.Proofs.Del.ReverseHistoryBias.Target
import SigmaModel.Proofs.Hist.InverseEnergy.Collections

/-!
# The two restricted densities have decaying deletion differences
(for `DelReverseHistoryBias`), P2:L3812–3815. For almost every residual field both densities are
bounded almost surely, and their deletion differences far from `o` vanish (at `V`) or decay
(at `V'`).
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open MeasureTheory ProbabilityTheory Compact Hist Stiff Grad Del

variable {g : Grid} [LinearOrder g.TestLabel] {D : ConditionalData g 2}
  {p : StepData g.X g.Y g.Y g.TestLabel 3}

/-- A deletion of a history which avoids `F` does not change the restriction. -/
private theorem cut_erase (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (q : Config g.X 3) {γ : p.Collection} {j : g.TestLabel} {w : p.Word}
    (hj : γ j = Sum.inr w) (hw : Disjoint w.sites F) :
    DelJointCut p F S χ v (q, γ) = DelJointCut p F S χ v (q, Collection.erase γ j) := by
  have h : (∀ a ∈ memberList γ, Disjoint a.sites F) ↔
      ∀ a ∈ memberList (Collection.erase γ j), Disjoint a.sites F := by
    have mem : ∀ (δ : p.Collection) (a : p.Word), a ∈ memberList δ ↔ ∃ k, δ k = Sum.inr a :=
      fun _ _ => HistoryInverseEnergy.mem_memberList_iff
    constructor
    · intro h a ha
      obtain ⟨k, hk⟩ := (mem _ _).1 ha
      by_cases hkj : k = j
      · subst hkj
        rw [erase_apply_self] at hk
        exact (Sum.inl_ne_inr hk).elim
      · rw [erase_apply_of_ne _ hkj] at hk
        exact h a ((mem _ _).2 ⟨k, hk⟩)
    · intro h a ha
      obtain ⟨k, hk⟩ := (mem _ _).1 ha
      by_cases hkj : k = j
      · subst hkj
        rw [hj] at hk
        rw [← Sum.inr.inj hk]
        exact hw
      · refine h a ((mem _ _).2 ⟨k, ?_⟩)
        rwa [erase_apply_of_ne _ hkj]
  unfold DelJointCut
  by_cases hc : ∀ a ∈ memberList γ, Disjoint a.sites F
  · rw [ite_eq_left hc, ite_eq_left (h.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt h.2 hc)]

omit [LinearOrder g.TestLabel] in
/-- The graph distance in a coordinate square is at most twice its radius. -/
private theorem dist_le_of_mem_ball {o x : g.Y} {r : ℕ} (h : x ∈ ball o r) :
    siteDist o x ≤ 2 * r := by
  unfold ball square at h
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
  rw [Finset.mem_range] at ha hb
  have key : ∀ (c : ZMod g.coarse) (k : ℕ), k < 2 * r + 1 →
      (c - (c - (r : ZMod g.coarse) + (k : ZMod g.coarse))).valMinAbs.natAbs ≤ r := by
    intro c k hk
    have e : c - (c - (r : ZMod g.coarse) + (k : ZMod g.coarse)) =
        (((r : ℤ) - k : ℤ) : ZMod g.coarse) := by
      push_cast
      ring
    rw [e]
    have := ZMod.natAbs_min_of_le_div_two g.coarse _ ((r : ℤ) - k) (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)
    omega
  have h1 := key o.1 a ha
  have h2 := key o.2 b hb
  unfold siteDist
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

omit [LinearOrder g.TestLabel] in
private theorem disjoint_of_far {F : Finset g.Y} {o : g.Y} {radius N : ℕ}
    (hF : F ⊆ ball o radius) (hN : 2 * radius ≤ N) {A : Finset g.Y}
    (hA : N < setDistance {o} A) : Disjoint A F := by
  refine Finset.disjoint_left.2 fun x hx hxF => ?_
  have h1 := setDistance_le (o := o) hx
  have h2 := dist_le_of_mem_ball (hF hxF)
  omega

/-- The source density at `V`: its deletion differences vanish far from `o`. -/
theorem source_good {V : Config g.Y 3} {F : Finset g.Y} {S : Config g.X 3}
    {χ : PassProfile (1/2) 1} {v : ℝ} {o : g.Y} {radius s₀ : ℕ} (hF : F ⊆ ball o radius)
    (hout : ∀ᵐ q ∂compactResidual D V, (q, V) ∈ p.output) (hsub : p.output ⊆ p.chart)
    (hZ : 1/2 ≤ ∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V)
    {M Δ α : ℝ} (hM : 2 ≤ M) (hΔ : 0 ≤ Δ) :
    ∀ᵐ q ∂compactResidual D V, (q, V) ∈ p.chart ∧
      (∀ᵐ γ ∂p.π ∅ (q, V), 0 ≤ DelSourceDensity D p V F S χ v (q, γ) ∧
        DelSourceDensity D p V F S χ v (q, γ) ≤ M) ∧
      ∀ᵐ γ ∂p.π ∅ (q, V), ∀ j w, γ j = Sum.inr w →
        2 * radius + s₀ + 1 < setDistance {o} w.sites →
        |DelSourceDensity D p V F S χ v (q, γ) -
            DelSourceDensity D p V F S χ v (q, Collection.erase γ j)| ≤
          Δ * Real.exp (-α * ((setDistance {o} w.sites : ℝ) - ((2 * radius + 1 : ℕ) : ℝ))) := by
  have hZ0 : 0 < ∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V :=
    lt_of_lt_of_le (by norm_num) hZ
  have hbd : ∀ z, 0 ≤ DelSourceDensity D p V F S χ v z ∧
      DelSourceDensity D p V F S χ v z ≤ M := by
    intro z
    have h := cut_bounds (p := p) F S χ v z
    refine ⟨div_nonneg h.1 hZ0.le, le_trans ?_ hM⟩
    unfold DelSourceDensity
    rw [div_le_iff₀ hZ0]
    linarith [h.2]
  filter_upwards [hout] with q hq
  refine ⟨hsub hq, .of_forall fun γ => hbd _, .of_forall fun γ j w hj hfar => ?_⟩
  have he : DelSourceDensity D p V F S χ v (q, γ) =
      DelSourceDensity D p V F S χ v (q, Collection.erase γ j) := by
    unfold DelSourceDensity
    rw [cut_erase F S χ v q hj (disjoint_of_far hF (by omega) hfar)]
  rw [he, sub_self, abs_zero]
  positivity

/-- The transported density at `V'`: it is bounded on its support and its deletion differences
far from `o` decay with e.clk.inc. -/
theorem target_good (hg : g.Legal) {tests : Tests} (h1 : D.tests = tests) {θ : ℝ}
    {alloc : Allocation g}
    (hobs : ObservationStep g p D.φ tests D.incoming.U D.centres θ alloc)
    {C c₀ cPath α : ℝ} {P s₀ : ℕ} (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath)
    (hRules : RuleProperties p C P c₀ cPath) (hSmooth : RuleSmooth p C P)
    (hInc : Incoming p C P α s₀) (h2 : D.b = p.b)
    {Sstar : Config g.Y 3 → Config g.X 3} {V V' : Config g.Y 3} {P₀ F : Finset g.Y}
    {eps v : ℝ} {χ : PassProfile (1/2) 1} {T : Config g.X 3 ≃ Config g.X 3}
    {a₀ : ℝ} (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    {o : g.Y} {radius : ℕ} (hPF : P₀ ⊆ F) (hF : F ⊆ ball o radius)
    (hZ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V)
    (K : Kernel (Config g.X 3) p.Collection) [IsSFiniteKernel K]
    (hK : ∀ q, K q = p.π ∅ (q, V'))
    (hJ : DelJointDraw D p V' = compactResidual D V' ⊗ₘ K)
    [SFinite (compactResidual D V')]
    (hout : ∀ᵐ q ∂compactResidual D V', (q, V') ∈ p.output) (hsub : p.output ⊆ p.chart)
    (hsupp : ∀ᵐ z ∂DelJointDraw D p V', (z.1, V') ∈ p.output ∧ p.active ∅ (z.1, V') z.2)
    (htarget : ∀ᵐ y ∂DelJointDraw D p V',
      0 < DelJointCut p F (Sstar V) χ v (T.symm y.1, y.2) →
        ((T.symm y.1, V) ∈ p.output ∧ p.active ∅ (T.symm y.1, V) y.2) ∧
        (Collection.undo y.2 (y.1, V')).1 = T (Collection.undo y.2 (T.symm y.1, V)).1 ∧
        DelTargetDensity D p V V' F (Sstar V) χ v T a₀ y ≤ 2 * Real.exp (D.b * eps / 16))
    {np : ℝ} (hnp : (P₀.card : ℝ) ≤ np) {M : ℝ} (hM : M = 2 * Real.exp (p.b * eps / 16)) :
    ∀ᵐ q ∂compactResidual D V', (q, V') ∈ p.chart ∧
      (∀ᵐ γ ∂p.π ∅ (q, V'), 0 ≤ DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q, γ) ∧
        DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q, γ) ≤ M) ∧
      ∀ᵐ γ ∂p.π ∅ (q, V'), ∀ j w, γ j = Sum.inr w →
        2 * radius + s₀ + 1 < setDistance {o} w.sites →
        |DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q, γ) -
            DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q, Collection.erase γ j)| ≤
          M * p.b * (C * p.b ^ P * np) *
            Real.exp (-α * ((setDistance {o} w.sites : ℝ) - ((2 * radius + 1 : ℕ) : ℝ))) := by
  have hb0 : 0 ≤ p.b := by linarith [hRules.positive.2.1]
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hrot := htr.2.2.2.2.1
  set ρ₁ := DelTargetDensity D p V V' F (Sstar V) χ v T a₀ with hρ₁
  set inc := DelTransportIncrement D p V V' T with hinc
  set ψ₀ := DelJointCut p F (Sstar V) χ v with hψ
  set Z₀ := ∫ z, ψ₀ z ∂DelJointDraw D p V with hZ₀
  have hψ0 : ∀ z, 0 ≤ ψ₀ z := fun z => (cut_bounds _ _ _ _ z).1
  have hZ0 : 0 < Z₀ := lt_of_lt_of_le (by norm_num) hZ
  have hρval : ∀ z, ρ₁ z = ψ₀ (T.symm z.1, z.2) *
      Real.exp (a₀ + D.b * inc (T.symm z.1, z.2)) / Z₀ := fun z => rfl
  have hρ0 : ∀ z, 0 ≤ ρ₁ z := fun z => by
    rw [hρval]
    exact div_nonneg (mul_nonneg (hψ0 _) (Real.exp_pos _).le) hZ0.le
  have hTid : ∀ (z : Config g.X 3) (x : g.X), g.index x ∉ P₀ → T z x = z x := by
    intro z x hx
    have h := hrot x
    rw [ite_eq_right hx] at h
    exact h z
  have hall := hsupp.and htarget
  rw [hJ] at hall
  filter_upwards [hout, Measure.ae_ae_of_ae_compProd hall] with q hq hq'
  have hqc := hsub hq
  rw [hK] at hq'
  -- the good collections at `q`
  set Good : p.Collection → Prop := fun γ => p.active ∅ (q, V') γ ∧
    (0 < ψ₀ (T.symm q, γ) → p.active ∅ (T.symm q, V) γ ∧
      (Collection.undo γ (q, V')).1 = T (Collection.undo γ (T.symm q, V)).1 ∧
      ρ₁ (q, γ) ≤ M) with hGood
  have hgood : ∀ᵐ γ ∂p.π ∅ (q, V'), Good γ := by
    filter_upwards [hq'] with γ h
    refine ⟨h.1.2, fun hpos => ?_⟩
    have h' := h.2 hpos
    refine ⟨h'.1.2, h'.2.1, ?_⟩
    rw [hM, ← h2]
    exact h'.2.2
  have hle : ∀ γ, Good γ → ρ₁ (q, γ) ≤ M := by
    intro γ h
    rcases (hψ0 (T.symm q, γ)).eq_or_lt with h0 | hpos
    · rw [hρval, ← h0, zero_mul, zero_div]
      exact hM0
    · exact (h.2 hpos).2.2
  have herase := ae_erase (le_refl 3) hC hc hcP hg.1 hRules hSmooth hqc hgood
  refine ⟨hqc, hgood.mono fun γ h => ⟨hρ0 _, hle γ h⟩, ?_⟩
  filter_upwards [hgood, herase] with γ hγ hγe j w hj hfar
  have hγ' := hγe j w hj
  have hcut : ψ₀ (T.symm q, γ) = ψ₀ (T.symm q, Collection.erase γ j) :=
    cut_erase F (Sstar V) χ v (T.symm q) hj (disjoint_of_far hF (by omega) hfar)
  rcases (hψ0 (T.symm q, γ)).eq_or_lt with h0 | hpos
  · have hC0 : 0 ≤ C := by linarith
    have hnp0 : 0 ≤ np := le_trans (Nat.cast_nonneg _) hnp
    rw [hρval, hρval]
    dsimp only
    rw [← hcut, ← h0]
    simp only [zero_mul, zero_div, sub_self, abs_zero]
    positivity
  obtain ⟨hact, hcomm, -⟩ := hγ.2 hpos
  obtain ⟨hact', hcomm', -⟩ := hγ'.2 (hcut ▸ hpos)
  have hinc_le := inc_erase_le (D := D) (V := V) (V' := V') (np := np) (ρ := 2 * radius) hg h1
    hobs hC hc hcP hRules hSmooth hInc hTid (o := o)
    (fun y hy => dist_le_of_mem_ball (hF (hPF hy))) hnp hj hfar hγ.1 hact hcomm hγ'.1 hact' hcomm'
  have hv2 : ρ₁ (q, Collection.erase γ j) = ψ₀ (T.symm q, γ) *
      Real.exp (a₀ + D.b * inc (T.symm q, Collection.erase γ j)) / Z₀ := by
    rw [hρval]
    dsimp only
    rw [← hcut]
  have hle2 := hle _ hγ'
  rw [hv2] at hle2
  rw [hv2]
  refine (abs_ratio_sub_le (M := M) hpos.le hZ0 (hle γ hγ) hle2).trans ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, h2, abs_of_nonneg hb0]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinc_le hb0) hM0).trans_eq ?_
  ring

end SigmaModel.DelReverseHistoryBias
