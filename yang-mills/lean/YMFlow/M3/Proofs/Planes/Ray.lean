module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import YMFlow.Lib.Taylor.Taylor33

/-!
# l.planes, helper: `W` along one direction of finite support

Copied from the M3 proof of l.vertex (`Vertex/ImS.lean`, `Vertex/OneP.lean`, `Vertex/Fdb.lean`, `Vertex/Slice.lean`),
at a general field `U` and up to the order `4` (there: at `U^{(t)}` in transport coordinates, order `3`). For a field `A`
supported in a finite set `S` and `1 ≤ k ≤ 4`, `d^k/ds^k (W(exp(sA)U) - W(U))|₀ = Σ_p D^k(chart_p)(0)[A,…,A]`, the sum
converging absolutely (`iteratedDeriv_diff_smul`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Planes

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The iterated derivative of `u ↦ φ(p + L u)`, `φ` of class `C^j` at `p + L x`. -/
theorem iteratedFDeriv_comp_affine' {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {φ : E → F} {p : E} {j : ℕ} (L : E' →L[ℝ] E) {x : E'} (hφ : ContDiffAt ℝ j φ (p + L x)) :
    iteratedFDeriv ℝ j (fun u => φ (p + L u)) x =
      (iteratedFDeriv ℝ j φ (p + L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U, hUo, hpU, hU⟩ := Lib.Taylor.exists_open_contDiffOn_Data hφ
  set V : Set E := (fun z => p + z) ⁻¹' U
  have hVo : IsOpen V := hUo.preimage (continuous_const.add continuous_id)
  have hψ : ContDiffOn ℝ j (fun z => φ (p + z)) V :=
    hU.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have hxV : L x ∈ V := hpU
  have hW : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right hψ hVo.uniqueDiffOn hW.uniqueDiffOn hxV le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hW hxV, iteratedFDerivWithin_of_isOpen _ hVo hxV,
    iteratedFDeriv_comp_add_left] at key
  exact key

/-- The uniform bound of the terms. -/
def vB (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) (M : ℝ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  ∑ e ∈ S, if e ∈ shiftLinks p.1 p.2 then 2 * (cNorm (W.a p.2) p.2 4).toReal * (1 + M) ^ 4 else 0

theorem summable_vB (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) (M : ℝ) : Summable (vB W S M) := by
  unfold vB
  refine summable_sum fun e _ => ?_
  have := ((Lib.Series.summable_mem_cNorm W e 4).mul_left (2 * (1 + M) ^ 4))
  refine this.congr fun p => ?_
  split_ifs <;> ring

theorem le_vB (W : LocalTerms N c Cj) {S : Finset (Link ℤ)} {M : ℝ} (hM : 0 ≤ M) (p : Pt ℤ × Finset (Link ℤ))
    {e : Link ℤ} (he : e ∈ S) (hp : e ∈ shiftLinks p.1 p.2) :
    2 * (cNorm (W.a p.2) p.2 4).toReal * (1 + M) ^ 4 ≤ vB W S M p := by
  unfold vB
  have h0 : ∀ f ∈ S, 0 ≤ (if f ∈ shiftLinks p.1 p.2 then
      2 * (cNorm (W.a p.2) p.2 4).toReal * (1 + M) ^ 4 else 0) := by
    intro f _
    split_ifs
    · have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 4); positivity
    · exact le_rfl
  have := Finset.single_le_sum h0 he
  rwa [if_pos hp] at this

theorem norm_iteratedFDeriv_phi_le (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) {S : Finset (Link ℤ)}
    {A : Field ℤ (Lie N)} (hA : ∀ e ∉ S, A e = 0) (p : Pt ℤ × Finset (Link ℤ)) (s : ℝ) {k : ℕ} (hk : k ≤ 4) :
    ‖iteratedFDeriv ℝ k (Lib.Series.phi W U A p) s‖ ≤ vB W S (Lib.Misc.massS S A) p := by
  have hM : 0 ≤ Lib.Misc.massS S A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hv0 : 0 ≤ vB W S (Lib.Misc.massS S A) p := by
    unfold vB
    refine Finset.sum_nonneg fun f _ => ?_
    split_ifs
    · have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 4); positivity
    · exact le_rfl
  by_cases hp : ∃ e ∈ S, e ∈ shiftLinks p.1 p.2
  · obtain ⟨e, he, hep⟩ := hp
    refine le_trans ?_ (le_vB W hM p he hep)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hc : 0 ≤ (cNorm (W.a p.2) p.2 4).toReal := ENNReal.toReal_nonneg
    have h1M : 1 ≤ (1 + Lib.Misc.massS S A) ^ 4 := one_le_pow₀ (by linarith)
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [iteratedDeriv_zero]
      unfold Lib.Series.phi
      have h1 := Lib.SUChart.abs_fT_le W p (expMul (s • A) U) 4
      have h2 := Lib.SUChart.abs_fT_le W p U 4
      unfold Lib.Series.fT at h1 h2
      calc _ ≤ |W.a p.2 (translate p.1 (expMul (s • A) U))| + |W.a p.2 (translate p.1 U)| := abs_sub _ _
        _ ≤ 2 * (cNorm (W.a p.2) p.2 4).toReal * 1 := by linarith
        _ ≤ _ := by gcongr
    · rw [Lib.Taylor.iteratedDeriv_phi W U A p s hk1, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ k (chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) (expMul (s • A) U)) 0).le_opNorm
        _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hB := Lib.Misc.norm_BY_le hA (shiftLinks p.1 p.2)
      have h2 : ‖Lib.Series.BY_Image A (shiftLinks p.1 p.2)‖ ^ k ≤ (1 + Lib.Misc.massS S A) ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
          (pow_le_pow_right₀ (by linarith) hk)
      calc _ ≤ (cNorm (W.a p.2) p.2 4).toReal * (1 + Lib.Misc.massS S A) ^ 4 :=
            mul_le_mul (Lib.SUChart.norm_chart_fT_le W p _ hk) h2 (by positivity) hc
        _ ≤ _ := by nlinarith
  · simp only [not_exists, not_and] at hp
    have hz : Lib.Series.phi W U A p = fun _ => 0 := funext (Lib.Misc.phi_eq_zero_of_disjoint W U hA p hp)
    rw [hz]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simpa using hv0
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simpa using hv0

/-- **`d^k/ds^k (W(exp(sA)U) - W(U))|_{s=0} = Σ_p D^k(chart_p)(0)[A,…,A]`** for `1 ≤ k ≤ 4`, the sum converging
absolutely. -/
theorem iteratedDeriv_diff_smul (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) {S : Finset (Link ℤ)}
    {A : Field ℤ (Lie N)} (hA : ∀ e ∉ S, A e = 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 4) :
    iteratedDeriv k (fun s : ℝ => W.diff U (expMul (s • A) U)) 0 =
      ∑' p, iteratedFDeriv ℝ k (chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) U) 0 (fun _ => Lib.Series.BY_Image A (shiftLinks p.1 p.2)) ∧
    Summable fun p =>
      iteratedFDeriv ℝ k (chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) U) 0 (fun _ => Lib.Series.BY_Image A (shiftLinks p.1 p.2)) := by
  set f := fun p => Lib.Series.phi W U A p
  have hf : ∀ p, ContDiff ℝ ((4 : ℕ) : ℕ∞) (f p) := fun p => Lib.Taylor.contDiff_phi_Ward W _ _ p
  have hv : ∀ j : ℕ, (j : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) → Summable (fun p => vB W S (Lib.Misc.massS S A) p) :=
    fun _ _ => summable_vB W S _
  have hb : ∀ (j : ℕ) (p) (x : ℝ), (j : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) →
      ‖iteratedFDeriv ℝ j (f p) x‖ ≤ vB W S (Lib.Misc.massS S A) p :=
    fun j p x hj => norm_iteratedFDeriv_phi_le W _ hA p x (by exact_mod_cast hj)
  have hkN : (k : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) := by exact_mod_cast hk
  have e0 : ∀ p, iteratedDeriv k (f p) 0 =
      iteratedFDeriv ℝ k (chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) U) 0 (fun _ => Lib.Series.BY_Image A (shiftLinks p.1 p.2)) := by
    intro p
    rw [Lib.Taylor.iteratedDeriv_phi _ _ _ p 0 hk1, zero_smul]
    have : expMul (0 : Field ℤ (Lie N)) U = U := by
      funext f; simp [expMul, Lib.SUChart.expSU_zero']
    rw [this]
  have hsum : Summable fun p => iteratedFDeriv ℝ k (f p) 0 :=
    .of_norm_bounded (summable_vB W S _) fun p => hb k p 0 hkN
  have hfun : (fun s : ℝ => W.diff U (expMul (s • A) U)) = fun s => ∑' p, f p s :=
    funext (Lib.Series.diff_eq_tsum_Image W U A)
  refine ⟨?_, ?_⟩
  · rw [hfun, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply hf hv hb hkN,
      ContinuousMultilinearMap.tsum_eval hsum]
    exact tsum_congr fun p => e0 p
  · refine (Summable.of_norm_bounded (summable_vB W S (Lib.Misc.massS S A)) fun p => ?_).congr e0
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb k p 0 hkN

end YMFlow.M3.Proofs.Planes
