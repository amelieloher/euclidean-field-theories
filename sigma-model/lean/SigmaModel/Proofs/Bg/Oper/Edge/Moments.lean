module

public import SigmaModel.Statements.Bg.Oper.Edge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# EdgeCauchySchwarz, EdgeMoments, and EdgeDenseBound

Positive transfer moments and dense-test bounds (L6573–L6578, L6606–L6616).
-/

public section

open Filter RCLike
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

universe u v

section Operators

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private theorem positivePow {T : E →L[𝕜] E} (hT : T.IsPositive) :
    ∀ j : ℕ, (T ^ j).IsPositive
  | 0 => by simp [ContinuousLinearMap.isPositive_one]
  | 1 => by simp [hT]
  | j + 2 => by
    have h := (positivePow hT j).adjoint_conj T
    have hs : T.adjoint = T := hT.isSelfAdjoint.star_eq
    change (T.adjoint * (T ^ j * T)).IsPositive at h
    rw [hs, ← pow_succ, ← pow_succ'] at h
    exact h

omit [CompleteSpace E] in
private theorem positiveCauchySchwarz {A : E →L[𝕜] E} (hA : A.IsPositive) (F G : E) :
    ‖⟪F, A G⟫_𝕜‖ ^ 2 ≤ re ⟪F, A F⟫_𝕜 * re ⟪G, A G⟫_𝕜 := by
  let c : PreInnerProductSpace.Core 𝕜 E :=
    { inner := fun x y => ⟪x, A y⟫_𝕜
      conj_inner_symm := fun x y => by
        rw [inner_conj_symm, hA.inner_left_eq_inner_right]
      re_inner_nonneg := hA.re_inner_nonneg_right
      add_left := fun x y z => inner_add_left x y (A z)
      smul_left := fun x y r => inner_smul_left x (A y) r }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le 𝕜 E _ _ _ c F G
  change ‖⟪F, A G⟫_𝕜‖ * ‖⟪G, A F⟫_𝕜‖ ≤ re ⟪F, A F⟫_𝕜 * re ⟪G, A G⟫_𝕜 at h
  rw [← hA.inner_left_eq_inner_right G F, ← norm_inner_symm F (A G)] at h
  simpa only [pow_two] using h

private theorem edgeCauchySchwarz : EdgeCauchySchwarz.Stmt.{u, v} := by
  intro 𝕜 _ E _ _ _ T hT _ j F G
  exact positiveCauchySchwarz (positivePow hT j) F G

theorem EdgeCauchySchwarz.proof : EdgeCauchySchwarz.Stmt := edgeCauchySchwarz

private theorem momentLogConvex {T : E →L[𝕜] E} (hT : T.IsPositive) (F : E) (j : ℕ) :
    (re ⟪F, (T ^ (j + 1)) F⟫_𝕜) ^ 2 ≤
      re ⟪F, (T ^ j) F⟫_𝕜 * re ⟪F, (T ^ (j + 2)) F⟫_𝕜 := by
  have h := positiveCauchySchwarz (positivePow hT j) F (T F)
  have hnext : ⟪T F, (T ^ j) (T F)⟫_𝕜 = ⟪F, (T ^ (j + 2)) F⟫_𝕜 := by
    rw [hT.inner_left_eq_inner_right, show T ^ (j + 2) = T * (T ^ j * T) by
      rw [← pow_succ, ← pow_succ'], mul_apply_eq_comp,
      mul_apply_eq_comp]
  rw [hnext, ← mul_apply_eq_comp (T ^ j) T, ← pow_succ] at h
  have hre : (re ⟪F, (T ^ (j + 1)) F⟫_𝕜) ^ 2 ≤ ‖⟪F, (T ^ (j + 1)) F⟫_𝕜‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2
  exact hre.trans h

omit [CompleteSpace E] in
private theorem momentBound (T : E →L[𝕜] E) (F : E) (j : ℕ) :
    re ⟪F, (T ^ j) F⟫_𝕜 ≤ ‖F‖ ^ 2 * ‖T‖ ^ j := by
  cases j with
  | zero => simp [inner_self_eq_norm_sq_to_K]
  | succ j =>
    calc
      _ ≤ ‖⟪F, (T ^ (j + 1)) F⟫_𝕜‖ := (le_abs_self _).trans (abs_re_le_norm _)
      _ ≤ ‖F‖ * ‖(T ^ (j + 1)) F‖ := norm_inner_le_norm _ _
      _ ≤ ‖F‖ * (‖T ^ (j + 1)‖ * ‖F‖) :=
        mul_le_mul_of_nonneg_left ((T ^ (j + 1)).le_opNorm F) (norm_nonneg F)
      _ ≤ ‖F‖ * (‖T‖ ^ (j + 1) * ‖F‖) := by
        gcongr
        exact norm_pow_le' T (Nat.succ_pos j)
      _ = _ := by ring

end Operators

private theorem boundedConvex_antitone {a : ℕ → ℝ} {M : ℝ}
    (hbound : ∀ j, a j ≤ M) (hconv : ∀ j, 2 * a (j + 1) ≤ a j + a (j + 2)) :
    Antitone a := by
  apply antitone_nat_of_succ_le
  intro j
  by_contra! hj
  have hstep (k : ℕ) : a (j + 1) - a j ≤ a (j + k + 1) - a (j + k) := by
    induction k with
    | zero => simp
    | succ k =>
      have h := hconv (j + k)
      simp only [Nat.add_succ] at *
      linarith
  have hgrow (k : ℕ) : a j + k * (a (j + 1) - a j) ≤ a (j + k) := by
    induction k with
    | zero => simp
    | succ k =>
      push_cast
      rw [← Nat.add_assoc]
      linarith [hstep k]
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - a j) / (a (j + 1) - a j))
  rw [div_lt_iff₀ (sub_pos.mpr hj)] at hk
  linarith [hgrow k, hbound (j + k)]

private theorem edgeMomentAntitone {a : ℕ → ℝ} {M : ℝ} (h0 : ∀ j, 0 ≤ a j)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) (hbound : ∀ j, a j ≤ M) :
    Antitone a := by
  apply boundedConvex_antitone hbound
  intro j
  by_contra! hj
  have h := mul_pos (sub_pos.mpr hj) (show 0 < 2 * a (j + 1) + (a j + a (j + 2)) by
    linarith [h0 j, h0 (j + 2)])
  nlinarith [hlog j, sq_nonneg (a j - a (j + 2))]

private noncomputable def rootExponent (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem rootExponent_pos (j : ℕ) : 0 < rootExponent j := by
  unfold rootExponent
  positivity

private theorem rootOfNatPow {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    (r ^ (j + 1)) ^ rootExponent j = r := by
  rw [← Real.rpow_natCast_mul hr, rootExponent, Nat.cast_succ]
  rw [mul_one_div_cancel (by positivity : (j : ℝ) + 1 ≠ 0), Real.rpow_one]

private theorem constRoot_tendsto_one {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun j => c ^ rootExponent j) atTop (𝓝 1) := by
  have h : Tendsto (fun j => c ^ rootExponent j) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow (b := 0) hc).tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [Real.rpow_zero] at h

private theorem normalizedRoot_mono {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) :
    Monotone (fun j => (a (j + 1) / a 0) ^ rootExponent j) := by
  let b := fun j => Real.log (a j) - Real.log (a 0)
  have hconv (j : ℕ) : 2 * b (j + 1) ≤ b j + b (j + 2) := by
    have h := Real.log_le_log (pow_pos (ha (j + 1)) 2) (hlog j)
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (ha j).ne' (ha (j + 2)).ne'] at h
    change 2 * (Real.log (a (j + 1)) - Real.log (a 0)) ≤
      (Real.log (a j) - Real.log (a 0)) + (Real.log (a (j + 2)) - Real.log (a 0))
    linarith
  have hsecant (j : ℕ) : b j ≤ j * (b (j + 1) - b j) := by
    induction j with
    | zero => simp [b]
    | succ j ih =>
      have h := mul_nonneg (show 0 ≤ (j : ℝ) + 1 by positivity)
        (show 0 ≤ (b (j + 2) - b (j + 1)) - (b (j + 1) - b j) by
          linarith [hconv j])
      push_cast
      nlinarith only [h, ih]
  apply monotone_nat_of_le_succ
  intro j
  rw [Real.rpow_def_of_pos (div_pos (ha _) (ha _)),
    Real.rpow_def_of_pos (div_pos (ha _) (ha _)),
    Real.log_div (ha _).ne' (ha _).ne', Real.log_div (ha _).ne' (ha _).ne',
    Real.exp_le_exp]
  change b (j + 1) * rootExponent j ≤ b (j + 2) * rootExponent (j + 1)
  simp only [rootExponent, mul_one_div, Nat.cast_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := hsecant (j + 1)
  push_cast at h
  nlinarith only [h]

private theorem positiveMoments {a : ℕ → ℝ} (hmono : Antitone a)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) (h1 : 0 < a 1) :
    ∀ j, 0 < a j := by
  have h0 := h1.trans_le (hmono (Nat.zero_le 1))
  have hp (j : ℕ) : 0 < a j ∧ 0 < a (j + 1) := by
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, pos_of_mul_pos_right ?_ ih.1.le⟩
      exact (pow_pos ih.2 2).trans_le (hlog j)
  exact fun j => (hp j).1

private theorem momentRootLimit {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ j, 0 ≤ a j) (hmono : Antitone a)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2))
    (hbound : ∀ j, a j ≤ a 0 * r ^ j) :
    ∃ ρ ∈ Set.Icc 0 r, a 1 ≤ ρ * a 0 ∧
      Tendsto (fun j => a (j + 1) ^ rootExponent j) atTop (𝓝 ρ) := by
  rcases (h0 1).lt_or_eq with h1 | h1
  · have ha := positiveMoments hmono hlog h1
    let f := fun j => (a (j + 1) / a 0) ^ rootExponent j
    have hle (j : ℕ) : f j ≤ r := by
      have h : a (j + 1) / a 0 ≤ r ^ (j + 1) :=
        (div_le_iff₀ (ha 0)).2 (by simpa only [mul_comm] using hbound (j + 1))
      calc
        f j ≤ (r ^ (j + 1)) ^ rootExponent j :=
          Real.rpow_le_rpow (div_nonneg (ha _).le (ha _).le) h (rootExponent_pos j).le
        _ = r := rootOfNatPow hr j
    have hb : BddAbove (Set.range f) := ⟨r, Set.forall_mem_range.2 hle⟩
    have ht : Tendsto f atTop (𝓝 (⨆ j, f j)) :=
      tendsto_atTop_ciSup (normalizedRoot_mono ha hlog) hb
    have hf0 : f 0 = a 1 / a 0 := by simp [f, rootExponent]
    have hlow := le_ciSup hb 0
    rw [hf0] at hlow
    refine ⟨⨆ j, f j, ⟨(div_nonneg h1.le (ha 0).le).trans hlow, ciSup_le hle⟩,
      (div_le_iff₀ (ha 0)).1 hlow, ?_⟩
    have ht' := ht.mul (constRoot_tendsto_one (ha 0).ne')
    rw [mul_one] at ht'
    apply ht'.congr
    intro j
    change (a (j + 1) / a 0) ^ rootExponent j * a 0 ^ rootExponent j = _
    rw [← Real.mul_rpow (div_nonneg (ha _).le (ha _).le) (ha 0).le, div_mul_cancel₀ _ (ha 0).ne']
  · have hz (j : ℕ) : a (j + 1) = 0 :=
      le_antisymm ((hmono (Nat.succ_le_succ (Nat.zero_le j))).trans h1.ge) (h0 _)
    refine ⟨0, ⟨le_rfl, hr⟩, by simp [hz 0], ?_⟩
    simpa only [hz, Real.zero_rpow (rootExponent_pos _).ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

section Operators

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private theorem transferMoments {T : E →L[𝕜] E} (hT : T.IsPositive) (hcon : ‖T‖ ≤ 1)
    (F : E) :
    let a : ℕ → ℝ := fun j => re ⟪F, (T ^ j) F⟫_𝕜
    (∀ j, 0 ≤ a j) ∧ Antitone a ∧ (∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) ∧
      ∃ ρ ∈ Set.Icc 0 ‖T‖, a 1 ≤ ρ * a 0 ∧
        Tendsto (fun j => a (j + 1) ^ rootExponent j) atTop (𝓝 ρ) := by
  intro a
  have h0 (j : ℕ) : 0 ≤ a j := (positivePow hT j).re_inner_nonneg_right F
  have hlog (j : ℕ) : a (j + 1) ^ 2 ≤ a j * a (j + 2) := momentLogConvex hT F j
  have hbase : a 0 = ‖F‖ ^ 2 := by simp [a, inner_self_eq_norm_sq_to_K]
  have hbound (j : ℕ) : a j ≤ a 0 * ‖T‖ ^ j := by
    rw [hbase]
    exact momentBound T F j
  have hmono := edgeMomentAntitone h0 hlog (M := a 0) fun j =>
    (hbound j).trans (mul_le_of_le_one_right (h0 0) (pow_le_one₀ (norm_nonneg T) hcon))
  exact ⟨h0, hmono, hlog, momentRootLimit (norm_nonneg T) h0 hmono hlog hbound⟩

private theorem edgeMoments : EdgeMoments.Stmt.{u, v} := by
  intro 𝕜 _ E _ _ _ T hT hcon F a
  obtain ⟨h0, hm, hl, ρ, hρ, _, ht⟩ := transferMoments hT hcon F
  exact ⟨h0, hm, hl, ρ, hρ, ht⟩

theorem EdgeMoments.proof : EdgeMoments.Stmt := edgeMoments

private theorem rootLimit_le_of_expBound {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {ρ r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hbound : ∀ j, a (j + 1) ≤ C * r ^ (j + 1))
    (ht : Tendsto (fun j => a (j + 1) ^ rootExponent j) atTop (𝓝 ρ)) : ρ ≤ r := by
  have hC' : 0 < C + 1 := by linarith
  have hlim := (constRoot_tendsto_one hC'.ne').mul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r))
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto' ht hlim
  intro j
  have h := (hbound j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg hr (j + 1)))
  calc
    _ ≤ ((C + 1) * r ^ (j + 1)) ^ rootExponent j :=
      Real.rpow_le_rpow (ha _) h (rootExponent_pos j).le
    _ = _ := by rw [Real.mul_rpow hC'.le (pow_nonneg hr _), rootOfNatPow hr]

private theorem denseQuadraticBound {T : E →L[𝕜] E} (hT : T.IsPositive) (hcon : ‖T‖ ≤ 1)
    {D : Set E} {r : ℝ} (hD : Dense D) (hr : 0 ≤ r)
    (hDmom : ∀ F ∈ D, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, re ⟪F, (T ^ (j + 1)) F⟫_𝕜 ≤ C * r ^ (j + 1)) :
    ∀ F : E, re ⟪F, T F⟫_𝕜 ≤ r * ‖F‖ ^ 2 := by
  let Q := {F : E | re ⟪F, T F⟫_𝕜 ≤ r * ‖F‖ ^ 2}
  have hQ : IsClosed Q := isClosed_le
    (continuous_re.comp (continuous_id.inner T.continuous))
    (continuous_const.mul (continuous_norm.pow 2))
  have hsub : D ⊆ Q := by
    intro F hF
    obtain ⟨C, hC, hb⟩ := hDmom F hF
    obtain ⟨h0, _, _, ρ, _, hfirst, ht⟩ := transferMoments hT hcon F
    have hρ := rootLimit_le_of_expBound h0 hr hC hb ht
    have h := hfirst.trans (mul_le_mul_of_nonneg_right hρ (h0 0))
    simpa [Q, pow_zero, pow_one, inner_self_eq_norm_sq_to_K] using h
  intro F
  exact hQ.closure_subset (closure_mono hsub (hD F))

private theorem edgeDenseBound : EdgeDenseBound.Stmt.{u, v} := by
  intro 𝕜 _ E _ _ _ T hT hcon D r hD hr hb
  have hq := denseQuadraticBound hT hcon hD hr hb
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hr
  intro x y hx hy
  rw [hT.inner_left_eq_inner_right]
  apply (le_abs_self _).trans ((abs_re_le_norm _).trans ?_)
  apply (sq_le_sq₀ (norm_nonneg _) hr).1
  calc
    _ ≤ re ⟪x, T x⟫_𝕜 * re ⟪y, T y⟫_𝕜 := positiveCauchySchwarz hT x y
    _ ≤ r ^ 2 := by
      rw [pow_two]
      have hx' : re ⟪x, T x⟫_𝕜 ≤ r := by simpa [hx] using hq x
      have hy' : re ⟪y, T y⟫_𝕜 ≤ r := by simpa [hy] using hq y
      exact mul_le_mul hx' hy' (hT.re_inner_nonneg_right y) hr

theorem EdgeDenseBound.proof : EdgeDenseBound.Stmt := edgeDenseBound

end Operators

end SigmaModel.Bg


