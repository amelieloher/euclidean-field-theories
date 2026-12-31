module

public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Misc.XU3

/-!
# l.thirdorder (Lemma 10.7, 10:246-347)

Step 6 of the proof: (e.halving) (`Halving.Stmt`) is applied to the levels `m, m - j, …` until its second
case occurs; the values of `β` at these levels are at least `β_m` (e.rough), so `‖D³𝓡_m‖_*` is at most
twice the constant of (e.halving) times `β_m^{-u-1/2+δ}`, for the exponent `max D 3`. The weighted row norm
`‖D³𝓡_m(A)‖_{e,D}` is then split coefficient by coefficient: where `e, e_2, e_3 ∈ Y_m(e)` the weight is at
most a power of `log β_m`; the other coefficients come from far terms only, whose row sum is of every
order (`Localisation.Far`).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdOrder

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-! ## Numbers -/

private theorem half_add {a : ℝ} (ha : 0 ≤ a) :
    1 / 2 * ENNReal.ofReal (2 * a) + ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
  have h : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) ha]
  congr 1
  ring

/-- `(1 + 2 (log β)^4)^D ≤ (3 s^{-4})^D β^{4sD}`. -/
private theorem weight_le {D s β : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (hβ : 3 ≤ β) :
    (1 + 2 * Real.log β ^ 4) ^ D ≤ (3 * (1 / s) ^ 4) ^ D * β ^ (4 * s * D) := by
  have hL := Lib.Misc.one_lt_log hβ
  have hlog : Real.log β ≤ β ^ s / s := Real.log_le_rpow_div (by linarith) hs
  have hL4 : 1 ≤ Real.log β ^ 4 := one_le_pow₀ hL.le
  have h2 : Real.log β ^ 4 ≤ (β ^ s / s) ^ 4 := pow_le_pow_left₀ (by linarith) hlog 4
  have h3 : (β ^ s / s) ^ 4 = (1 / s) ^ 4 * β ^ (4 * s) := by
    rw [div_pow, ← Real.rpow_mul_natCast (by linarith) s 4]
    push_cast
    rw [mul_comm s 4]
    ring
  calc (1 + 2 * Real.log β ^ 4) ^ D ≤ (3 * (1 / s) ^ 4 * β ^ (4 * s)) ^ D := by
        apply Real.rpow_le_rpow (by positivity) _ hD
        calc 1 + 2 * Real.log β ^ 4 ≤ 3 * Real.log β ^ 4 := by linarith
          _ ≤ 3 * (β ^ s / s) ^ 4 := by linarith
          _ = 3 * (1 / s) ^ 4 * β ^ (4 * s) := by rw [h3]; ring
    _ = (3 * (1 / s) ^ 4) ^ D * β ^ (4 * s * D) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]

/-- The real inequality of the last step. -/
private theorem final_real {β W CP c CF x y ε₁ : ℝ} (hβ : 1 ≤ β) (hW : W ≤ CP * β ^ (ε₁ / 2))
    (hCP : 0 ≤ CP) (hc : 0 ≤ c) (hCF : 0 ≤ CF) (hx : x + ε₁ / 2 ≤ y + ε₁) (hε : 0 ≤ ε₁) :
    W * (2 * (c * β ^ x)) + CF * β ^ y ≤ (2 * c * CP + CF) * β ^ (y + ε₁) := by
  have hβ0 : 0 < β := by linarith
  have e1 : β ^ (ε₁ / 2) * β ^ x ≤ β ^ (y + ε₁) := by
    rw [← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have e2 : β ^ y ≤ β ^ (y + ε₁) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hx0 : 0 ≤ β ^ x := Real.rpow_nonneg hβ0.le _
  have h1 : W * (2 * (c * β ^ x)) ≤ CP * β ^ (ε₁ / 2) * (2 * (c * β ^ x)) :=
    mul_le_mul_of_nonneg_right hW (by positivity)
  have h2 : CP * β ^ (ε₁ / 2) * (2 * (c * β ^ x)) = 2 * c * CP * (β ^ (ε₁ / 2) * β ^ x) := by ring
  have h3 : 2 * c * CP * (β ^ (ε₁ / 2) * β ^ x) ≤ 2 * c * CP * β ^ (y + ε₁) :=
    mul_le_mul_of_nonneg_left e1 (by positivity)
  have h4 : CF * β ^ y ≤ CF * β ^ (y + ε₁) := mul_le_mul_of_nonneg_left e2 hCF
  have h5 : (2 * c * CP + CF) * β ^ (y + ε₁) = 2 * c * CP * β ^ (y + ε₁) + CF * β ^ (y + ε₁) := by
    ring
  linarith

/-! ## The levels and the depth `j` -/

variable {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

private theorem βs_anti (Dt : ContractionData K u cdec Cdec C2 C3) :
    ∀ d k : ℕ, k + d ≤ Dt.M → Dt.βs (k + d) ≤ Dt.βs k
  | 0, _, _ => le_rfl
  | d + 1, k, h => (Lib.Laplace.beta_succ_le Dt (by omega : k + d < Dt.M)).trans (βs_anti Dt d k (by omega))

/-- The least `j` with `ℓ_j ≥ (log β)^100` exists. -/
private theorem exists_depth (K : Construction N ε) (β : ℝ) : ∃ j, IsHalvingDepth K.b β j := by
  have hb : (1 : ℝ) < K.b := by
    have := K.three_le_b
    exact_mod_cast (by omega : 1 < K.b)
  have hex : ∃ j : ℕ, Real.log β ^ 100 ≤ (K.b : ℝ) ^ j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log β ^ 100) hb
    exact ⟨n, hn.le⟩
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => lt_of_not_ge (Nat.find_min hex hi)⟩

/-- `j ≥ 1`, since `log β > 1`. -/
private theorem depth_pos {b : ℕ} {β : ℝ} (hβ : 3 ≤ β) {j : ℕ} (hj : IsHalvingDepth b β j) :
    0 < j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have h1 := hj.1
    rw [pow_zero] at h1
    have : 1 < Real.log β ^ 100 := one_lt_pow₀ (Lib.Misc.one_lt_log hβ) (by norm_num)
    linarith
  · exact h

/-! ## Step 6: the iteration of (e.halving) -/

/-- The iteration, for numbers `S m` with the two cases of (e.halving). -/
private theorem iterate {S : ℕ → ℝ≥0∞} {β : ℕ → ℝ} {M : ℕ} {c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ 0)
    (hβpos : ∀ m ≤ M, 0 < β m) (hanti : ∀ k m, k ≤ m → m ≤ M → β m ≤ β k)
    (hstep : ∀ m ≤ M, ∃ j, 0 < j ∧
      (j ≤ m → S m ≤ 1 / 2 * S (m - j) + ENNReal.ofReal (c * β m ^ x)) ∧
      (m < j → S m ≤ ENNReal.ofReal (c * β m ^ x))) :
    ∀ m ≤ M, S m ≤ ENNReal.ofReal (2 * (c * β m ^ x)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨j, hj0, h1, h2⟩ := hstep m hm
    have hpow : 0 ≤ c * β m ^ x := mul_nonneg hc (Real.rpow_nonneg (hβpos m hm).le _)
    rcases le_or_gt j m with hjm | hmj
    · have hIH := ih (m - j) (by omega) (by omega)
      have hmono : ENNReal.ofReal (2 * (c * β (m - j) ^ x)) ≤
          ENNReal.ofReal (2 * (c * β m ^ x)) := by
        apply ENNReal.ofReal_le_ofReal
        have := Real.rpow_le_rpow_of_nonpos (hβpos m hm) (hanti (m - j) m (by omega) hm) hx
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hc) (by norm_num)
      calc S m ≤ 1 / 2 * S (m - j) + ENNReal.ofReal (c * β m ^ x) := h1 hjm
        _ ≤ 1 / 2 * ENNReal.ofReal (2 * (c * β m ^ x)) + ENNReal.ofReal (c * β m ^ x) := by
            gcongr
            exact hIH.trans hmono
        _ = _ := half_add hpow
    · exact (h2 hmj).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- `‖D³𝓡_m‖_*` is at most `2cβ_m^{-u-1/2+δ}` (Step 6, 10:342-345), for `D ≥ 3` and `0 < δ ≤ 1/2`. -/
private theorem star_bound (hH : Halving.Stmt N ε K) (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ)
    {D : ℝ} (hD : 3 ≤ D) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M,
      starNorm (Dt.R m) D ≤ ENNReal.ofReal (2 * (c * Dt.βs m ^ (-(u + 1 / 2) + δ))) := by
  obtain ⟨C, hC⟩ := hH u cdec Cdec C2 C3 D hD δ hδ
  refine ⟨max C 0, le_max_right _ _, fun Dt => ?_⟩
  have hu := Dt.hyp.u_nonneg
  refine iterate (S := fun m => starNorm (Dt.R m) D) (le_max_right _ _) (by linarith)
    (fun m hm => by linarith [Dt.hyp.three_le m hm]) (fun k m hkm hm => ?_) (fun m hm => ?_)
  · have := βs_anti Dt (m - k) k (by omega)
    rwa [Nat.add_sub_cancel' hkm] at this
  · obtain ⟨j, hj⟩ := exists_depth K (Dt.βs m)
    have hβ := Dt.hyp.three_le m hm
    have hle : ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + δ)) ≤
        ENNReal.ofReal (max C 0 * Dt.βs m ^ (-(u + 1 / 2) + δ)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))
    obtain ⟨h1, h2⟩ := hC Dt m hm j hj
    exact ⟨j, depth_pos hβ hj, fun h => (h1 h).trans (add_le_add le_rfl hle),
      fun h => (h2 h).trans hle⟩

/-! ## The weighted row norm: the coefficients near `e` and the far terms -/

private theorem tupleDiam_le_of_near {β : ℝ} {e : Link ℤ} {l : ℕ} (fs : Fin (l + 1) → Link ℤ)
    (h : ∀ i, fs i ∈ nearLinks β e) : (tupleDiam fs : ℝ) ≤ 2 * Real.log β ^ 4 := by
  obtain ⟨st, -, hst⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (l + 1) × Fin (l + 1)))
    Finset.univ_nonempty (fun st => ldist (fs st.1) (fs st.2))
  unfold tupleDiam
  rw [hst]
  have h1 : ldist (fs st.1) (fs st.2) ≤ ldist e (fs st.1) + ldist e (fs st.2) := by
    have := Lib.Misc.ldist_triangle (fs st.1) e (fs st.2)
    rwa [Lib.Series.ldist_comm (fs st.1) e] at this
  have h2 := h st.1
  have h3 := h st.2
  simp only [nearLinks, Set.mem_setOf_eq] at h2 h3
  have h4 : (ldist (fs st.1) (fs st.2) : ℝ) ≤ ldist e (fs st.1) + ldist e (fs st.2) := by
    exact_mod_cast h1
  linarith

/-- `‖D³𝓡(A)‖_{e,D} ≤ (1 + 2(log β)^4)^D ‖D³𝓡(A)‖_{e,0} + (row sum of the far terms)`. -/
private theorem rowNorm_split {β : ℝ} (R : WeaklyLocal N β) (A : Field ℤ (Lie N)) (e : Link ℤ)
    {D : ℝ} (hD : 0 ≤ D) :
    wlRowNorm R 2 A e D ≤ ENNReal.ofReal ((1 + 2 * Real.log β ^ 4) ^ D) * wlRowNorm R 2 A e 0 +
      termRowSum R (farTerms β e) 2 A e D := by
  unfold wlRowNorm coefRowNorm termRowSum
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  by_cases hnear : ∀ i, (Fin.cons e es : Fin (2 + 1) → Link ℤ) i ∈ nearLinks β e
  · refine le_add_right ?_
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hd := tupleDiam_le_of_near _ hnear
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) (by linarith) hD)) _
  · obtain ⟨i, hi⟩ := not_forall.1 hnear
    refine le_add_left (mul_le_mul_right ?_ _)
    refine (Lib.Taylor.coordDerivMax_deriv_le R A _).trans ?_
    rw [tsum_subtype (farTerms β e)
      (fun t => dirDerivSup (R.term t) A (Fin.cons e es : Fin (2 + 1) → Link ℤ))]
    refine ENNReal.tsum_le_tsum fun t => ?_
    by_cases ht : t ∈ farTerms β e
    · rw [Set.indicator_of_mem ht]
    · have hs : (Lib.Misc.supp t : Set (Link ℤ)) ⊆ nearLinks β e := by simpa [farTerms] using ht
      rw [Lib.Taylor.dirDerivSup_term_eq_zero R t A _ i (fun h => hi (hs h))]
      exact zero_le

/-! ## The lemma -/

/-- **l.thirdorder** (Lemma 10.7). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Localisation.Stmt N ε K) → (_root_.YMFlow.M2.ThirdGauge.Stmt N ε K) →
      (_root_.YMFlow.M2.Halving.Stmt N ε K) → _root_.YMFlow.M2.ThirdOrder.Stmt N ε K := by
  intro N ε K hL _ hH u cdec Cdec C2 C3 D hD ε₁ hε₁
  obtain ⟨-, hFar, -⟩ := hL
  have hδ : 0 < min (ε₁ / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  obtain ⟨c, hc, hstar⟩ := star_bound hH u cdec Cdec C2 C3 (le_max_right D 3) hδ (min_le_right _ _)
  obtain ⟨CF, hCF⟩ := hFar u cdec Cdec C2 C3 D hD (max (u + 1 / 2) 0) (le_max_right _ _)
  have hs : 0 < ε₁ / (8 * D) := by positivity
  have hCP : 0 ≤ (3 * (1 / (ε₁ / (8 * D))) ^ 4) ^ D := by positivity
  refine ⟨2 * c * (3 * (1 / (ε₁ / (8 * D))) ^ 4) ^ D + max CF 0, fun Dt m hm e A hA => ?_⟩
  have hu := Dt.hyp.u_nonneg
  have hβ := Dt.hyp.three_le m hm
  have hlog := Lib.Misc.one_lt_log hβ
  have hsplit := rowNorm_split (Dt.R m) A e (D := D) (by linarith)
  have hA' : ∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ max D 3 := fun f =>
    (hA f).trans (Real.rpow_le_rpow_of_exponent_le hlog.le (le_max_left _ _))
  have h0 : wlRowNorm (Dt.R m) 2 A e 0 ≤ starNorm (Dt.R m) (max D 3) := by
    unfold starNorm
    exact le_iSup_of_le e (le_iSup_of_le A (le_iSup_of_le hA' le_rfl))
  have hfar := hCF Dt m hm 2 (by norm_num) A e
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u + 1 / 2)] at hfar
  have hW := weight_le (D := D) (by linarith) hs hβ
  rw [show 4 * (ε₁ / (8 * D)) * D = ε₁ / 2 by field_simp; ring] at hW
  have hW0 : 0 ≤ (1 + 2 * Real.log (Dt.βs m) ^ 4) ^ D := by positivity
  have hβ0 : 0 ≤ Dt.βs m := by linarith
  calc wlRowNorm (Dt.R m) 2 A e D
      ≤ ENNReal.ofReal ((1 + 2 * Real.log (Dt.βs m) ^ 4) ^ D) * wlRowNorm (Dt.R m) 2 A e 0 +
          termRowSum (Dt.R m) (farTerms (Dt.βs m) e) 2 A e D := hsplit
    _ ≤ ENNReal.ofReal ((1 + 2 * Real.log (Dt.βs m) ^ 4) ^ D) *
          ENNReal.ofReal (2 * (c * Dt.βs m ^ (-(u + 1 / 2) + min (ε₁ / 2) (1 / 2)))) +
          ENNReal.ofReal (max CF 0 * Dt.βs m ^ (-(u + 1 / 2))) := by
        refine add_le_add (mul_le_mul_right (h0.trans (hstar Dt m hm)) _) (hfar.trans ?_)
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0 _))
    _ = ENNReal.ofReal ((1 + 2 * Real.log (Dt.βs m) ^ 4) ^ D *
          (2 * (c * Dt.βs m ^ (-(u + 1 / 2) + min (ε₁ / 2) (1 / 2)))) +
          max CF 0 * Dt.βs m ^ (-(u + 1 / 2))) := by
        rw [← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (final_real (by linarith) hW hCP hc (le_max_right _ _) ?_
          hε₁.le)
        have := min_le_left (ε₁ / 2) (1 / 2 : ℝ)
        linarith

end YMFlow.M2.Proofs.ThirdOrder
