module

public import SigmaModel.Proofs.Grad.FrameRule.Coordinates
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# GradNormalizedWallLimit: the block means do not vanish (P2:L3079, P2:L3188)

`ConditionalData.Input` gives no lower bound on the block means of the fine spins. But the
smoothness in the convexity hypothesis of the target forces them to be nonzero: across a zero of a
block mean the coarse constraint energy jumps.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

private theorem exists_orthogonal {d : ℕ} (hd : 2 ≤ d) (w : Amb d) :
    ∃ b : Amb d, b ≠ 0 ∧ inner ℝ w b = 0 := by
  have h : (ℝ ∙ w)ᗮ ≠ ⊥ := by
    intro h
    have h1 := finrank_span_le_card (R := ℝ) ({w} : Set (Amb d))
    rw [Submodule.orthogonal_eq_bot_iff.1 h, finrank_top, finrank_euclideanSpace_fin] at h1
    simp only [toFinset_singleton, Finset.card_singleton] at h1
    omega
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨b, hb0, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hb⟩

private theorem hasDerivAt_cut {d : ℕ} (χ : PassProfile (1/32) (1/16)) (τ : ℝ)
    {w a : Amb d} (ha : inner ℝ w a = 0) :
    HasDerivAt (fun ε : ℝ => cutCoord χ τ (w + ε • a)) (χ.f (‖w‖/τ) • a) 0 := by
  have hline : HasDerivAt (fun ε : ℝ => w + ε • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w
  have h0 : HasDerivAt (fun ε : ℝ => χ.f (‖w + ε • a‖/τ)) 0 0 := by
    by_cases hw : w = 0
    · have hcont : Continuous fun ε : ℝ => ‖w + ε • a‖/τ := by fun_prop
      have hlt : ∀ᶠ ε : ℝ in 𝓝 0, ‖w + ε • a‖/τ < 1/32 := by
        refine (hcont.tendsto 0).eventually_lt_const ?_
        simp [hw]
      refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hlt] with ε hε
      exact χ.one _ hε.le
    · have hsq : HasDerivAt (fun ε : ℝ => ‖w + ε • a‖^2) 0 0 := by
        have := hline.norm_sq
        simpa only [zero_smul, add_zero, ha, mul_zero] using this
      have hne : ‖w + (0 : ℝ) • a‖^2 ≠ 0 := by
        simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      have hn : HasDerivAt (fun ε : ℝ => ‖w + ε • a‖) 0 0 := by
        have := hsq.sqrt hne
        simp only [Real.sqrt_sq (norm_nonneg _), zero_div] at this
        exact this
      have hχ := (χ.smooth.differentiable (by simp) (‖w + (0 : ℝ) • a‖/τ)).hasDerivAt
      have := hχ.comp (0 : ℝ) (hn.div_const τ)
      simp only [zero_div, mul_zero] at this
      exact this
  have := h0.smul hline
  simp only [zero_smul, add_zero] at this
  exact this

private theorem hasDerivAt_spin {d : ℕ} (T : Amb (d+1)) (F : Amb d →L[ℝ] Amb (d+1))
    {ζ : ℝ → Amb d} {a : Amb d} (hζ : HasDerivAt ζ a 0) (ha : inner ℝ (ζ 0) a = 0)
    (h1 : ‖ζ 0‖ < 1) : HasDerivAt (fun ε => spinAt T F (ζ ε)) (F a) 0 := by
  have hsq : HasDerivAt (fun ε : ℝ => 1 - ‖ζ ε‖^2) 0 0 := by
    have := hζ.norm_sq.const_sub 1
    simpa only [ha, mul_zero, neg_zero] using this
  have hne : 1 - ‖ζ 0‖^2 ≠ 0 := by
    have := pow_lt_one₀ (norm_nonneg (ζ 0)) h1 two_ne_zero
    linarith
  have hs := (hsq.sqrt hne).smul_const T
  simp only [zero_div, zero_smul] at hs
  have := hs.add (F.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hζ)
  simp only [zero_add] at this
  exact this

private theorem hat_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (v : Amb n) : hat (c • v) = hat v := by
  rw [hat, hat, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

private theorem hat_smul_neg {n : ℕ} {c : ℝ} (hc : c < 0) (v : Amb n) :
    hat (c • v) = -hat v := by
  have h := hat_smul_pos (neg_pos.mpr hc) v
  rw [neg_smul] at h
  rw [← h, hat, hat, norm_neg, smul_neg, neg_neg]

private theorem tendsto_hat_sides {n : ℕ} {m : ℝ → Amb n} {v : Amb n} (hm0 : m 0 = 0)
    (hm : HasDerivAt m v 0) (hv : v ≠ 0) :
    Tendsto (fun ε => hat (m ε)) (𝓝[>] 0) (𝓝 (hat v)) ∧
      Tendsto (fun ε => hat (m ε)) (𝓝[<] 0) (𝓝 (-hat v)) := by
  have h := hm.tendsto_slope_zero
  simp only [zero_add, hm0, sub_zero] at h
  have hc := (contDiffAt_hat_ne (k := 0) hv).continuousAt.tendsto.comp h
  constructor
  · refine (hc.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hat_smul_pos (inv_pos.mpr ht) _
  · refine (hc.neg.mono_left (nhdsWithin_mono _ fun t ht => ne_of_lt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change -hat (t⁻¹ • m t) = hat (m t)
    rw [hat_smul_neg (inv_lt_zero.mpr ht), neg_neg]

private theorem term_value {n : ℕ} {h w : Amb n} (hh : ‖h‖ = 1) (hw : ‖w‖ = 1) :
    ‖h - w‖^2/2 = 1 - inner ℝ h w ∧ ‖h - -w‖^2/2 = 1 + inner ℝ h w := by
  constructor
  · rw [norm_sub_sq_real, hh, hw]
    ring
  · rw [sub_neg_eq_add, norm_add_sq_real, hh, hw]
    ring

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}

private theorem index_of_Q_ne {Y : g.Y} {x : g.X} (h : g.Q D.φ Y x ≠ 0) : g.index x = Y := by
  by_contra hne
  refine h ?_
  simp only [Grid.Q, Grid.raw, ite_eq_right hne, zero_div]

theorem meanA_ne_zero (hd : 2 ≤ d) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hfr : ∀ x, ‖D.pred V x‖ = 1) (htan : ∀ x a, inner ℝ (D.pred V x) (e x a) = 0)
    {u : g.Y → Amb (d+1)} (hu : Good D V u) (hunit : ∀ Y, ‖hat (u Y)‖ = 1)
    (hcont : Continuous fun z : EuclidCoords g.X d => wzA D u (qA D V e u (cutA D z)))
    {ζ : g.X → Amb d} (hζ : ζ ∈ cutRange D) (Y : g.Y) (hY : ∃ x, g.Q D.φ Y x ≠ 0) :
    meanA D (qA D V e u ζ) Y ≠ 0 := by
  classical
  -- preimages of the cut coordinates, zero where the cut coordinate is zero
  have hpre : ∀ x, ∃ w : Amb d, cutCoord D.trunc D.tests.τ w = ζ x ∧ ‖w‖ ≤ D.tests.τ/16 ∧
      (ζ x = 0 → w = 0) := by
    intro x
    by_cases hz : ζ x = 0
    · refine ⟨0, ?_, ?_, fun _ => rfl⟩
      · rw [hz, cutCoord, smul_zero]
      · rw [norm_zero]
        positivity
    · obtain ⟨w, hw, h⟩ := hζ x (mem_univ _)
      exact ⟨w, h, mem_closedBall_zero_iff.1 hw, fun h' => (hz h').elim⟩
  choose w hwζ hwn hw0 using hpre
  have hlam : ∀ x, D.trunc.f (‖w x‖/D.tests.τ) ≠ 0 := by
    intro x h
    by_cases hz : ζ x = 0
    · rw [hw0 x hz, norm_zero, zero_div, D.trunc.one 0 (by norm_num)] at h
      exact one_ne_zero h
    · refine hz ?_
      rw [← hwζ x, cutCoord, h, zero_smul]
  have hb := fun x => exists_orthogonal hd (w x)
  choose b hb0 hbo using hb
  -- the blocks with vanishing mean, one site in each, and the path
  set M₀ : g.Y → Amb (d+1) := meanA D (qA D V e u ζ) with hM₀
  set S : Finset g.Y := Finset.univ.filter
    (fun Y => (∃ x, g.Q D.φ Y x ≠ 0) ∧ M₀ Y = 0) with hS
  have hsite : ∀ Y : g.Y, ∃ x : g.X, (∃ x', g.Q D.φ Y x' ≠ 0) → g.Q D.φ Y x ≠ 0 := by
    intro Y
    by_cases h : ∃ x', g.Q D.φ Y x' ≠ 0
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · have : NeZero g.fine := g.fine_pos
      exact ⟨(0, 0), fun h' => (h h').elim⟩
  choose xs hxs using hsite
  set a : g.X → Amb d := fun x => if g.index x ∈ S ∧ x = xs (g.index x) then b x else 0 with ha
  have hao : ∀ x, inner ℝ (w x) (a x) = 0 := by
    intro x
    simp only [ha]
    split_ifs
    · exact hbo x
    · exact inner_zero_right _
  set path : ℝ → EuclidCoords g.X d := fun ε p => w p.1 p.2 + ε * a p.1 p.2 with hpath
  have hsitepath : ∀ ε x, euclidSite (path ε) x = w x + ε • a x := by
    intro ε x
    ext i
    simp [euclidSite, hpath]
  have hcut : ∀ ε, cutA D (path ε) = fun x => cutCoord D.trunc D.tests.τ (w x + ε • a x) := by
    intro ε
    funext x
    rw [cutA, hsitepath]
  have hcut0 : cutA D (path 0) = ζ := by
    rw [hcut]
    funext x
    rw [zero_smul, add_zero, hwζ]
  set m : g.Y → ℝ → Amb (d+1) := fun Y ε => meanA D (qA D V e u (cutA D (path ε))) Y with hm
  have hm0 : ∀ Y, m Y 0 = M₀ Y := fun Y => by simp only [hm, hM₀, hcut0]
  have hspin : ∀ x, HasDerivAt (fun ε => qA D V e u (cutA D (path ε)) x)
      (frameA D V e u x (D.trunc.f (‖w x‖/D.tests.τ) • a x)) 0 := by
    intro x
    have h0 : cutCoord D.trunc D.tests.τ (w x + (0 : ℝ) • a x) =
        D.trunc.f (‖w x‖/D.tests.τ) • w x := by
      rw [zero_smul, add_zero, cutCoord]
    have h := hasDerivAt_spin (baseA D u x) (frameA D V e u x)
      (hasDerivAt_cut D.trunc D.tests.τ (hao x))
      (by rw [h0, real_inner_smul_left, real_inner_smul_right, hao, mul_zero, mul_zero])
      (by
        rw [zero_smul, add_zero]
        exact (norm_cut_le D.trunc hτ (w x)).trans_lt (by linarith))
    simp only [qA, hcut]
    exact h
  have hmd : ∀ Y, HasDerivAt (m Y)
      (∑ x, g.Q D.φ Y x • frameA D V e u x (D.trunc.f (‖w x‖/D.tests.τ) • a x)) 0 :=
    fun Y => HasDerivAt.fun_sum fun x _ => (hspin x).fun_const_smul _
  have hslope : ∀ Y ∈ S,
      (∑ x, g.Q D.φ Y x • frameA D V e u x (D.trunc.f (‖w x‖/D.tests.τ) • a x)) ≠ 0 := by
    intro Y hYS
    have hQ : g.Q D.φ Y (xs Y) ≠ 0 := hxs Y (Finset.mem_filter.1 hYS).2.1
    have hi : g.index (xs Y) = Y := index_of_Q_ne hQ
    rw [Finset.sum_eq_single (xs Y)]
    · have hax : a (xs Y) = b (xs Y) := by
        simp only [ha, hi]
        exact ite_eq_left ⟨hYS, trivial⟩
      refine smul_ne_zero hQ ?_
      rw [← norm_ne_zero_iff, norm_frameA hfr htan hu, norm_ne_zero_iff, hax]
      exact smul_ne_zero (hlam _) (hb0 _)
    · intro x _ hx
      by_cases hQx : g.Q D.φ Y x = 0
      · rw [hQx, zero_smul]
      · have hax : a x = 0 := by
          simp only [ha, index_of_Q_ne hQx]
          exact ite_eq_right fun h => hx h.2
        rw [hax, smul_zero, map_zero, smul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  -- the two one-sided limits of the constraint energy
  set t : g.Y → ℝ → ℝ := fun Y ε => ‖hat (u Y) - hat (m Y ε)‖^2/2 with ht
  have hΦ : Continuous fun ε => ∑ Y, t Y ε := by
    have hp : Continuous path := by
      refine continuous_pi fun p => ?_
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact hcont.comp hp
  have hlim : ∀ Y, ∃ Lp Lm : ℝ, Tendsto (t Y) (𝓝[>] 0) (𝓝 Lp) ∧
      Tendsto (t Y) (𝓝[<] 0) (𝓝 Lm) ∧ Lp + Lm - 2 * t Y 0 = if Y ∈ S then 1 else 0 := by
    intro Y
    by_cases hYS : Y ∈ S
    · set v := ∑ x, g.Q D.φ Y x • frameA D V e u x (D.trunc.f (‖w x‖/D.tests.τ) • a x) with hv
      have hv0 : v ≠ 0 := hslope Y hYS
      have hz : m Y 0 = 0 := by
        rw [hm0]
        exact (Finset.mem_filter.1 hYS).2.2
      obtain ⟨hp, hn⟩ := tendsto_hat_sides hz (hmd Y) hv0
      have hw1 : ‖hat v‖ = 1 := norm_hat_ne hv0
      refine ⟨1 - inner ℝ (hat (u Y)) (hat v), 1 + inner ℝ (hat (u Y)) (hat v), ?_, ?_, ?_⟩
      · rw [← (term_value (hunit Y) hw1).1]
        exact ((tendsto_const_nhds.sub hp).norm.pow 2).div_const 2
      · rw [← (term_value (hunit Y) hw1).2]
        exact ((tendsto_const_nhds.sub hn).norm.pow 2).div_const 2
      · have h0 : hat (m Y 0) = 0 := by rw [hz, hat, smul_zero]
        rw [ite_eq_left hYS]
        simp only [ht, h0, sub_zero, hunit]
        ring
    · have hc : ContinuousAt (t Y) 0 := by
        by_cases hne : ∃ x, g.Q D.φ Y x ≠ 0
        · have hz : m Y 0 ≠ 0 := by
            rw [hm0]
            intro h
            exact hYS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, h⟩)
          have h1 : ContinuousAt (fun ε => hat (m Y ε)) 0 :=
            (contDiffAt_hat_ne (k := 0) hz).continuousAt.comp (hmd Y).continuousAt
          exact ((continuousAt_const.sub h1).norm.pow 2).div_const 2
        · have hz : ∀ ε, m Y ε = 0 := by
            intro ε
            refine Finset.sum_eq_zero fun x _ => ?_
            have hQx : g.Q D.φ Y x = 0 := not_not.1 fun h => hne ⟨x, h⟩
            rw [hQx, zero_smul]
          have : t Y = fun _ => ‖hat (u Y) - hat (0 : Amb (d+1))‖^2/2 := by
            funext ε
            simp only [ht, hz]
          rw [this]
          exact continuousAt_const
      refine ⟨t Y 0, t Y 0, hc.tendsto.mono_left nhdsWithin_le_nhds,
        hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      rw [ite_eq_right hYS]
      ring
  choose Lp Lm hLp hLm hsum using hlim
  have h1 : ∑ Y, Lp Y = ∑ Y, t Y 0 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun Y _ => hLp Y)
      ((hΦ.tendsto 0).mono_left nhdsWithin_le_nhds)
  have h2 : ∑ Y, Lm Y = ∑ Y, t Y 0 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun Y _ => hLm Y)
      ((hΦ.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hcard : (S.card : ℝ) = 0 := by
    have h := Finset.sum_congr rfl fun Y (_ : Y ∈ Finset.univ) => hsum Y
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith
  have hS0 : S = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast hcard)
  intro h
  have : Y ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hY, h⟩
  rw [hS0] at this
  exact Finset.notMem_empty _ this

end

end SigmaModel.GradNormalizedWallLimit
