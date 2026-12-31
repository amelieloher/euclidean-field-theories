module

public import SigmaModel.Statements.Excess.Limits

/-! Proof of `CountNormLimit.Stmt`, Paper 1 L7139–L7148. -/

public section

open Filter Set
open scoped Topology

namespace SigmaModel

private lemma tendsto_normalized_excess {s₀ C Y : ℝ} {G : ℝ → ℝ → ℝ}
    (hs : 0 < s₀) (hshape : CountLimitShape s₀ C G) (hY : s₀ < Y) :
    Tendsto (fun S => G S Y / S) atTop (𝓝 (countArea s₀ G * Y + countSlope s₀ G Y)) := by
  have hlim := (hshape.2.2.2.2 Y hY).2.2.1
  refine ((tendsto_const_nhds (x := countArea s₀ G * Y)).add hlim).congr' ?_
  filter_upwards [eventually_gt_atTop s₀] with S hS
  have hS0 := hs.trans hS
  unfold countResidual
  field_simp
  ring

private lemma tendsto_fixed_chord {G : ℝ → ℝ → ℝ} {Y L : ℝ} (R : ℝ)
    (hlim : Tendsto (fun S => G S Y / S) atTop (𝓝 L)) :
    Tendsto (fun S => (G S Y - G R Y) / (S - R)) atTop (𝓝 L) := by
  have hvanish (c : ℝ) : Tendsto (fun S : ℝ => c / S) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul c
  have hnum := hlim.sub (hvanish (G R Y))
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub (hvanish R)
  have hquot : Tendsto (fun S => (G S Y / S - G R Y / S) / (1 - R / S))
      atTop (𝓝 L) := by
    have h := hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change Tendsto (fun S => (G S Y / S - G R Y / S) / (1 - R / S))
      atTop (𝓝 ((L - 0) / (1 - 0))) at h
    simpa using h
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 R)] with S hS
  have hS0 := (le_max_left 0 R).trans_lt hS
  have hRS := (le_max_right 0 R).trans_lt hS
  have hden_ne : 1 - R / S ≠ 0 :=
    (sub_pos.mpr ((div_lt_iff₀ hS0).mpr (by simpa using hRS))).ne'
  field_simp [hS0.ne', (sub_pos.mpr hRS).ne', hden_ne]

private lemma finite_rate_bounds {g s : ℝ → ℝ} {a k R S : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hRS : R < S) (hlegal : 2 ≤ R * k)
    (hanti : AntitoneOn s (Ici 2))
    (hdecomp : ∀ t ≥ 2, 0 ≤ s t ∧ g t = Real.log (1 + s t) + t * a) :
    (g (S * k) - g (R * k)) / (S - R) ≤ k * a ∧ k * a ≤ g (S * k) / S := by
  have htimes := mul_le_mul_of_nonneg_right hRS.le hk.le
  have hSlegal := hlegal.trans htimes
  obtain ⟨hRs, hRg⟩ := hdecomp (R * k) hlegal
  obtain ⟨hSs, hSg⟩ := hdecomp (S * k) hSlegal
  have hlogs : Real.log (1 + s (S * k)) ≤ Real.log (1 + s (R * k)) :=
    Real.log_le_log (by linarith) (add_le_add_right (hanti hlegal hSlegal htimes) 1)
  have hlog0 : 0 ≤ Real.log (1 + s (S * k)) := Real.log_nonneg (by linarith)
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr hRS)).2
    rw [hSg, hRg]
    linarith only [hlogs]
  · apply (le_div_iff₀ (hR.trans hRS)).2
    rw [hSg]
    linarith only [hlog0]

private lemma moving_rate {U : Filter ℝ} {h : ℝ → ℕ} {g s : ℝ → ℝ → ℕ → ℝ}
    {a : ℝ → ℕ → ℝ} {G : ℝ → ℝ → ℝ} {s₀ X Y L : ℝ}
    (hs : 0 < s₀) (hh : Tendsto (fun β => (h β : ℝ)) U atTop)
    (hdata : ∀ᶠ β in U, ∀ w ≥ 3, AntitoneOn (fun t => s β t w) (Ici 2) ∧
      ∀ t ≥ 2, 0 ≤ s β t w ∧ g β t w = Real.log (1 + s β t w) + t * a β w)
    (hconv : ∀ T > s₀, CountConvergesAt U h g T Y (G T Y))
    (hlim : Tendsto (fun S => G S Y / S) atTop (𝓝 L)) :
    CountConvergesAt U h (fun β _ w => (h β : ℝ) * a β w) X Y L := by
  intro ε hε
  let R := s₀ + 1
  have hsR : s₀ < R := lt_add_one s₀
  have hR : 0 < R := hs.trans hsR
  have hlo := (tendsto_order.1 (tendsto_fixed_chord R hlim)).1 (L - ε / 2) (by linarith)
  have hhi := (tendsto_order.1 hlim).2 (L + ε / 2) (by linarith)
  obtain ⟨S, hRS, hlo, hhi⟩ := ((eventually_gt_atTop R).and (hlo.and hhi)).exists
  have hS := hR.trans hRS
  have hD := sub_pos.mpr hRS
  let δ := min (ε * S / 2) (ε * (S - R) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδS : δ ≤ ε / 2 * S := by
    calc
      δ ≤ ε * S / 2 := min_le_left _ _
      _ = ε / 2 * S := by ring
  have hδD : 2 * δ ≤ ε / 2 * (S - R) := by
    calc
      2 * δ ≤ 2 * (ε * (S - R) / 4) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = ε / 2 * (S - R) := by ring
  obtain ⟨ηR, hηR, hconvR⟩ := hconv R hsR δ hδ
  obtain ⟨ηS, hηS, hconvS⟩ := hconv S (hsR.trans hRS) δ hδ
  refine ⟨min ηR ηS, lt_min hηR hηS, ?_⟩
  have hlarge := hh.eventually (eventually_gt_atTop (max 0 (2 / R)))
  filter_upwards [hdata, hlarge, hconvR, hconvS] with β hdataβ hβ hconvRβ hconvSβ
  intro _ w _ hw _ hwY
  have hk : 0 < (h β : ℝ) := (le_max_left 0 _).trans_lt hβ
  have hRt : 2 ≤ R * (h β : ℝ) := by
    have hlargeβ : 2 / R < (h β : ℝ) := (le_max_right 0 _).trans_lt hβ
    simpa only [mul_comm R] using ((div_lt_iff₀ hR).mp hlargeβ).le
  have hSt := hRt.trans (mul_le_mul_of_nonneg_right hRS.le hk.le)
  have herrorR := abs_lt.mp (hconvRβ _ w hRt hw (by simp [hk.ne', hηR])
    (hwY.trans_le (min_le_left _ _)))
  have herrorS := abs_lt.mp (hconvSβ _ w hSt hw (by simp [hk.ne', hηS])
    (hwY.trans_le (min_le_right _ _)))
  have hhiβ : g β (S * h β) w / S < G S Y / S + ε / 2 := by
    apply (div_lt_iff₀ hS).2
    rw [add_mul, div_mul_cancel₀ _ hS.ne']
    linarith only [herrorS.2, hδS]
  have hloβ : (G S Y - G R Y) / (S - R) - ε / 2 <
      (g β (S * h β) w - g β (R * h β) w) / (S - R) := by
    apply (lt_div_iff₀ hD).2
    rw [sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith only [herrorS.1, herrorR.2, hδD]
  obtain ⟨hanti, hdecomp⟩ := hdataβ w hw
  obtain ⟨hloRate, hhiRate⟩ := finite_rate_bounds hk hR hRS hRt hanti hdecomp
  apply abs_lt.mpr
  constructor <;> linarith only [hlo, hhi, hloβ, hhiβ, hloRate, hhiRate]

private lemma moving_log {U : Filter ℝ} {h : ℝ → ℕ} {g s : ℝ → ℝ → ℕ → ℝ}
    {a : ℝ → ℕ → ℝ} {X Y B L : ℝ}
    (hpos : ∀ᶠ β in U, 0 < (h β : ℝ))
    (hdata : ∀ᶠ β in U, ∀ (t : ℝ) (w : ℕ), 2 ≤ t → 3 ≤ w →
      g β t w = Real.log (1 + s β t w) + t * a β w)
    (hg : CountConvergesAt U h g X Y B)
    (ha : CountConvergesAt U h (fun β _ w => (h β : ℝ) * a β w) X Y L) :
    CountConvergesAt U h (fun β t w => Real.log (1 + s β t w)) X Y (B - X * L) := by
  intro ε hε
  let F := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1 * p.2.2
  have hF : ContinuousAt F (B, X, L) :=
    (continuous_fst.sub ((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd))).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hF ε hε
  obtain ⟨ηg, hηg, hconvG⟩ := hg δ hδ
  obtain ⟨ηa, hηa, hconvA⟩ := ha δ hδ
  refine ⟨min δ (min ηg ηa), lt_min hδ (lt_min hηg hηa), ?_⟩
  filter_upwards [hpos, hdata, hconvG, hconvA] with β hk hdataβ hgβ haβ
  intro t w ht hw htX hwY
  have hηg' : min δ (min ηg ηa) ≤ ηg := (min_le_right _ _).trans (min_le_left _ _)
  have hηa' : min δ (min ηg ηa) ≤ ηa := (min_le_right _ _).trans (min_le_right _ _)
  have hdist : dist (g β t w, t / h β, (h β : ℝ) * a β w) (B, X, L) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨hgβ t w ht hw (htX.trans_le hηg') (hwY.trans_le hηg'),
      htX.trans_le (min_le_left _ _), haβ t w ht hw (htX.trans_le hηa') (hwY.trans_le hηa')⟩
  have hlog := hclose hdist
  have hmul : t / h β * ((h β : ℝ) * a β w) = t * a β w := by
    rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
  simp only [Real.dist_eq, F, hmul, hdataβ t w ht hw, add_sub_cancel_right] at hlog
  exact hlog

/-- The cylinder rate and excited logarithm converge at all moving legal widths. -/
theorem CountNormLimit.proof : CountNormLimit.Stmt := by
  intro h g s a s₀ C hs hh hdata U hU G hG hshape X _ Y hY
  have htall : Tendsto (fun β => (h β : ℝ)) (U : Filter ℝ) atTop :=
    (tendsto_natCast_atTop_atTop.comp hh).mono_left hU
  have hdataU := hdata.filter_mono hU
  have hlim := tendsto_normalized_excess hs hshape hY
  have hrate := moving_rate (X := X) hs htall hdataU (fun T hT => (hG.1 T hT Y hY).1) hlim
  refine ⟨hrate, ?_⟩
  have hlegal : ∀ᶠ β in (U : Filter ℝ), ∀ (t : ℝ) (w : ℕ), 2 ≤ t → 3 ≤ w →
      g β t w = Real.log (1 + s β t w) + t * a β w := by
    filter_upwards [hdataU] with β hβ t w ht hw
    exact ((hβ w hw).2 t ht).2
  have hpos := htall.eventually (eventually_gt_atTop (0 : ℝ))
  have hlog := moving_log hpos hlegal (hG.1 X ‹s₀ < X› Y hY).1 hrate
  have heq : G X Y - X * (countArea s₀ G * Y + countSlope s₀ G Y) =
      countRemainder s₀ G X Y := by
    unfold countRemainder countResidual
    ring
  rwa [heq] at hlog

end SigmaModel
