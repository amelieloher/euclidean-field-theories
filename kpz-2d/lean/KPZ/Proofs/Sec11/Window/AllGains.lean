module

public import KPZ.Proofs.Sec11.Window.Chaining
public import KPZ.Proofs.Sec11.Window.Composition

/-!
# Gain bounds on all intervals in a window

The lower bound chains inward along the straight chord. For the upper bound,
extend the same chord to an enclosing grid interval, then subtract the lower
bounds on the two added intervals. The quadratic chord actions add exactly.
-/

open Filter Set
open scoped Topology

namespace KPZ.WindowProof

private theorem chain_abs {F : ℝ → ℝ → ℝ} {a d β D s t : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (hD : 0 ≤ D)
    (hs : s ∈ Icc a (a + d)) (ht : t ∈ Icc a (a + d)) (hst : s < t)
    (hF : ∀ s u t, s ≤ u → u ≤ t → F s u + F u t ≤ F s t)
    (hzero : ∀ u, F u u = 0)
    (hcont : ∀ u v, u < v → ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (u,v))
    (hgrid : ∀ n i j : ℕ, i < j → j ≤ 2 ^ n → j ≤ i + 10 →
      s - (t - s) ≤ timeGrid a d n i → timeGrid a d n j ≤ t + (t - s) →
      |F (timeGrid a d n i) (timeGrid a d n j)| ≤ D * timeStep d n ^ β) :
    |F s t| ≤ D * (3 + 4 / (1 - (2 : ℝ) ^ (-β))) * (t - s) ^ β := by
  let K := 1 + 2 / (1 - (2 : ℝ) ^ (-β))
  have hK : 0 < K := by
    have hr : (2 : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [K]
    positivity
  obtain ⟨n, hn₁, hn₂⟩ := exists_timeStep d (t-s) hd (sub_pos.mpr hst)
    (by linarith [hs.1, ht.2])
  let i := timeFloor a d s n
  let j := timeCeil a d t n
  let u := timeGrid a d n i
  let v := timeGrid a d n j
  have huv₁ : s - timeStep d n < u ∧ u ≤ s :=
    ⟨(timeFloor_bounds hd hs.1 n).2, (timeFloor_bounds hd hs.1 n).1⟩
  have huv₂ : t ≤ v ∧ v < t + timeStep d n := timeCeil_bounds hd ht.1 n
  have hju : j ≤ 2 ^ n := timeCeil_le hd ht n
  have hu := timeGrid_mem a d hd (timeFloor_le hd hs n)
  have hv := timeGrid_mem a d hd hju
  have huv : u < v := huv₁.2.trans_lt (hst.trans_le huv₂.1)
  have hgap : j ≤ i + 10 := by
    apply timeGrid_gap (a := a) (n := n) hd
    change v - u ≤ (10 : ℝ) * timeStep d n
    linarith only [huv₁.1, huv₂.2, hn₂]
  have hboundu : s - (t-s) ≤ u := by linarith only [huv₁.1, hn₁, hst]
  have hboundv : v ≤ t + (t-s) := by linarith only [huv₂.2, hn₁, hst]
  have hmain := hgrid n i j ((timeGrid_strictMono a d hd n).lt_iff_lt.mp huv) hju hgap hboundu hboundv
  have hlo (p q : ℝ) (hp : u ≤ p) (hq : q ≤ v) (hpq : p ≤ q) :
      -D * K * (q-p) ^ β ≤ F p q := by
    rcases hpq.eq_or_lt with he | hlt
    · subst q
      rw [hzero, sub_self, Real.zero_rpow hβ.ne', mul_zero]
    · have hpm : p ∈ Icc a (a+d) := ⟨hu.1.trans hp, hpq.trans (hq.trans hv.2)⟩
      have hqm : q ∈ Icc a (a+d) := ⟨hpm.1.trans hpq, hq.trans hv.2⟩
      apply chain_lower hd hβ hD hpm hqm hlt hF hzero (hcont p q hlt)
      intro m i' j' hlt' hgap' hi' hj'
      have hmax : j' ≤ 2 ^ m := by
        have hlast : timeGrid a d m (2 ^ m) = a + d := by
          unfold timeGrid timeStep
          push_cast
          field_simp
        apply (timeGrid_strictMono a d hd m).le_iff_le.mp
        rw [hlast]
        exact hj'.trans hqm.2
      have he := (abs_le.mp (hgrid m i' j' hlt' hmax hgap'
        (hboundu.trans (hp.trans hi')) (hj'.trans (hq.trans hboundv)))).1
      simpa only [neg_mul] using he
  have hp0 : 0 ≤ D * K := mul_nonneg hD hK.le
  have hrp : timeStep d n ^ β ≤ (t-s) ^ β :=
    Real.rpow_le_rpow (timeStep_pos hd n).le (by linarith) hβ.le
  have hleft : -D * K * (t-s) ^ β ≤ F u s := (mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (sub_nonneg.mpr huv₁.2) (by linarith only [huv₁.1, hn₁, hst]) hβ.le)
    (show -D * K ≤ 0 by linarith only [hp0, neg_mul D K])).trans
    (hlo u s le_rfl (hst.le.trans huv₂.1) huv₁.2)
  have hright : -D * K * (t-s) ^ β ≤ F t v := (mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (sub_nonneg.mpr huv₂.1) (by linarith only [huv₂.2, hn₁, hst]) hβ.le)
    (show -D * K ≤ 0 by linarith only [hp0, neg_mul D K])).trans
    (hlo t v (huv₁.2.trans hst.le) le_rfl huv₂.1)
  have hup : F u v ≤ D * (t-s) ^ β :=
    (abs_le.mp hmain).2.trans (mul_le_mul_of_nonneg_left hrp hD)
  have hcomp := hF u s v huv₁.2 (hst.le.trans huv₂.1)
  have hcomp' := hF s t v hst.le huv₂.1
  have hlow := hlo s t huv₁.2 huv₂.1 hst.le
  have he : 3 + 4 / (1 - (2 : ℝ) ^ (-β)) = 1 + 2 * K := by
    dsimp [K]
    ring
  rw [he, abs_le]
  have hdpos : 0 ≤ D * (t - s) ^ β := mul_nonneg hD (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)
  have hkpos : 0 ≤ D * K * (t - s) ^ β := mul_nonneg hp0 (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)
  constructor
  · linarith only [hlow, hdpos, hkpos]
  · linarith only [hup, hleft, hright, hcomp, hcomp']

private noncomputable def line (s : ℝ) (x v : Plane) (u : ℝ) : Plane := x + (u - s) • v

private noncomputable def lineGain (L : Landscape) (s : ℝ) (x v : Plane) (u w : ℝ) : ℝ :=
  orderedValue L u w (line s x v u) (line s x v w) + ‖v‖ ^ 2 * (w-u) / 2

private theorem lineGain_eq (L : Landscape) (s : ℝ) (x v : Plane) (u w : ℝ) (h : u < w) :
    lineGain L s x v u w = landscapeGain L u w h (line s x v u) (line s x v w) := by
  unfold lineGain orderedValue landscapeGain
  rw [dite_eq_left h]
  have he : line s x v u - line s x v w = (u - w) • v := by
    unfold line
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    ring
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [(sub_pos.mpr h).ne']
  ring

private theorem lineGain_zero (L : Landscape) (s : ℝ) (x v : Plane) (u : ℝ) :
    lineGain L s x v u u = 0 := by
  simp only [lineGain, orderedValue, lt_irrefl, dite_false, sub_self, mul_zero, zero_div, add_zero]

private theorem lineGain_continuousAt (L : Landscape) (s : ℝ) (x v : Plane)
    (u w : ℝ) (h : u < w) :
    ContinuousAt (fun p : ℝ × ℝ => lineGain L s x v p.1 p.2) (u,w) := by
  have hc : Continuous (line s x v) := by unfold line; fun_prop
  have hm : Continuous (fun p : ℝ × ℝ => (p, (line s x v p.1, line s x v p.2))) :=
    continuous_id.prodMk ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  have ho := (continuousAt_orderedValue L h (line s x v u) (line s x v w)).comp
    (x := (u,w)) hm.continuousAt
  exact ho.add (by fun_prop)

private theorem lineGain_bound (L : Landscape)
    (hL : ∀ s u t : ℝ, ∀ hsu : s < u, ∀ hut : u < t, ∀ x z y,
      landscapeValue L s u hsu x z + landscapeValue L u t hut z y ≤
        landscapeValue L s t (hsu.trans hut) x y)
    (s : ℝ) (x v : Plane) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    lineGain L s x v a b + lineGain L s x v b c ≤ lineGain L s x v a c := by
  rcases hab.eq_or_lt with h | hab'
  · subst b
    rw [lineGain_zero, zero_add]
  rcases hbc.eq_or_lt with h | hbc'
  · subst c
    rw [lineGain_zero, add_zero]
  unfold lineGain orderedValue
  simp only [dite_eq_left hab', dite_eq_left hbc', dite_eq_left (hab'.trans hbc')]
  linarith only [hL a b c hab' hbc' (line s x v a) (line s x v b) (line s x v c)]

private theorem line_norm (s t u : ℝ) (hst : s < t) (x y : Plane)
    (hu : s - (t-s) ≤ u ∧ u ≤ t + (t-s)) :
    ‖line s x ((t-s)⁻¹ • (y-x)) u‖ ≤ 2 * (‖x‖ + ‖y‖) := by
  let θ : ℝ := (u-s) / (t-s)
  have he : line s x ((t-s)⁻¹ • (y-x)) u = (1-θ) • x + θ • y := by
    unfold line
    rw [smul_smul, ← div_eq_mul_inv]
    change x + θ • (y-x) = _
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hl : -1 ≤ θ := (le_div_iff₀ (sub_pos.mpr hst)).mpr (by linarith [hu.1])
  have hr : θ ≤ 2 := (div_le_iff₀ (sub_pos.mpr hst)).mpr (by linarith [hu.2])
  have h₁ : |1-θ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |θ| ≤ 2 := abs_le.mpr ⟨by linarith, hr⟩
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

/-- The window-grid bound controls the gain at every pair of times in the window. -/
public theorem gain_bound_of_grid {L : Landscape} {a d β α U : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (hα : 0 ≤ α) (hU : 0 ≤ U)
    (hL : ∀ s u t : ℝ, ∀ hsu : s < u, ∀ hut : u < t, ∀ x z y,
      landscapeValue L s u hsu x z + landscapeValue L u t hut z y ≤
        landscapeValue L s t (hsu.trans hut) x y)
    (hg : ∀ n i j : ℕ, ∀ hij : i < j, j ≤ 2 ^ n → j ≤ i+10 → ∀ x y : Plane,
      |landscapeGain L (timeGrid a d n i) (timeGrid a d n j)
        (timeGrid_strictMono a d hd n hij) x y| ≤
          U * timeStep d n ^ β * (1 + ‖x‖ + ‖y‖) ^ α) :
    ∀ s t : ℝ, ∀ hst : s < t, s ∈ Icc a (a+d) → t ∈ Icc a (a+d) → ∀ x y : Plane,
      |landscapeGain L s t hst x y| ≤
        ((4 : ℝ) ^ α * (3 + 4 / (1 - (2 : ℝ) ^ (-β))) * U) *
          (t-s) ^ β * (1 + ‖x‖ + ‖y‖) ^ α := by
  intro s t hst hs ht x y
  let v := (t-s)⁻¹ • (y-x)
  let F := lineGain L s x v
  let D := U * (4 : ℝ) ^ α * (1 + ‖x‖ + ‖y‖) ^ α
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hgs (n i j : ℕ) (hij : i < j) (hj : j ≤ 2^n) (hgap : j ≤ i+10)
      (hi : s - (t-s) ≤ timeGrid a d n i) (ht' : timeGrid a d n j ≤ t + (t-s)) :
      |F (timeGrid a d n i) (timeGrid a d n j)| ≤ D * timeStep d n ^ β := by
    have h := timeGrid_strictMono a d hd n hij
    let x' := line s x v (timeGrid a d n i)
    let y' := line s x v (timeGrid a d n j)
    have hx := line_norm s t _ hst x y ⟨hi, h.le.trans ht'⟩
    have hy := line_norm s t _ hst x y ⟨hi.trans h.le, ht'⟩
    have hwt : (1 + ‖x'‖ + ‖y'‖) ^ α ≤ (4 : ℝ) ^ α * (1 + ‖x‖ + ‖y‖) ^ α := by
      rw [← Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith only [hx,hy]) hα
    change |lineGain L s x v (timeGrid a d n i) (timeGrid a d n j)| ≤ _
    rw [lineGain_eq L s x v _ _ h]
    refine (hg n i j hij hj hgap x' y').trans ?_
    have he := mul_le_mul_of_nonneg_left hwt
      (mul_nonneg hU (Real.rpow_nonneg (timeStep_pos hd n).le β))
    exact he.trans_eq (by dsimp only [D]; ring)
  have hbound := chain_abs hd hβ hD hs ht hst (lineGain_bound L hL s x v)
    (lineGain_zero L s x v) (lineGain_continuousAt L s x v) hgs
  have hx : line s x v s = x := by simp only [line, sub_self, zero_smul, add_zero]
  have hy : line s x v t = y := by
    simp only [line, v, smul_smul, mul_inv_cancel₀ (sub_pos.mpr hst).ne', one_smul]
    abel
  have he : F s t = landscapeGain L s t hst x y := by
    dsimp only [F]
    rw [lineGain_eq L s x v _ _ hst, hx, hy]
  change |F s t| ≤ _ at hbound
  rw [he] at hbound
  exact hbound.trans_eq (by dsimp only [D]; ring)

end KPZ.WindowProof
