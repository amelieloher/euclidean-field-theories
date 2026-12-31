module

public import KPZ.Proofs.Sec11.GoodScales.Coordinates
import KPZ.Statements.Sec11.LimitInstances
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Simultaneous two-ended composition from the fixed-time identity and local window bounds. -/

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace KPZ.GoodScalesProof

private abbrev Triple := {p : ℝ × ℝ × ℝ // p.1 < p.2.1 ∧ p.2.1 < p.2.2}
private abbrev s (p : Triple) := p.1.1
private abbrev u (p : Triple) := p.1.2.1
private abbrev t (p : Triple) := p.1.2.2

private def rationalTriples : Set Triple := {p | ∃ (a b c : ℚ), s p = a ∧ u p = b ∧ t p = c}

private theorem dense_rationalTriples : Dense rationalTriples := by
  let R : Set (ℝ × ℝ × ℝ) := Set.range (Prod.map (fun x : ℚ => (x : ℝ))
    (Prod.map (fun x : ℚ => (x : ℝ)) (fun x : ℚ => (x : ℝ))))
  have hR : Dense R := Rat.denseRange_cast.prodMap (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 < p.2.2} :=
    (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  have hd := hR.preimage hopen.isOpenEmbedding_subtypeVal.isOpenMap
  apply hd.mono
  rintro p ⟨⟨a,b,c⟩, h⟩
  exact ⟨a,b,c, congrArg Prod.fst h.symm, congrArg (Prod.fst ∘ Prod.snd) h.symm,
    congrArg (Prod.snd ∘ Prod.snd) h.symm⟩

private theorem composition_continuous (L : Landscape)
    (hwindow : ∀ R : ℕ, ∃ U : ℝ, 0 ≤ U ∧ ∀ (s t : ℝ) (hst : s < t),
      -(R : ℝ) ≤ s → t ≤ R → ∀ x y, |landscapeGain L s t hst x y| ≤ U * (1 + ‖x‖ + ‖y‖))
    (hrat : ∀ (a b c : ℚ) (hab : (a : ℝ) < b) (hbc : (b : ℝ) < c),
      HasMaxCompositionAt L a b c hab hbc) :
    ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut := by
  intro a b c hab hbc x y
  let p₀ : Triple := ⟨(a,b,c),hab,hbc⟩
  let f (p : Triple) (z : Plane) :=
    landscapeValue L (s p) (u p) p.2.1 x z + landscapeValue L (u p) (t p) p.2.2 z y
  let g (p : Triple) := landscapeValue L (s p) (t p) (p.2.1.trans p.2.2) x y
  have hf : Continuous (fun p : Triple × Plane => f p.1 p.2) := by
    unfold f landscapeValue
    fun_prop
  have hg : Continuous g := by
    unfold g landscapeValue
    fun_prop
  have hrat' (p : Triple) (hp : p ∈ rationalTriples) : IsAttainedMax (f p) (g p) := by
    obtain ⟨a',b',c',ha,hb,hc⟩ := hp
    obtain ⟨⟨s',u',t'⟩, hsu, hut⟩ := p
    dsimp only [s, u, t] at ha hb hc
    subst s' u' t'
    exact hrat a' b' c' hsu hut x y
  have hupper (z : Plane) : f p₀ z ≤ g p₀ := by
    have hc : IsClosed {p : Triple | f p z ≤ g p} :=
      isClosed_le (hf.comp (continuous_id.prodMk continuous_const)) hg
    exact hc.closure_subset_iff.mpr (fun p hp => (hrat' p hp).1 z) (dense_rationalTriples p₀)
  obtain ⟨R, hR⟩ := exists_nat_gt (max (max (-a) c) 1)
  have hRp : (0 : ℝ) < R := zero_lt_one.trans ((le_max_right _ _).trans_lt hR)
  obtain ⟨U, hU, hgain⟩ := hwindow R
  let M := |g p₀| + 1
  let D := U * (2 + ‖x‖ + ‖y‖)
  let K := max (2 * ‖x‖) (max 1 (16 * R * (D + 2 * U + M + 1)))
  have hK : 0 ≤ K := zero_le_one.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hconf (p : Triple) (hps : -(R : ℝ) ≤ s p) (hpt : t p ≤ R)
      (z : Plane) (hz : K < ‖z‖) : f p z < -M := by
    have hdur : 2 * (u p - s p) ≤ 4 * (R : ℝ) := by linarith [p.2.2]
    have hdurp : 0 < 2 * (u p - s p) := by linarith [p.2.1]
    have hnorm : ‖z‖ / 2 ≤ ‖x - z‖ := by
      have h := norm_sub_le x (x - z)
      rw [sub_sub_cancel] at h
      linarith [(le_max_left (2 * ‖x‖) (max 1 (16 * R * (D + 2 * U + M + 1)))).trans hz.le]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖z‖ / 2) hnorm 2
    have hcost : ‖z‖ ^ 2 / (16 * R) ≤ ‖x - z‖ ^ 2 / (2 * (u p - s p)) := by
      calc
        ‖z‖ ^ 2 / (16 * R) = (‖z‖ / 2) ^ 2 / (4 * R) := by ring
        _ ≤ ‖x - z‖ ^ 2 / (4 * R) := div_le_div_of_nonneg_right hsq (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hdurp hdur
    have hfirst := (le_abs_self _).trans (hgain (s p) (u p) p.2.1 hps (p.2.2.le.trans hpt) x z)
    have hsecond := (le_abs_self _).trans (hgain (u p) (t p) p.2.2 (hps.trans p.2.1.le) hpt z y)
    have hp₂ : 0 ≤ ‖z - y‖ ^ 2 / (2 * (t p - u p)) := by
      exact div_nonneg (sq_nonneg _) (by linarith [p.2.2])
    have hlin : f p z ≤ D + 2 * U * ‖z‖ - ‖z‖ ^ 2 / (16 * R) := by
      dsimp only [f, D]
      unfold landscapeGain at hfirst hsecond
      linarith only [hfirst, hsecond, hp₂, hcost]
    have hz1 : 1 ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hz.le
    have hzK : D + 2 * U + M + 1 < ‖z‖ / (16 * R) :=
      (lt_div_iff₀ (by positivity)).2 (by
        rw [mul_comm]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz)
    have hmul := mul_lt_mul_of_pos_right hzK (lt_of_lt_of_le zero_lt_one hz1)
    have hDn : 0 ≤ D := by positivity
    have hMn : 0 ≤ M := by positivity
    have hlin' := mul_nonneg (show 0 ≤ D + M + 1 by linarith) (sub_nonneg.mpr hz1)
    have he : ‖z‖ / (16 * R) * ‖z‖ = ‖z‖ ^ 2 / (16 * R) := by ring
    linarith only [hlin, hmul, hlin', he]
  let Ball := Metric.closedBall (0 : Plane) K
  let : CompactSpace Ball := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A : Set (Triple × Ball) := {p | f p.1 p.2 = g p.1}
  have hA : IsClosed A :=
    isClosed_eq (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (hg.comp continuous_fst)
  have hC : IsClosed (Prod.fst '' A) := isClosedMap_fst_of_compactSpace _ hA
  have hnb : {p : Triple | -(R : ℝ) < s p ∧ t p < R ∧ -M < g p} ∈ 𝓝 p₀ := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const (show Continuous s by fun_prop)).inter
        ((isOpen_lt (show Continuous t by fun_prop) continuous_const).inter (isOpen_lt continuous_const hg))
    · exact ⟨by change -(R : ℝ) < a; linarith [(le_max_left (-a) c).trans (le_max_left _ 1)],
        (le_max_right (-a) c |>.trans (le_max_left _ 1)).trans_lt hR,
        by dsimp [M]; linarith [neg_le_abs (g p₀)]⟩
  have hc : p₀ ∈ closure (Prod.fst '' A) := by
    apply mem_closure_iff_nhds.2
    intro N hN
    obtain ⟨p, hp⟩ := mem_closure_iff_nhds.1 (dense_rationalTriples p₀) _ (inter_mem hN hnb)
    have hn := hp.1.2
    obtain ⟨z,hz⟩ := (hrat' p hp.2).2
    have hzb : z ∈ Ball := by
      change z ∈ Metric.closedBall (0 : Plane) K
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! h
      have hh := hconf p hn.1.le hn.2.1.le z h
      linarith [hn.2.2]
    exact ⟨p, hp.1.1, ⟨(p,⟨z,hzb⟩), hz, rfl⟩⟩
  obtain ⟨⟨p,z⟩, hz, hp⟩ := closure_minimal subset_rfl hC hc
  change p = p₀ at hp
  subst p
  exact ⟨hupper, z, hz⟩

public theorem ae_composition {η : Mollifier} {Cw δ α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight}
    (hδ : 0 < δ) (hα1 : α ≤ 1)
    (hfixed : ∀ (a b c : ℝ) (hab : a < b) (hbc : b < c),
      ∀ᵐ ω ∂P, HasMaxCompositionAt (Z ω).1 a b c hab hbc)
    (hq : ∀ (r : ℝ) (hr : 0 < r), 0 < limitSize P (fun ω => (Z ω).1) r hr ∧
      IsStrongLimit η Cw P (fun ω => rescaleLimit r (limitSize P (fun ω => (Z ω).1) r hr) hr (Z ω)))
    (hwind : ∀ (F : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P F →
      ∃ U : Ω → ℝ, (∀ ω, 1 ≤ U ω) ∧ ∀ᵐ ω ∂P,
        ∀ (s t : ℝ) (hst : s < t), s ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 → ∀ x y,
          |landscapeGain (F ω).1 s t hst x y| ≤ U ω * (t - s) ^ (δ / 2) * (1 + ‖x‖ + ‖y‖) ^ α) :
    ∀ᵐ ω ∂P, ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
      HasMaxCompositionAt (Z ω).1 s u t hsu hut := by
  have hrat : ∀ᵐ ω ∂P, ∀ (a b c : ℚ) (hab : (a : ℝ) < b) (hbc : (b : ℝ) < c),
      HasMaxCompositionAt (Z ω).1 a b c hab hbc := by
    simp only [ae_all_iff]
    exact fun a b c hab hbc => hfixed a b c hab hbc
  have hwindow (R : ℕ) : ∀ᵐ ω ∂P, ∃ U : ℝ, 0 ≤ U ∧ ∀ (s t : ℝ) (hst : s < t),
      -(R : ℝ) ≤ s → t ≤ R → ∀ x y, |landscapeGain (Z ω).1 s t hst x y| ≤ U * (1 + ‖x‖ + ‖y‖) := by
    let r : ℝ := R + 1
    have hr : 0 < r := by positivity
    let q := limitSize P (fun ω => (Z ω).1) r hr
    obtain ⟨hq0, hF⟩ := hq r hr
    let b := Real.sqrt (r * q)
    have hb : 0 < b := Real.sqrt_pos.2 (mul_pos hr hq0)
    obtain ⟨U,hU,hwin⟩ := hwind _ hF
    filter_upwards [hwin] with ω hw
    have hU0 : 0 ≤ U ω := zero_le_one.trans (hU ω)
    refine ⟨q * U ω * 2 ^ (δ / 2) * max 1 b⁻¹, by positivity, ?_⟩
    intro s t hst hs ht x y
    have hs' : s / r ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hr).2 (by dsimp [r]; linarith),
      (div_le_iff₀ hr).2 (by dsimp [r]; linarith)⟩
    have ht' : t / r ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hr).2 (by dsimp [r]; linarith),
      (div_le_iff₀ hr).2 (by dsimp [r]; linarith)⟩
    have hst' := div_lt_div_of_pos_right hst hr
    have htime (a : ℝ) : r * (a / r) = a := by field_simp
    have hxy (z : Plane) : √(r * q) • (b⁻¹ • z) = z := by
      rw [smul_smul, show √(r * q) * b⁻¹ = 1 from mul_inv_cancel₀ hb.ne', one_smul]
    have h := hw _ _ hst' hs' ht' (b⁻¹ • x) (b⁻¹ • y)
    change |landscapeGain (rescaleLimit r q hr (Z ω)).1 _ _ hst' _ _| ≤ _ at h
    simp only [gain_rescale r q hr hq0, htime, hxy, ← div_eq_inv_mul, abs_div, abs_of_pos (show 0 < q from hq0)] at h
    have hA : 1 ≤ 1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖ := by
      linarith only [norm_nonneg (b⁻¹ • x), norm_nonneg (b⁻¹ • y)]
    have hweight : (1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖) ^ α ≤ max 1 b⁻¹ * (1 + ‖x‖ + ‖y‖) := by
      calc
        _ ≤ (1 + ‖b⁻¹ • x‖ + ‖b⁻¹ • y‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA hα1
        _ = 1 + b⁻¹ * ‖x‖ + b⁻¹ * ‖y‖ := by
          simp only [Real.rpow_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
        _ ≤ _ := by
          have hx := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b⁻¹) (norm_nonneg x)
          have hy := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b⁻¹) (norm_nonneg y)
          linarith only [hx, hy, le_max_left 1 b⁻¹]
    have hdur : (t / r - s / r) ^ (δ / 2) ≤ 2 ^ (δ / 2) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hst'.le) (by linarith [hs'.1, ht'.2]) (by positivity)
    apply (div_le_iff₀ hq0).mp at h
    refine h.trans ?_
    calc
      _ ≤ U ω * 2 ^ (δ / 2) * (max 1 b⁻¹ * (1 + ‖x‖ + ‖y‖)) * q := by gcongr
      _ = _ := by ring
  filter_upwards [hrat, ae_all_iff.mpr hwindow] with ω hr hw using
    composition_continuous (Z ω).1 hw hr

end KPZ.GoodScalesProof
