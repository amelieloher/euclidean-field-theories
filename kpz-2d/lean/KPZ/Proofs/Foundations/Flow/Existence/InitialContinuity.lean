module

public import KPZ.Proofs.Foundations.Flow.Existence.Drift
import KPZ.Proofs.Foundations.Flow.Existence.InitialHeat
import KPZ.Proofs.Foundations.Flow.Tools.MaxLaplacian
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Continuity at the initial time from a uniform trace

Use comparison as in Step 1 of the proof of Proposition 5.1 with smooth periodic
approximations of the initial height. Subtract the continuous noise
before taking a time derivative. At a spatial extremum of the difference,
the gradient terms cancel and the Laplacian has the appropriate sign.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Laplacian Topology

namespace KPZ.Foundations.FlowExistence

private theorem max_le_of_deriv_at_spatial_max {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t M C : ℝ} (hrt : r < t) (δ : ℝ → Plane → ℝ)
    (hc : ContinuousOn (fun p : ℝ × Plane => δ p.1 p.2) (Icc r t ×ˢ univ))
    (hp : ∀ q ∈ Icc r t, IsPeriodic l (δ q))
    (hi : ∀ x, δ r x ≤ M)
    (hd : ∀ q ∈ Ioc r t, ∀ x, IsLocalMax (δ q) x →
      ∃ D ≤ C, HasDerivAt (fun u => δ u x) D q) :
    ∀ x, δ t x ≤ M + C * (t - r) := by
  intro x
  apply le_of_forall_pos_le_add
  intro ε hε
  let k := ε / (t - r)
  have hk : 0 < k := div_pos hε (sub_pos.mpr hrt)
  let Q : Set (ℝ × Plane) := Icc r t ×ˢ Metric.closedBall 0 l.toReal
  let F (p : ℝ × Plane) := δ p.1 p.2 - (C + k) * (p.1 - r)
  have hcF : ContinuousOn F Q :=
    (hc.mono fun _ h => ⟨h.1, mem_univ _⟩).sub (by fun_prop)
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQne : Q.Nonempty := ⟨(r, 0), ⟨le_rfl, hrt.le⟩, Metric.mem_closedBall_self ENNReal.toReal_nonneg⟩
  obtain ⟨⟨q, y⟩, hq, hmax⟩ := hQ.exists_isMaxOn hQne hcF
  have hall (u : ℝ) (hu : u ∈ Icc r t) (z : Plane) : F (u, z) ≤ F (q, y) := by
    have hz : δ u (torusRep l z) = δ u z := by
      have H := hp u hu _ (WeightAux.torusRep_sub_mem l z) z
      rwa [add_sub_cancel] at H
    have hzK : torusRep l z ∈ Metric.closedBall 0 l.toReal := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Tools.norm_torusRep_le hl hlt z
    have H := hmax (show (u, torusRep l z) ∈ Q from ⟨hu, hzK⟩)
    exact (show F (u, torusRep l z) = F (u, z) by simp only [F, hz]) ▸ H
  have hqr : q = r := by
    by_contra hn
    have hq' : q ∈ Ioc r t := ⟨lt_of_le_of_ne hq.1.1 (Ne.symm hn), hq.1.2⟩
    have hloc : IsLocalMax (δ q) y := Eventually.of_forall fun z => by
      exact (sub_le_sub_iff_right _).mp (hall q hq.1 z)
    obtain ⟨D, hD, hD'⟩ := hd q hq' y hloc
    have hder : HasDerivAt (fun u => F (u, y)) (D - (C + k)) q := by
      change HasDerivAt ((fun u => δ u y) - (fun u => (C + k) * (u - r))) (D - (C + k)) q
      simpa only [id_eq, mul_one] using
        hD'.sub (((hasDerivAt_id q).sub_const r).const_mul (C + k))
    have htend := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono q (show Iio q ⊆ {q}ᶜ from fun _ h => ne_of_lt h))
    have hnonneg : 0 ≤ D - (C + k) := by
      apply ge_of_tendsto htend
      filter_upwards [Ioo_mem_nhdsLT hq'.1] with u hu
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hall u ⟨hu.1.le, hu.2.le.trans hq'.2⟩ y))
        (sub_nonpos.mpr hu.2.le)
    linarith only [hnonneg, hD, hk]
  have H := hall t ⟨hrt.le, le_rfl⟩ x
  have hK : k * (t - r) = ε := div_mul_cancel₀ _ (sub_pos.mpr hrt).ne'
  simp only [F, hqr, sub_self, mul_zero, add_mul, hK] at H
  linarith only [H, hi y]

private theorem continuousOn_kpzDrift {D : Set ℝ} {Y : ℝ → Height} (c : ℝ)
    (hJ : ∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (Y p.1) p.2) (D ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Plane => kpzDrift c (Y p.1) p.2) (D ×ˢ univ) := by
  have hLap : ContinuousOn (fun p : ℝ × Plane => (Δ (Y p.1 : Plane → ℝ)) p.2) (D ×ˢ univ) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuousOn_finsetSum _ fun i _ =>
      (continuous_eval_const _).comp_continuousOn (hJ 2)
  have hGrad : ContinuousOn (fun p : ℝ × Plane => ‖fderiv ℝ (Y p.1) p.2‖) (D ×ˢ univ) := by
    simpa only [norm_iteratedFDeriv_one] using (hJ 1).norm
  exact ((hLap.add (hGrad.pow 2)).sub (continuousOn_const (c := c))).div_const 2

public theorem continuousOn_height_eval {D : Set ℝ} {Y : ℝ → Height}
    (hJ : ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ 0 (Y p.1) p.2) (D ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Plane => Y p.1 p.2) (D ×ˢ univ) := by
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    (continuous_eval_const (0 : Fin 0 → Plane)).comp_continuousOn hJ

private theorem drift_deriv_at {s c : ℝ} {H W : ℝ → Height}
    (hJ : ∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (H p.1) p.2) (Ioi s ×ˢ univ))
    (he : ∀ r t, s < r → s < t → ∀ x,
      H t x = H r x + (∫ q in r..t, kpzDrift c (H q) x) + (W t x - W r x))
    {t : ℝ} (ht : s < t) (x : Plane) :
    HasDerivAt (fun q => H q x - W q x) (kpzDrift c (H t) x) t := by
  let F (q : ℝ) := kpzDrift c (H q) x
  have hF : ContinuousOn F (Ioi s) := by
    let j (q : ℝ) : ℝ × Plane := (q, x)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have Hc := continuousOn_kpzDrift (D := Ioi s) (Y := H) c hJ
    have hm : MapsTo j (Ioi s) (Ioi s ×ˢ univ) := fun q hq => ⟨hq, mem_univ _⟩
    change ContinuousOn ((fun p : ℝ × Plane => kpzDrift c (H p.1) p.2) ∘ j) (Ioi s)
    exact Hc.comp hj.continuousOn hm
  let r := (s + t) / 2
  have hr : s < r := by dsimp [r]; linarith
  have hrt : r ≤ t := by dsimp [r]; linarith
  have hI : Icc r t ⊆ Ioi s := fun _ h => hr.trans_le h.1
  have hi : IntervalIntegrable F volume r t := (hF.mono hI).intervalIntegrable_of_Icc hrt
  have hD := (intervalIntegral.integral_hasDerivAt_right hi
    (hF.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hF.continuousAt (Ioi_mem_nhds ht))).const_add
      (H r x - W r x)
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with q hq
  have heq := he r q hr hq x
  change H q x - W q x = H r x - W r x + (∫ u in r..q, F u)
  linarith only [heq]

private theorem kpz_extremum {c : ℝ} {u w : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) {x : Plane}
    (hm : IsLocalMax (u - w) x) : kpzDrift c u x ≤ kpzDrift c w x := by
  have hD := hm.fderiv_eq_zero
  rw [fderiv_sub (hu.differentiable (by decide) x) (hw.differentiable (by decide) x), sub_eq_zero] at hD
  have hL := Tools.laplacian_nonpos_of_isLocalMax (hu.sub hw) hm
  change (Δ (u - w)) x ≤ 0 at hL
  rw [hu.contDiffAt.laplacian_sub hw.contDiffAt] at hL
  simp only [kpzDrift, hD]
  linarith only [hL]

public theorem uniform_of_tendsto_periodic {ι : Type*} {L : Filter ι} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {V : ι → Height} {h : Height}
    (hp : ∀ᶠ i in L, IsPeriodic l (V i)) (hh : IsPeriodic l h)
    (ht : Tendsto V L (𝓝 h)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ x, ‖V i x - h x‖ < ε := by
  let K := Metric.closedBall (0 : Plane) l.toReal
  have hc := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht) K
    (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε, hp] with i hi hp x
  have hx : torusRep l x ∈ K := by
    change dist (torusRep l x) 0 ≤ _
    rw [dist_zero_right]
    exact Tools.norm_torusRep_le hl hlt x
  have H := hi _ hx
  rwa [dist_comm, dist_eq_norm, Tools.apply_torusRep hp x, Tools.apply_torusRep hh x] at H

/-- A positive-time solution whose heights converge uniformly along a sequence tending to the
initial time extends continuously to the given periodic height. -/
public theorem tendsto_initial_of_uniform_trace {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s c : ℝ} {H W : ℝ → Height} {h : Height} (hh : IsPeriodic l h)
    (hHp : ∀ t, s < t → IsPeriodic l (H t)) (hHs : ∀ t, s < t → ContDiff ℝ (⊤ : ℕ∞) (H t))
    (hHJ : ∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (H p.1) p.2) (Ioi s ×ˢ univ))
    (hWp : ∀ t, IsPeriodic l (W t)) (hWs : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (W t))
    (hWJ : ∀ j, Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (W p.1) p.2))
    (he : ∀ r t, s < r → s < t → ∀ x,
      H t x = H r x + (∫ q in r..t, kpzDrift c (H q) x) + (W t x - W r x))
    {q : ℕ → ℝ} (hq : ∀ n, s < q n) (hqt : Tendsto q atTop (𝓝 s))
    (htrace : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖H (q n) x - h x‖ < ε) :
    Tendsto H (𝓝[>] s) (𝓝 h) := by
  let K := Metric.closedBall (0 : Plane) l.toReal
  have hK := isCompact_closedBall (0 : Plane) l.toReal
  have hwc : Continuous W := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine ((continuous_eval_const (0 : Fin 0 → Plane)).comp (hWJ 0)).congr ?_
    intro p
    exact iteratedFDeriv_zero_apply _
  have hWsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝 s, ∀ x, ‖W t x - W s x‖ < ε :=
    uniform_of_tendsto_periodic hl hlt (Eventually.of_forall hWp) (hWp s) hwc.continuousAt ε hε
  have hU (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝[>] s, ∀ x, ‖H t x - h x‖ < ε := by
    let e := ε / 8
    have he₀ : 0 < e := by dsimp [e]; positivity
    obtain ⟨g, hg, hgs, hgclose⟩ := exists_smooth_periodic_approx hl hlt h hh he₀
    let Y (t : ℝ) := g + (W t - W s)
    have hYs (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Y t) := hgs.add ((hWs t).sub (hWs s))
    have hYp (t : ℝ) : IsPeriodic l (Y t) := by
      intro a ha x
      simp only [Y, ContinuousMap.add_apply, ContinuousMap.sub_apply, hg a ha, hWp _ a ha]
    have hYJ (j : ℕ) : Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (Y p.1) p.2) := by
      have H₁ : Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j g p.2) :=
        (hgs.continuous_iteratedFDeriv (by simp)).comp continuous_snd
      have H₂ : Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (W s) p.2) :=
        ((hWs s).continuous_iteratedFDeriv (by simp)).comp continuous_snd
      refine (H₁.add ((hWJ j).sub H₂)).congr ?_
      intro p
      have hA (t) : ContDiff ℝ j (W t) := (hWs t).of_le (by simp)
      have hB : ContDiff ℝ j g := hgs.of_le (by simp)
      have hC : ContDiff ℝ j (⇑(W p.1) - ⇑(W s)) := (hA _).sub (hA s)
      change _ = iteratedFDeriv ℝ j (⇑g + (⇑(W p.1) - ⇑(W s))) p.2
      rw [iteratedFDeriv_add hB hC, iteratedFDeriv_sub (hA _) (hA s)]
      rfl
    have hD := continuousOn_kpzDrift (D := univ) (Y := Y) c (fun j => (hYJ j).continuousOn)
    have hC := hD.mono (show Icc s (s + 1) ×ˢ K ⊆ univ ×ˢ univ from fun _ _ => ⟨trivial, trivial⟩)
    obtain ⟨C₀, hC₀⟩ := ((isCompact_Icc (a := s) (b := s + 1)).prod hK).exists_bound_of_continuousOn hC
    let C := max 0 C₀
    have hCp : 0 ≤ C := le_max_left _ _
    have hbound (t : ℝ) (ht : t ∈ Icc s (s + 1)) (x : Plane) :
        |kpzDrift c (Y t) x| ≤ C := by
      have hrep := kpzDrift_periodic c (hYp t) _ (WeightAux.torusRep_sub_mem l x) x
      rw [add_sub_cancel] at hrep
      have hx : torusRep l x ∈ K := by
        change dist (torusRep l x) 0 ≤ _
        rw [dist_zero_right]
        exact Tools.norm_torusRep_le hl hlt x
      rw [← hrep, ← Real.norm_eq_abs]
      exact (hC₀ (t, torusRep l x) ⟨ht, hx⟩).trans (le_max_right _ _)
    let δ (t : ℝ) (x : Plane) := H t x - Y t x
    have hδ (t : ℝ) (ht : s < t) (x : Plane) :
        HasDerivAt (fun u => δ u x) (kpzDrift c (H t) x) t := by
      have hd := (drift_deriv_at hHJ he ht x).sub_const (g x - W s x)
      apply hd.congr_of_eventuallyEq
      exact Eventually.of_forall fun u => by
        change H u x - (g x + (W u x - W s x)) = H u x - W u x - (g x - W s x)
        ring
    have hWnear := (hWsmall e he₀).filter_mono (nhdsWithin_le_nhds (s := Ioi s))
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] s, t < s + 1 ∧ C * (t - s) < e := by
      have h₁ : Continuous (fun t : ℝ => C * (t - s)) := continuous_const.mul (continuous_id.sub continuous_const)
      have h₂ : C * (s - s) < e := by simpa only [sub_self, mul_zero] using he₀
      have htop : ∀ᶠ t : ℝ in 𝓝 s, t < s + 1 := Iio_mem_nhds (by linarith)
      have hbot : ∀ᶠ t : ℝ in 𝓝 s, C * (t - s) < e := h₁.continuousAt (Iio_mem_nhds h₂)
      exact (htop.and hbot).filter_mono nhdsWithin_le_nhds
    filter_upwards [hWnear, hsmall, self_mem_nhdsWithin] with t hw ht hts x
    obtain ⟨n, hn₁, hn₂, hn₃⟩ := ((htrace e he₀).and
      ((hqt.eventually_lt_const hts).and (hqt.eventually (hWsmall e he₀)))).exists
    let r := q n
    have hr : s < r := hq n
    have hrt : r < t := hn₂
    have hδC : ContinuousOn (fun p : ℝ × Plane => δ p.1 p.2) (Icc r t ×ˢ univ) :=
      ((continuousOn_height_eval (hHJ 0)).mono fun _ hp => ⟨hr.trans_le hp.1.1, hp.2⟩).sub
        ((continuousOn_height_eval (D := univ) (hYJ 0).continuousOn).mono
          fun _ hp => ⟨trivial, hp.2⟩)
    have hδp (u : ℝ) (hu : u ∈ Icc r t) : IsPeriodic l (δ u) := by
      intro a ha y
      simp only [δ, hHp u (hr.trans_le hu.1) a ha, hYp u a ha]
    have hinit (y : Plane) : |δ r y| ≤ 3 * e := by
      have H₁ := hn₁ y
      have H₂ := hgclose y
      have H₃ := hn₃ y
      rw [Real.norm_eq_abs] at H₁ H₂ H₃
      rw [show δ r y = ((H r y - h y) - (g y - h y)) - (W r y - W s y) from by
        simp only [δ, Y, ContinuousMap.add_apply, ContinuousMap.sub_apply]; ring]
      calc
        _ ≤ |H r y - h y| + |g y - h y| + |W r y - W s y| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ _ := by change |H (q n) y - h y| + _ + |W (q n) y - W s y| ≤ _
                    linarith only [H₁, H₂, H₃]
    have hplus := max_le_of_deriv_at_spatial_max hl hlt hrt δ hδC hδp
      (fun y => (le_abs_self _).trans (hinit y)) (C := C) (fun u hu y hm => by
        have hu' := hr.trans hu.1
        have hdiff : IsLocalMax (⇑(H u) - ⇑(Y u)) y := hm
        have hle := kpz_extremum (c := c) ((hHs u hu').of_le (by simp)) ((hYs u).of_le (by simp)) hdiff
        exact ⟨_, hle.trans ((le_abs_self _).trans (hbound u ⟨hu'.le, hu.2.trans ht.1.le⟩ y)), hδ u hu' y⟩) x
    have hminus := max_le_of_deriv_at_spatial_max hl hlt hrt (fun u y => -δ u y) hδC.neg
      (fun u hu a ha y => congrArg Neg.neg (hδp u hu a ha y))
      (fun y => (neg_le_abs _).trans (hinit y)) (C := C) (fun u hu y hm => by
        have hu' := hr.trans hu.1
        have hdiff : IsLocalMax (⇑(Y u) - ⇑(H u)) y := by
          change IsLocalMax (fun y => Y u y - H u y) y
          simpa only [δ, neg_sub] using hm
        have hle := kpz_extremum (c := c) ((hYs u).of_le (by simp)) ((hHs u hu').of_le (by simp)) hdiff
        exact ⟨_, (neg_le_neg hle).trans ((neg_le_abs _).trans (hbound u ⟨hu'.le, hu.2.trans ht.1.le⟩ y)),
          (hδ u hu' y).neg⟩) x
    have hδbound : |δ t x| ≤ 3 * e + C * (t - r) := abs_le.2 ⟨by linarith only [hminus], hplus⟩
    have hterm : C * (t - r) ≤ C * (t - s) := mul_le_mul_of_nonneg_left (by linarith only [hr]) hCp
    have hwx := hw x
    have hgx := hgclose x
    rw [Real.norm_eq_abs] at hwx hgx ⊢
    have hshape : H t x - h x = δ t x + (g x - h x) + (W t x - W s x) := by
      simp only [δ, Y, ContinuousMap.add_apply, ContinuousMap.sub_apply]
      ring
    rw [hshape]
    calc
      _ ≤ |δ t x| + |g x - h x| + |W t x - W s x| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ < ε := by dsimp [e] at hδbound hwx hgx ht
                  linarith only [hδbound, hterm, ht.2, hwx, hgx, hε]
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K _
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε => (hU ε hε).mono fun t ht x _ => by
    rw [dist_comm, dist_eq_norm]
    exact ht x

end KPZ.Foundations.FlowExistence
