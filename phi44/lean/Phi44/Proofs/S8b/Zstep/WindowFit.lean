module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S8b.Zstep.Coordinates
import Phi44.Proofs.S8b.Zstep.FlowTransport
import Phi44.Proofs.S8b.Zstep.JetAlgebra
import Phi44.Proofs.S8b.Zstep.ReferenceData
import Phi44.Proofs.S8b.Zstep.WindowBounds
import Mathlib.Tactic.ClearExcept

/-! # The fitted families at the two levels of the step (paper line 2213) -/

open Filter MeasureTheory
open scoped Topology ContDiff

namespace Phi44.Proofs

public theorem zstep_stop_sched_le {b M : ℕ} {θ : ℝ} (s : Stop b θ M) {j : ℕ} (hj : j ≤ s.n) :
    s.sched j ≤ θ := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := s.three_le_b; omega)
  calc
    _ ≤ s.θ' * 1 := mul_le_mul_of_nonneg_left (zpow_le_one_of_nonpos₀ hb (by omega)) s.θ'_pos.le
    _ ≤ _ := by simpa only [mul_one] using s.upper

public theorem zstep_eventually_lt_zero {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (ha : f 0 < a) : ∀ᶠ g in 𝓝[>] (0 : ℝ), f g < a :=
  ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const ha

/-- The window and the positive fitted slopes give smooth fitted coordinates
on the interval, with the fit inequalities at every candidate stiffness. -/
public theorem zstep_fitted_families_of (h1 : FittedEquation.Stmt) (h2 : OneStep.partA.Stmt)
    (h9 : ReferenceTotals.partRef.Stmt) (h14 : FlowGaussianAverages.Stmt) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
    ∀ᶠ ρ' in 𝓝[>] (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ K > (0 : ℝ), ∀ A ≥ (1 : ℝ), ∀ᶠ K' in atTop, ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
    ∀ a : ℝ, 0 ≤ a → ∀ α β : ℝ, ∀ ν r gm : ℝ → ℝ,
      (∀ l ∈ Set.Ioo α β, a ≤ A * gm l ∧
        InWindow b m (b * levelSide Q b M (m + 1)) ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩
          (s.sched m) K K' g a (stepEnergy b Q M l g m) (ν l) (r l) (gm l)) →
      let I := Set.Ioo α β
      let N := levelSide Q b M m
      let N' := levelSide Q b M (m + 1)
      let H (l : ℝ) := flowEnergy b Q M l g m
      let H' (l : ℝ) := flowEnergy b Q M l g (m + 1)
      let t := s.sched m
      let t' := s.sched (m + 1)
      ContDiffOn ℝ 1 ν I ∧ ContDiffOn ℝ 1 r I ∧ ContDiffOn ℝ 1 gm I ∧
      (∀ l ∈ I, ν l ∈ Set.Ioo (1 / 2 : ℝ) 2) ∧
      (∀ l ∈ I, ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2,
        ∃ d : ℝ, 1 / 2 ≤ d ∧ HasDerivWithinAt (coordPsi b m N t (H l)) d (Set.Icc (1 / 2) 2) v) ∧
      ∃ ν' r' g' : ℝ → ℝ, ContDiffOn ℝ 1 ν' I ∧ ContDiffOn ℝ 1 r' I ∧ ContDiffOn ℝ 1 g' I ∧
        (∀ l ∈ I, IsCoords b (m + 1) N' θ t' (H' l) (ν' l) (r' l) (g' l)) ∧
        (∀ l ∈ I, ν' l ∈ Set.Ioo (1 / 2 : ℝ) 2) ∧
        (∀ l ∈ I, ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2,
          ∃ d : ℝ, 1 / 2 ≤ d ∧ HasDerivWithinAt (coordPsi b (m + 1) N' t' (H' l)) d (Set.Icc (1 / 2) 2) v) := by
  classical
  have hTot := zstep_reference_totals h9
  obtain ⟨cRef, hcRef, CRef, hCRef, hRef⟩ := zstep_reference_data
  unfold OneStep.partA.Stmt at h2
  unfold FittedEquation.Stmt at h1
  filter_upwards [h2] with ρ h2
  filter_upwards [h2] with κ h2
  filter_upwards [h2] with δ h2
  filter_upwards [h2] with Λ h2
  filter_upwards [h1, h2, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hcRef))] with ρ' h1 h2 hρ' hrate
  have hρ' : 0 < ρ' := hρ'
  have hrate : ρ' < cRef / 2 := hrate
  filter_upwards [h2, eventually_ge_atTop (3 : ℕ)] with b h2 hb
  intro _ ho
  have h1 := h1 b hb ho
  obtain ⟨C₀, hC₀, h2⟩ := h2 ho
  filter_upwards [h1, h2, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with θ h1 h2 hθ
  obtain ⟨η, hη, h1⟩ := h1
  filter_upwards [h2] with Λ' h2
  filter_upwards [h2] with ς h2
  intro Q _ hQ
  obtain ⟨_, _, h2⟩ := h2 Q hQ
  intro K hK A hA
  obtain ⟨CAStep, hCAStep, h2⟩ := h2 K hK A hA
  filter_upwards [h2, eventually_ge_atTop (1 : ℝ)] with K' h2 hK'
  have hK'₀ : 0 < K' := zero_lt_one.trans_le hK'
  obtain ⟨_, _, h2⟩ := h2
  let W := (2 * (1 - Real.exp (-(ρ' / 2)))⁻¹) ^ 4
  let CFine := ς ^ 2 * K ^ 2 + 2 * W * K ^ 3
  have hCFine : 0 ≤ CFine := by dsimp [CFine, W]; positivity
  have h₁ := zstep_eventually_lt_zero (f := fun g => CFine * (2 * g)) (by fun_prop)
    (by simpa using hη : CFine * (2 * 0) < η)
  have h₂ := zstep_eventually_lt_zero
    (f := fun g => K' * (2 * g) ^ 2 + 2 * (K' * (2 * g) ^ 2 + A * (2 * g)) * CRef)
    (by fun_prop) (by simpa using hη : K' * (2 * 0) ^ 2 +
      2 * (K' * (2 * 0) ^ 2 + A * (2 * 0)) * CRef < η)
  have h₃ := zstep_eventually_lt_zero
    (f := fun g => CAStep * ((2 * g) ^ 2 + K' * (2 * g) ^ 3) + C₀ * K' * (2 * g) ^ 2)
    (by fun_prop) (by norm_num : CAStep * ((2 * 0) ^ 2 + K' * (2 * 0) ^ 3) + C₀ * K' * (2 * 0) ^ 2 < 1 / 4)
  filter_upwards [h2, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), h₁, h₂, h₃]
    with g h2 hg h₁ h₂ hgν
  have hg₁ : 2 * g ≤ 1 := by linarith [hg.2]
  have hg₄ := h₁.le
  have hgB := h₂.le
  have hg : 0 < g := hg.1
  clear * - ρ κ δ Λ ρ' b θ Λ' ς Q K A K' g hb ho hθ hQ hK hA hK'₀ hg hg₁ hg₄ hgB hgν
    hη hTot hRef CRef hCRef cRef hρ' hrate C₀ hC₀ CAStep hCAStep CFine hCFine h1 h2 h14 W
  intro M s m hm a ha α β ν r gm hw
  let I := Set.Ioo α β
  let N := levelSide Q b M m
  let N' := levelSide Q b M (m + 1)
  let t := s.sched m
  let t' := s.sched (m + 1)
  let H (u : ℝ) := flowEnergy b Q M u g m
  let H' (u : ℝ) := flowEnergy b Q M u g (m + 1)
  let Hs (u : ℝ) := stepEnergy b Q M u g m
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩
  have hM : m + 1 ≤ M := (Nat.succ_le_of_lt hm).trans s.n_le
  have hNe : Even N := hQ.2.2.1.mul_right _
  have hNe' : Even N' := hQ.2.2.1.mul_right _
  have htθ : t ≤ θ := zstep_stop_sched_le s hm.le
  have htθ' : t' ≤ θ := zstep_stop_sched_le s (Nat.succ_le_of_lt hm)
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos _, htθ.trans (hθ.2.trans (by norm_num))⟩
  have ht' : t' ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos _, htθ'.trans (hθ.2.trans (by norm_num))⟩
  have hsz : 1 ≤ t * (N : ℝ) ^ 2 := s.one_le_sched_mul_sq hQ (Nat.le_of_succ_le hM)
  have hsz' : 1 ≤ t' * (N' : ℝ) ^ 2 := s.one_le_sched_mul_sq hQ hM
  have hms : t' = (b : ℝ) ^ 2 * t := s.sched_succ (NeZero.ne b) m
  have hwin (l : ℝ) (hl : l ∈ I) : InWindow b m N cst t K K' g a (H l) (ν l) (r l) (gm l) :=
    (zstep_window_flow hM).mp (hw l hl).2
  have hcoords (l : ℝ) (hl : l ∈ I) := (hwin l hl).2.2.1
  have hgml (l : ℝ) (hl : l ∈ I) : 0 < gm l ∧ gm l ≤ 2 * g :=
    ⟨(hwin l hl).2.2.2.2.1, (hwin l hl).2.2.2.2.2.1⟩
  have hνI (l : ℝ) (hl : l ∈ I) : ν l ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
    have h := abs_le.mp (hwin l hl).2.2.2.2.2.2.1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hνmid (l : ℝ) (hl : l ∈ I) : ν l ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    ⟨(by norm_num : (1 : ℝ) / 2 < 3 / 4).trans_le (hνI l hl).1,
      (hνI l hl).2.trans_lt (by norm_num)⟩
  have hfine₄ (l : ℝ) (hl : l ∈ I) : DerivBound ρ' 4 (H l) (CFine * gm l) :=
    zstep_window_fourth_bound (hwin l hl) hρ' hK ((hgml l hl).2.trans hg₁)
  have hfineB (l : ℝ) (hl : l ∈ I) (x y : TorusSite N) :
      |coordB b m N t (H l) (ν l) x y| ≤ η * env ρ' 1 ![x, y] := by
    have hKT (x y : TorusSite N) : |refInvDerivT b m N (ν l) t x y| ≤ CRef * env ρ' 1 ![x, y] := by
      have hh := ((hRef b hb ho).1 N hNe m (ν l) (hcoords l hl).2.1 t ht).2.2.2.2.2.1 x y
      have he : Real.exp (-cRef * torusDist x y) ≤ env ρ' 1 ![x, y] := by
        refine (Real.exp_le_exp.mpr ?_).trans (zstep_exp_dist_le_env ρ' x y)
        have hle : ρ' ≤ cRef := by linarith
        exact mul_le_mul_of_nonneg_right (neg_le_neg hle) (Real.sqrt_nonneg _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he hCRef.le)
      exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hh
    have h := zstep_window_coordB_bound (hwin l hl) hKT x y
    have hp := pow_le_pow_left₀ (hgml l hl).1.le (hgml l hl).2 2
    have hm₂ := mul_le_mul_of_nonneg_left hp hK'₀.le
    have ha₂ := (hw l hl).1.trans (mul_le_mul_of_nonneg_left (hgml l hl).2 (by linarith))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · nlinarith only [hm₂, ha₂, hCRef.le, hgB,
        mul_le_mul_of_nonneg_right (add_le_add hm₂ ha₂) hCRef.le]
    · unfold env
      exact Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (Real.exp_nonneg _)
  have hfineSlope (l : ℝ) (hl : l ∈ I) (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
      ∃ d : ℝ, 1 / 2 ≤ d ∧ HasDerivWithinAt (coordPsi b m N t (H l)) d (Set.Icc (1 / 2) 2) v := by
    have h₆ (w : ℝ) (hw₁ : w ∈ Set.Icc (1 / 2 : ℝ) 2) (_ : coordPsi b m N t (H l) w = 0)
        (xs : Fin 6 → TorusSite N) :
        Integrable (fun φ => derivEntry 6 (H l) φ xs) (refLaw b m N w t) :=
      (h14 b Q M hb ho hQ.2.2.1 l g hg m (Nat.le_of_succ_le hM) w hw₁ t ht 6 (by simp) xs).2.1
    have hb4 := zstep_jet_mono (hfine₄ l hl)
      ((mul_le_mul_of_nonneg_left (hgml l hl).2 hCFine).trans hg₄)
    obtain ⟨D, _, hD⟩ := (h1 N hNe m t (H l) (hcoords l hl).1 h₆ (ν l) (hνI l hl) (hfineB l hl) hb4).1
    exact ⟨D v, (hD v hv).2, (hD v hv).1⟩
  let step l (hl : l ∈ I) := h2 M s m hm (Hs l) (ν l) (r l) (gm l) a ha (hw l hl).1 (hw l hl).2
  have hNext := fun l (hl : l ∈ I) => (step l hl).2.2.2.2.2.1.exists
  choose v hv using hNext
  let c' (l : ℝ) : ℝ × ℝ × ℝ := if hl : l ∈ I then v l hl else 0
  let ν' (l : ℝ) := (c' l).1
  let r' (l : ℝ) := (c' l).2.1
  let g' (l : ℝ) := (c' l).2.2
  have hcoords' (l : ℝ) (hl : l ∈ I) : IsCoords b (m + 1) N' θ t' (H' l) (ν' l) (r' l) (g' l) := by
    rw [show H' l = rgStep b N' (Hs l) from flowEnergy_succ b Q M l g m hM]
    simpa only [ν', r', g', c', dite_eq_left hl] using hv l hl
  have hνdiff (l : ℝ) (hl : l ∈ I) := (step l hl).2.2.2.2.2.2.2 (ν' l) (r' l) (g' l)
    (by simpa only [H', flowEnergy_succ b Q M l g m hM] using hcoords' l hl)
  have hνmid' (l : ℝ) (hl : l ∈ I) : ν' l ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
    have hm₂ := pow_le_pow_left₀ (hgml l hl).1.le (hgml l hl).2 2
    have hm₃ := pow_le_pow_left₀ (hgml l hl).1.le (hgml l hl).2 3
    have htt := pow_le_pow_left₀ ht.1.le ht.2 2
    have he := (hνdiff l hl).1
    have hd : |ν' l - ν l| < 1 / 4 := by
      refine lt_of_le_of_lt (he.trans ?_) hgν
      have hc₁ := mul_le_mul_of_nonneg_left (add_le_add hm₂ (mul_le_mul_of_nonneg_left hm₃ hK'₀.le)) hCAStep.le
      have hc₂ := mul_le_mul (by simpa using htt : t ^ 2 ≤ 1) hm₂ (sq_nonneg _) (by norm_num)
      have hc₃ := mul_le_mul_of_nonneg_left hc₂ (mul_nonneg hC₀.le hK'₀.le)
      linarith only [hc₁, hc₃, show C₀ * K' * t ^ 2 * gm l ^ 2 = (C₀ * K') * (t ^ 2 * gm l ^ 2) by ring]
    have hn := abs_lt.mp hd
    exact ⟨by linarith [(hνI l hl).1, hn.1], by linarith [(hνI l hl).2, hn.2]⟩
  have hcoarseSlope (l : ℝ) (hl : l ∈ I) (w : ℝ) (hw₁ : w ∈ Set.Icc (1 / 2 : ℝ) 2) :
      ∃ d : ℝ, 1 / 2 ≤ d ∧ HasDerivWithinAt (coordPsi b (m + 1) N' t' (H' l)) d (Set.Icc (1 / 2) 2) w := by
    obtain ⟨D, _, hD⟩ := (step l hl).2.2.2.2.2.2.1
    refine ⟨D w, (hD w hw₁).2, ?_⟩
    rw [show H' l = rgStep b N' (Hs l) from flowEnergy_succ b Q M l g m hM]
    exact (hD w hw₁).1
  obtain ⟨htot, hpt, hTotals⟩ := hTot b N hb ho hNe m t ht hsz
  obtain ⟨htot', hpt', hTotals'⟩ := hTot b N' hb ho hNe' (m + 1) t' ht' hsz'
  obtain ⟨hν, hr, hgm⟩ := zstep_flowCoords_contDiffOn h14 hb ho hQ.2.2.1 hg
    (Nat.le_of_succ_le hM) ht isOpen_Ioo hcoords hνmid
    (fun l hl v hv => let ⟨d, h, hh⟩ := hfineSlope l hl v hv; ⟨d, by linarith, hh⟩)
    (show ((1 + t * tau b m)⁻¹) ^ 2 ≠ 0 by linarith) hpt.ne'
    (fun v hv => ⟨(hTotals v hv).1, (hTotals v hv).2.2⟩)
  obtain ⟨hν', hr', hgm'⟩ := zstep_flowCoords_contDiffOn h14 hb ho hQ.2.2.1 hg hM ht'
    isOpen_Ioo hcoords' hνmid'
    (fun l hl v hv => let ⟨d, h, hh⟩ := hcoarseSlope l hl v hv; ⟨d, by linarith, hh⟩)
    (show ((1 + t' * tau b (m + 1))⁻¹) ^ 2 ≠ 0 by linarith) hpt'.ne'
    (fun v hv => ⟨(hTotals' v hv).1, (hTotals' v hv).2.2⟩)
  exact ⟨hν, hr, hgm, hνmid, hfineSlope, ν', r', g', hν', hr', hgm', hcoords', hνmid', hcoarseSlope⟩

end Phi44.Proofs
