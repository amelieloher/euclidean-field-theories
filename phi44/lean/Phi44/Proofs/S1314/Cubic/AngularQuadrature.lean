module

public import Phi44.Proofs.S1314.Cubic.CenteredGrid
public import Phi44.Proofs.S1314.Cubic.CutoffModel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuum measure for the centered quadrature

The coordinate chart resorts the eight real coordinates into two
Euclidean momentum vectors. The chart and the reflection preserve
volume, and the conversion to angular momenta contributes the
factor of the inverse eighth power of two pi.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

@[expose] public noncomputable def pairEuclideanChart : (Fin 8 → ℝ) ≃ᵐ CubicMomentumSpace :=
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ⊕ Fin 4 => ℝ) (finSumFinEquiv (m := 4) (n := 4)).symm
  let g := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 => ℝ)
  let e := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  (f.trans g).trans (e.prodCongr e)

private theorem pairEuclideanChart_preserving : MeasurePreserving pairEuclideanChart volume volume :=
  ((volume_measurePreserving_piCongrLeft (fun _ : Fin 4 ⊕ Fin 4 => ℝ) finSumFinEquiv.symm).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 => ℝ))).trans
      ((PiLp.volume_preserving_toLp (Fin 4)).prod (PiLp.volume_preserving_toLp (Fin 4)))

private theorem pairEuclideanChart_left (x : Fin 8 → ℝ) (i : Fin 4) :
    (pairEuclideanChart x).1 i = x (Fin.castAdd 4 i) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ⊕ Fin 4 => ℝ)
    (finSumFinEquiv (m := 4) (n := 4)).symm x) (.inl i) = _
  rw [← finSumFinEquiv_apply_left]
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    ((finSumFinEquiv (m := 4) (n := 4)).symm) (β := fun _ => ℝ) x
    (finSumFinEquiv (Sum.inl i : Fin 4 ⊕ Fin 4))
  simpa only [Equiv.symm_apply_apply] using h

private theorem pairEuclideanChart_right (x : Fin 8 → ℝ) (i : Fin 4) :
    (pairEuclideanChart x).2 i = x (Fin.natAdd 4 i) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ⊕ Fin 4 => ℝ)
    (finSumFinEquiv (m := 4) (n := 4)).symm x) (.inr i) = _
  rw [← finSumFinEquiv_apply_right]
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    ((finSumFinEquiv (m := 4) (n := 4)).symm) (β := fun _ => ℝ) x
    (finSumFinEquiv (Sum.inr i : Fin 4 ⊕ Fin 4))
  simpa only [Equiv.symm_apply_apply] using h

/-- Conversion from the reflected grid chart to the continuum
integral for a regular function supported inside the momentum cube. -/
public theorem cubic_angular_integral (F : CubicMomentumSpace → ℝ)
    (hF : ∀ q, 1 ≤ ‖q.1‖ ∨ 1 ≤ ‖q.2‖ → F q = 0) :
    (∫ x in Set.univ.pi (fun _ : Fin 8 => Set.Ico (0 : ℝ) 1),
      F ((2 * Real.pi) • pairEuclideanChart (fun i => 1 / 2 - x i))) =
      ((2 * Real.pi) ^ 8)⁻¹ * ∫ q, F q := by
  let K := Set.univ.pi (fun _ : Fin 8 => Set.Ico (0 : ℝ) 1)
  let A (x : Fin 8 → ℝ) : Fin 8 → ℝ := fun i => 1 / 2 - x i
  let G (x : Fin 8 → ℝ) := F ((2 * Real.pi) • pairEuclideanChart (A x))
  have hs : ∀ x ∉ K, G x = 0 := by
    intro x hx
    by_contra hn
    have hh : ¬ (1 ≤ ‖((2 * Real.pi) • pairEuclideanChart (A x)).1‖ ∨
        1 ≤ ‖((2 * Real.pi) • pairEuclideanChart (A x)).2‖) := fun h =>
      hn (hF ((2 * Real.pi) • pairEuclideanChart (A x)) h)
    push Not at hh
    apply hx
    intro i _
    have H (a : ℝ) (ha : |2 * Real.pi * (1 / 2 - a)| ≤ 1) : a ∈ Ico (0 : ℝ) 1 := by
      have h := abs_le.mp ha
      have hp := Real.pi_gt_three
      constructor
      · by_contra hh
        have ha' : a < 0 := lt_of_not_ge hh
        nlinarith only [h.2, hp, mul_nonneg (le_of_lt (by linarith only [hp] : 0 < 2 * Real.pi)) (neg_nonneg.mpr ha'.le)]
      · by_contra hh
        have ha' : 1 ≤ a := le_of_not_gt hh
        nlinarith only [h.1, hp, mul_nonneg (le_of_lt (by linarith only [hp] : 0 < 2 * Real.pi))
          (sub_nonneg.mpr ha')]
    rcases (finSumFinEquiv (m := 4) (n := 4)).surjective i with ⟨j | j, rfl⟩
    · rw [finSumFinEquiv_apply_left]
      apply H
      let q := ((2 * Real.pi) • pairEuclideanChart (A x)).1
      have h : ‖q j‖ ≤ ‖q‖ := PiLp.norm_apply_le q j
      have he : q j = 2 * Real.pi * (1 / 2 - x (Fin.castAdd 4 j)) := by
        change 2 * Real.pi * (pairEuclideanChart (A x)).1 j = _
        rw [pairEuclideanChart_left]
      rw [he, Real.norm_eq_abs] at h
      exact h.trans hh.1.le
    · rw [finSumFinEquiv_apply_right]
      apply H
      let q := ((2 * Real.pi) • pairEuclideanChart (A x)).2
      have h : ‖q j‖ ≤ ‖q‖ := PiLp.norm_apply_le q j
      have he : q j = 2 * Real.pi * (1 / 2 - x (Fin.natAdd 4 j)) := by
        change 2 * Real.pi * (pairEuclideanChart (A x)).2 j = _
        rw [pairEuclideanChart_right]
      rw [he, Real.norm_eq_abs] at h
      exact h.trans hh.2.le
  have hK : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  change (∫ x in K, G x) = _
  rw [← integral_indicator hK, indicator_eq_self.2 (fun x hx => by by_contra hn; exact hx (hs x hn))]
  let A' : (Fin 8 → ℝ) ≃ᵐ (Fin 8 → ℝ) :=
    (MeasurableEquiv.neg _).trans (MeasurableEquiv.addRight (fun _ => 1 / 2))
  have hA' : MeasurePreserving A' volume volume :=
    (Measure.measurePreserving_neg volume).trans (measurePreserving_add_right volume _)
  have he (x : Fin 8 → ℝ) : A' x = A x := by ext i; change -x i + 1 / 2 = _; dsimp [A]; ring
  change (∫ x, F ((2 * Real.pi) • pairEuclideanChart (A x))) = _
  simp_rw [← he]
  rw [hA'.integral_comp' (fun y => F ((2 * Real.pi) • pairEuclideanChart y)),
    pairEuclideanChart_preserving.integral_comp' (fun y => F ((2 * Real.pi) • y))]
  let e := (MeasurableEquiv.toLp 2 CubicMomentumSpace).symm
  have hm : MeasurePreserving e volume volume := WithLp.volume_preserving_ofLp _ _
  have hev (f : CubicMomentumSpace → ℝ) : (∫ q, f (e q)) = ∫ q, f q := hm.integral_comp' f
  have hdim : Module.finrank ℝ CubicMomentumSpace = 8 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace]
  have hdim' : Module.finrank ℝ (WithLp 2 CubicMomentumSpace) = 8 :=
    (WithLp.linearEquiv 2 ℝ CubicMomentumSpace).finrank_eq.trans hdim
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (WithLp 2 CubicMomentumSpace))
    (fun q => F (e q)) (2 * Real.pi) (hR := by positivity)
  change (∫ q, (fun x => F ((2 * Real.pi) • x)) (e q)) =
    ((2 * Real.pi) ^ Module.finrank ℝ (WithLp 2 CubicMomentumSpace))⁻¹ • ∫ q, F (e q) at h
  rw [hev (fun x => F ((2 * Real.pi) • x)), hev F, hdim', smul_eq_mul] at h
  exact h

/-- The regular weighted Riemann sums converge uniformly to the
continuum integral with normalized angular measure. -/
public theorem cubic_angular_quadrature {ρ R umin : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hR₁ : 2 * R ≤ 1) (hmin : 0 < umin) (s : Set (ℝ × ℝ)) (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], Even N → ∀ p ∈ s,
      |(∑ k : TorusSite N, ∑ l : TorusSite N, cubicCutoffWeight ρ R umin p.1 p.2
        (WithLp.toLp 2 (cubicCenteredMomentum k), WithLp.toLp 2 (cubicCenteredMomentum l))) / (N : ℝ) ^ 8 -
        ((2 * Real.pi) ^ 8)⁻¹ * ∫ q, cubicCutoffWeight ρ R umin p.1 p.2 q| < ε := by
  let toChart (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : CubicMomentumSpace :=
    (WithLp.toLp 2 x.1, WithLp.toLp 2 x.2)
  have hc : Continuous toChart := by
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp continuous_snd)
  let e (z : (ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 4 → ℝ))) :
      (ℝ × ℝ) × CubicMomentumSpace := (z.1, toChart z.2)
  have he : Continuous e := continuous_fst.prodMk (hc.comp continuous_snd)
  let H (z : (ℝ × ℝ) × CubicMomentumSpace) := cubicCutoffWeight ρ R umin z.1.1 z.1.2 z.2
  have hH : Continuous H := cubic_cutoffWeight_continuous hρ hmin
  let F := H ∘ e
  have hF : Continuous F := hH.comp he
  obtain ⟨N₀, hN₀⟩ := cubic_centered_grid_uniform hs F hF hε
  refine ⟨N₀, fun N hN _ ho p hp => ?_⟩
  have hh (x : Fin 8 → ℝ) :
      F (p, cubicMomentumPair (fun i => 1 / 2 - x i)) =
        cubicCutoffWeight ρ R umin p.1 p.2 ((2 * Real.pi) • pairEuclideanChart (fun i => 1 / 2 - x i)) := by
    dsimp only [F, Function.comp_apply, H, e, toChart]
    congr 1
    ext i
    · change 2 * Real.pi * (1 / 2 - x (Fin.castAdd 4 i)) = 2 * Real.pi * (pairEuclideanChart _).1 i
      rw [pairEuclideanChart_left]
    · change 2 * Real.pi * (1 / 2 - x (Fin.natAdd 4 i)) = 2 * Real.pi * (pairEuclideanChart _).2 i
      rw [pairEuclideanChart_right]
  have h := hN₀ N hN ho p hp
  simp_rw [hh] at h
  have hs₀ (q : CubicMomentumSpace) (hq : 1 ≤ ‖q.1‖ ∨ 1 ≤ ‖q.2‖) :
      cubicCutoffWeight ρ R umin p.1 p.2 q = 0 := by
    have hh : 2 * R ≤ cubicMomentumMax q := hR₁.trans (hq.elim
      (fun hh => hh.trans (le_max_left ..)) (fun hh => hh.trans ((le_max_left ..).trans (le_max_right ..))))
    simp only [cubicCutoffWeight, cubic_momentum_cutoff_zero hρ hR q (Or.inl hh), zero_div]
  rw [cubic_angular_integral _ hs₀] at h
  exact h

end Phi44.Proofs
