module

public import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S9.Derivatives.Moments
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivatives at an arbitrary source: the proof of Proposition 9.3

Paper `paper/phi44eps.tex`, lines 2801–2825. All constants depend on the constants `c, C` of the first bound of Proposition 9.1 (and on the order) only.

* `exists_bounded`: the derivatives of order `l ≥ 2` are bounded at every source.
* `exists_two_points`: `|cum_{R,h}(⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩)| ≤ K e^{-c'|x₁-x₂|/R}`, by induction on `ℓ`. The function `f(t) = cum_{R,h+tq_ℓ}(⟨q₁,φ⟩,…,⟨q_{ℓ-1},φ⟩)` is small and `f''` is bounded, so `f'` is small on every line.
* `exists_diam_decay`: (e.src.local), since the cumulant is symmetric.
* `mean_bound`: (e.src.mean).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

/-! ### Sources -/

theorem isSource_add {h k : Field} (hh : IsSource h) (hk : IsSource k) : IsSource (h + k) := by
  obtain ⟨a, ha⟩ := hh
  obtain ⟨b, hb⟩ := hk
  exact ⟨a + b, fun x => (abs_add_le _ _).trans ((add_le_add (ha x) (hb x)).trans_eq (add_mul _ _ _).symm)⟩

theorem isSource_of_finite {q : Field} (hq : q.support.Finite) : IsSource q := by
  refine ⟨∑ x ∈ hq.toFinset, |q x|, fun x => ?_⟩
  have h0 : 0 ≤ ∑ x ∈ hq.toFinset, |q x| := sum_nonneg fun _ _ => abs_nonneg _
  have hn : 0 ≤ siteNorm x := norm_nonneg _
  have h1 : |q x| ≤ ∑ x ∈ hq.toFinset, |q x| := by
    by_cases hx : q x = 0
    · rwa [hx, abs_zero]
    · exact single_le_sum (f := fun x => |q x|) (fun _ _ => abs_nonneg _) (by simpa using hx)
  exact h1.trans (le_mul_of_one_le_right h0 (by rw [pow_one]; linarith))

theorem isSource_line {h q : Field} (hh : IsSource h) (hq : q.support.Finite) (t : ℝ) : IsSource (h + t • q) :=
  isSource_add hh (isSource_of_finite (hq.subset (Function.support_const_smul_subset t q)))

namespace Decaying

variable {c C ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- Lemma 5.5 for the law `E_{R,h}`. -/
theorem facts (H : Decaying c C ε g lam R) {h : Field} (hh : IsSource h) :
    LatticeLawExists ε g lam (cutKernel ε R) h ∧ HasExpMoments (cutLaw ε g lam R h) ∧ CovarianceDominated (cutLaw ε g lam R h) (cutLaw ε g lam R 0) ∧
      LipschitzCovarianceBound (cutLaw ε g lam R h) ∧ SubgaussianBy (cutLaw ε g lam R h) (cutLaw ε g lam R 0) := by
  have key := arbitraryFieldLattice ε H.eps5 g lam (ENNReal.ofReal R) h H.param (ENNReal.ofReal_pos.2 H.pos) (LogZ.admissible_of_isSource hh H.chi H.pos)
  simp only [cutLawTop_ofReal ε g lam H.pos] at key
  exact ⟨(LogZ.cutLaw_exists H.eps5 H.param H.pos H.chi hh).1, key.2.1, key.2.2.2.2.1, key.2.2.2.2.2.1, key.2.2.2.2.2.2.1⟩

/-- The derivative of a cumulant along a line of sources. -/
theorem hasDerivAt_line (H : Decaying c C ε g lam R) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) {k : Field}
    (hk : k.support.Finite) (t : ℝ) :
    HasDerivAt (fun t : ℝ => logZDeriv (cutLaw ε g lam R (h + t • k)) q) (logZDeriv (cutLaw ε g lam R (h + t • k)) (Fin.snoc (α := fun _ => Field) q k)) t := by
  have key := (logZIsLocalJet ε H.eps5 g lam R H.param H.pos H.chi).2.1.deriv l hl (h + t • k) (isSource_line hh hk t) q hq k hk
  rw [← sub_self t] at key
  have h2 := key.comp_sub_const t t
  refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [logZJet]
  rw [add_assoc, ← add_smul, add_sub_cancel]

theorem symm (H : Decaying c C ε g lam R) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) (σ : Equiv.Perm (Fin l)) :
    logZDeriv (cutLaw ε g lam R h) (q ∘ σ) = logZDeriv (cutLaw ε g lam R h) q :=
  (logZIsLocalJet ε H.eps5 g lam R H.param H.pos H.chi).2.1.symm l hl h hh q hq σ

/-- The pair function on two unit probes, at every source. -/
private theorem two_le (H : Decaying c C ε g lam R) (hc : 0 ≤ c) {h : Field} (hh : IsSource h) (x : Fin 2 → Space) {q : Fin 2 → Field} (hq : ∀ i, IsUnitProbe ε R (x i) (q i)) :
    |logZDeriv (cutLaw ε g lam R h) q| ≤ 27 * C * Real.exp (2 * c) * Real.exp (-(c * ‖x 0 - x 1‖ / R)) := by
  classical
  obtain ⟨-, hμ, hdom, hlip, -⟩ := H.facts hh
  have := hμ.1
  have hf (i : Fin 2) := probe_finite (hq i)
  set s : Finset Site := (hf 0).toFinset ∪ (hf 1).toFinset with hs
  have h0 (y : Site) (hy : y ∉ s) : q 0 y = 0 := by
    by_contra hne
    exact hy (mem_union_left _ (by simpa using hne))
  have h1 (y : Site) (hy : y ∉ s) : q 1 y = 0 := by
    by_contra hne
    exact hy (mem_union_right _ (by simpa using hne))
  obtain ⟨m0, m1, hcov⟩ := hlip s (linearSum s (q 0)) (linearSum s (q 1)) (fun y => |q 0 y|) (fun y => |q 1 y|)
    (GrowingSource.lipschitz_linearSum s (q 0)) (GrowingSource.lipschitz_linearSum s (q 1))
  have e : logZDeriv (cutLaw ε g lam R h) q = cov[linearSum s (q 0), linearSum s (q 1); cutLaw ε g lam R h] := by
    rw [logZDeriv, jointCumulant_fin_two, covariance_eq_sub m0 m1]
    simp only [LogZ.fieldPairing_eq_linearSum h0, LogZ.fieldPairing_eq_linearSum h1]
    rfl
  rw [e]
  refine hcov.trans (le_trans (sum_le_sum fun y _ => sum_le_sum fun z _ => ?_) (H.pair_le hc (hq 0) (hq 1) s s))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdom y z).2 (abs_nonneg _)) (abs_nonneg _)

end Decaying

/-- **The derivatives of order at least two are bounded** at every source (line 2822). -/
theorem exists_bounded {c : ℝ} (hc : 0 ≤ c) (C : ℝ) (l : ℕ) (hl : 2 ≤ l) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Decaying c C ε g lam R →
    ∀ h, IsSource h → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) → |logZDeriv (cutLaw ε g lam R h) q| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_cumulant_bound (27 * C * Real.exp (2 * c)) l hl
  refine ⟨B, hB0, fun {ε g lam R} H h hh x q hq => ?_⟩
  obtain ⟨-, hμ, -, -, hsub⟩ := H.facts hh
  refine hB _ _ hμ hsub q (fun i => probe_finite (hq i)) fun i s => ?_
  simpa only [absQuadratic, sub_self, norm_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] using H.pair_le hc (hq i) (hq i) s s

/-- If `|f| ≤ M₀` and `|f''| ≤ M₂` on the line, then `|f'(0)| ≤ 2 M₀/s + M₂ s` for every `s > 0`. -/
private theorem abs_deriv_le {f f' f'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t) (h2 : ∀ t, HasDerivAt f' (f'' t) t) {M₀ M₂ s : ℝ} (hs : 0 < s)
    (hM₀ : ∀ t, |f t| ≤ M₀) (hM₂ : ∀ t, |f'' t| ≤ M₂) : |f' 0| ≤ 2 * M₀ / s + M₂ * s := by
  obtain ⟨t, ht, h3⟩ := exists_hasDerivAt_eq_slope f f' hs (fun t _ => (h1 t).continuousAt.continuousWithinAt) fun t _ => h1 t
  have h4 : |f' t| ≤ 2 * M₀ / s := by
    rw [h3, sub_zero, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have := abs_sub (f s) (f 0)
    linarith [hM₀ s, hM₀ 0]
  have h5 : |f' t - f' 0| ≤ M₂ * |t - 0| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'') (s := Set.univ) (C := M₂) (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => hM₂ x)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    simpa only [Real.norm_eq_abs] using this
  have h6 : M₂ * |t - 0| ≤ M₂ * s := by
    refine mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hM₂ 0))
    rw [sub_zero, abs_of_pos ht.1]
    exact ht.2.le
  have h7 : |f' 0| ≤ |f' t| + |f' t - f' 0| := by
    have := abs_sub_abs_le_abs_sub (f' 0) (f' t)
    rw [abs_sub_comm (f' 0)] at this
    linarith
  linarith

/-- **Decay in the distance of two of the points** (lines 2823–2825). -/
theorem exists_two_points {c : ℝ} (hc : 0 < c) (C : ℝ) (n : ℕ) : ∃ K c' : ℝ, 0 ≤ K ∧ 0 < c' ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Decaying c C ε g lam R →
    ∀ h, IsSource h → ∀ (x : Fin (n + 2) → Space) (q : Fin (n + 2) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
      |logZDeriv (cutLaw ε g lam R h) q| ≤ K * Real.exp (-(c' * ‖x 0 - x 1‖ / R)) := by
  induction n with
  | zero =>
    refine ⟨27 * |C| * Real.exp (2 * c), c, by positivity, hc, fun {ε g lam R} H h hh x q hq => ?_⟩
    rw [abs_of_nonneg H.const_nonneg]
    exact H.two_le hc.le hh x hq
  | succ n ih =>
    obtain ⟨K, c', hK, hc', ih⟩ := ih
    obtain ⟨B, hB0, hB⟩ := exists_bounded hc.le C (n + 4) (by omega)
    refine ⟨2 * K + B, c' / 2, by positivity, by positivity, fun {ε g lam R} H h hh x q hq => ?_⟩
    set r : Field := q (Fin.last (n + 2)) with hr
    set p : Fin (n + 2) → Field := Fin.init q with hp
    have hqr : q = Fin.snoc (α := fun _ => Field) p r := (Fin.snoc_init_self q).symm
    have hrf : r.support.Finite := probe_finite (hq _)
    have hpf (i : Fin (n + 2)) : (p i).support.Finite := probe_finite (hq i.castSucc)
    set E := Real.exp (-(c' / 2 * ‖x 0 - x 1‖ / R)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE2 : Real.exp (-(c' * ‖x 0 - x 1‖ / R)) = E * E := by
      rw [hE, ← Real.exp_add]
      congr 1
      ring
    have hsn (i : Fin (n + 3)) : (Fin.snoc (α := fun _ => Field) p r i).support.Finite := by
      rw [← hqr]
      exact probe_finite (hq i)
    have key := abs_deriv_le (H.hasDerivAt_line (by omega) hh hpf hrf) (H.hasDerivAt_line (by omega) hh hsn hrf) hE0
      (M₀ := K * (E * E)) (M₂ := B) (fun t => ?_) fun t => ?_
    · rw [zero_smul, add_zero, ← hqr] at key
      refine key.trans_eq ?_
      field_simp
    · have h1 := ih H (h + t • r) (isSource_line hh hrf t) (Fin.init x) p fun i => hq i.castSucc
      rw [← hE2]
      exact h1
    · refine hB H (h + t • r) (isSource_line hh hrf t) (Fin.snoc (α := fun _ => Space) x (x (Fin.last (n + 2)))) _ fun i => ?_
      rw [← hqr]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact hq _
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hq j

/-- **(e.src.local)**, line 2809: exponential decay in the diameter. -/
theorem exists_diam_decay {c : ℝ} (hc : 0 < c) (C : ℝ) (l : ℕ) (hl : 2 ≤ l) : ∃ K c' : ℝ, 0 ≤ K ∧ 0 < c' ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Decaying c C ε g lam R →
    ∀ h, IsSource h → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
      |logZDeriv (cutLaw ε g lam R h) q| ≤ K * Real.exp (-(c' * configDiam x / R)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨K, c', hK, hc', key⟩ := exists_two_points hc C n
  refine ⟨K, c', hK, hc', fun {ε g lam R} H h hh x q hq => ?_⟩
  obtain ⟨i, j, hij, hd⟩ : ∃ i j : Fin (n + 2), i ≠ j ∧ configDiam x ≤ ‖x i - x j‖ := by
    obtain ⟨i, j, h1⟩ := exists_configDiam_le x
    by_cases hij : i = j
    · refine ⟨0, 1, by simp, h1.trans ?_⟩
      rw [hij, sub_self, norm_zero]
      exact norm_nonneg _
    · exact ⟨i, j, hij, h1⟩
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = j := by
    have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
    refine ⟨(Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i 1) j), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => h01 ?_) hij
      have := congrArg (Equiv.swap 0 i) h
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have h2 := key H h hh (x ∘ σ) (q ∘ σ) fun a => hq (σ a)
  rw [H.symm (by omega) hh (fun a => probe_finite (hq a)) σ] at h2
  simp only [Function.comp_apply, h0, h1] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hK)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc'.le) H.pos.le

/-- **(e.src.mean)**, line 2807: the mean of a unit probe. -/
theorem Decaying.mean_bound {c C ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (H : Decaying c C ε g lam R) (hc : 0 < c) {h : Field} (hh : IsSource h) {x : Space} {q : Field}
    (hq : IsUnitProbe ε R x q) : |∫ φ, fieldPairing q φ ∂cutLaw ε g lam R h| ≤ 27 * C * (2 + c⁻¹) * sourceAmplitude ε R x h := by
  have hf := probe_finite hq
  have h0 : IsSource (0 : Field) := isSource_of_finite (by simp)
  have ha : 0 ≤ sourceAmplitude ε R x h := amplitudeFrom_nonneg H.pos fun _ => norm_nonneg _
  have hflip : ∫ φ, linearSum hf.toFinset q φ ∂cutLaw ε g lam R 0 = 0 := by
    have hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) := H.kernel_cut
    have h1 : (cutLaw ε g lam R 0).map (fun φ => -φ) = cutLaw ε g lam R 0 := spinFlip.2 g (-lam) _ H.param hJ
    have h2 : ∫ φ, linearSum hf.toFinset q φ ∂cutLaw ε g lam R 0 = ∫ φ, linearSum hf.toFinset q (-φ) ∂cutLaw ε g lam R 0 := by
      conv_lhs => rw [← h1]
      exact integral_map measurable_neg.aemeasurable (GrowingSource.isLocal_linearSum _ q).continuous.measurable.aestronglyMeasurable
    have h3 (φ : Field) : linearSum hf.toFinset q (-φ) = -linearSum hf.toFinset q φ := by simp [linearSum]
    simp only [h3, integral_neg] at h2
    linarith
  have key := (sourceInfluence.2 ε H.eps5 g lam (ENNReal.ofReal R) h 0 H.param (ENNReal.ofReal_pos.2 H.pos) (LogZ.admissible_of_isSource hh H.chi H.pos)
    (LogZ.admissible_of_isSource h0 H.chi H.pos) hf.toFinset (linearSum hf.toFinset q) (fun y => |q y|) (GrowingSource.lipschitz_linearSum _ q)).2.2
  simp only [cutLawTop_ofReal ε g lam H.pos, hflip, sub_zero, Pi.zero_apply] at key
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) H.const_nonneg) (by positivity)) ha)).1 (key.trans (H.mean_le hc hq hh _))
  rwa [LogZ.fieldPairing_eq_support hf]

/-- The mean of a pairing is the pairing with the mean. -/
theorem Decaying.integral_pairing {c C ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (H : Decaying c C ε g lam R) {h : Field} (hh : IsSource h) {q : Field} (hf : q.support.Finite) :
    ∫ φ, fieldPairing q φ ∂cutLaw ε g lam R h = fieldPairing q (fieldMean (cutLaw ε g lam R h)) := by
  rw [LogZ.fieldPairing_eq_support hf]
  unfold linearSum
  rw [integral_finsetSum _ fun x _ => ((GrowingSource.isLocal_apply x).integrable (H.facts hh).2.1).const_mul _]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

end Phi44Eps.Proofs.Derivatives
