module

public import SigmaModel.Proofs.Stiff.InitialGrid.Pole
public import SigmaModel.Proofs.Stiff.InitialGrid.Match
import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# Matched increments give matched scalar Hessians

For CompactInitialGrid (P2:L2993). Two invariant functions on a torus and a larger torus whose
increments agree on matched neighbourhoods up to `δ e^{-v s}`, and whose third jets are at most
`δ`, have scalar Hessians agreeing up to a multiple of `δ e^{-v s / 3}` at sites whose
neighbourhoods of radius `s` stay away from the cuts.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic Set
open scoped Topology

namespace SigmaModel.CompactInitialGrid

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-- A second order Taylor bound at a critical point. -/
theorem quad_remainder {g : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hg : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 3 g s) (h1 : deriv g 0 = 0)
    (h3 : ∀ s ∈ Icc 0 t, |iteratedDeriv 3 g s| ≤ M) :
    |g t - g 0 - iteratedDeriv 2 g 0 * t ^ 2 / 2| ≤ M * t ^ 3 := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (h3 0 h0)
  have hd (k : ℕ) (hk : k < 3) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g s) s := by
    have h : ContDiffAt ℝ (k + 1 : ℕ) g s := (hg s hs).of_le (by exact_mod_cast hk)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k g) s := by
      have h' := h.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm
        |>.toContinuousLinearEquiv.differentiableAt.comp s h'
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt
  have mvt {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s)
      (hC : ∀ s ∈ Icc 0 t, |f' s| ≤ C) (s : ℝ) (hs : s ∈ Icc 0 t) : |f s - f 0| ≤ C * s := by
    have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hf u hu).hasDerivWithinAt) hC h0 hs
    rwa [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg hs.1] at this
  let a := iteratedDeriv 2 g 0
  have b2 (s : ℝ) (hs : s ∈ Icc 0 t) : |iteratedDeriv 2 g s - a| ≤ M * t :=
    (mvt (hd 2 (by omega)) h3 s hs).trans (mul_le_mul_of_nonneg_left hs.2 hM)
  have b1 (s : ℝ) (hs : s ∈ Icc 0 t) : |iteratedDeriv 1 g s - a * s| ≤ M * t * t := by
    have hf (u : ℝ) (hu : u ∈ Icc 0 t) :
        HasDerivAt (fun u => iteratedDeriv 1 g u - a * u) (iteratedDeriv 2 g u - a) u := by
      have := (hd 1 (by omega) u hu).sub ((hasDerivAt_id u).const_mul a)
      rwa [mul_one] at this
    have := mvt hf b2 s hs
    rw [iteratedDeriv_one, h1, mul_zero, sub_self, sub_zero, ← iteratedDeriv_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM ht))
  have hf (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun u => g u - a * u ^ 2 / 2) (iteratedDeriv 1 g u - a * u) u := by
    have h := hd 0 (by omega) u hu
    rw [iteratedDeriv_zero] at h
    have := h.sub (((hasDerivAt_pow 2 u).const_mul a).div_const 2)
    refine this.congr_deriv ?_
    push_cast
    ring
  have := mvt hf b1 t ⟨ht, le_rfl⟩
  calc |g t - g 0 - a * t ^ 2 / 2|
      = |g t - a * t ^ 2 / 2 - (g 0 - a * 0 ^ 2 / 2)| := by
        congr 1
        ring
    _ ≤ M * t * t * t := this
    _ = M * t ^ 3 := by ring

/-- Derivatives along a line. -/
theorem iteratedDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {c w : E} {s : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f (c + s • w)) :
    iteratedDeriv k (fun t : ℝ => f (c + t • w)) s =
      iteratedFDeriv ℝ k f (c + s • w) (fun _ => w) := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ w
  have hL : ContDiffAt ℝ k (fun p => f (c + p)) (L s) :=
    hf.comp (L s) (contDiffAt_const.add contDiffAt_id)
  have h := DriftWard.iterated_linear_precomp L hL
  change iteratedFDeriv ℝ k (fun t : ℝ => f (c + t • w)) s = _ at h
  rw [iteratedDeriv_eq_iteratedFDeriv, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- The direction which tilts the sites of `A` by `u`. -/
private def tiltDir (A : Finset (Site R R)) (u : Amb n) : Field R n :=
  fun z => if z ∈ A then u else 0

omit [NeZero R] in
private theorem tilt_point {τ t : ℝ} {e : Sph n} {u : Amb n} (hu : ‖u‖ = 1)
    (he : inner ℝ (e : Amb n) u = 0) (A : Finset (Site R R)) (ht : 0 ≤ t) (htτ : t ≤ τ / 8)
    (hτ : 0 < τ) :
    (aligned e + t • tiltDir A u : Field R n) ∈ ambientChart (chart τ) ∧
      ∀ z, 1 ≤ ‖(aligned e + t • tiltDir A u : Field R n) z‖ := by
  let p : Field R n := aligned e + t • tiltDir A u
  have hz (z : Site R R) : 1 ≤ ‖p z‖ ∧ ‖hat (p z) - e‖ ≤ 2 * t := by
    let a : Amb n := t • tiltDir A u z
    have ha : p z = e + a := rfl
    have hea : inner ℝ (e : Amb n) a = 0 := by
      by_cases h : z ∈ A <;> simp [a, tiltDir, h, inner_smul_right, he]
    have han : ‖a‖ ≤ t := by
      by_cases h : z ∈ A <;> simp [a, tiltDir, h, norm_smul, hu, abs_of_nonneg ht, ht]
    have h1 : 1 ≤ ‖p z‖ := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hea
      rw [spin_norm, ← ha] at h
      nlinarith [norm_nonneg a, norm_nonneg (p z)]
    refine ⟨h1, ?_⟩
    have h0 : ‖p z‖ ≠ 0 := by linarith
    have h2 : ‖hat (p z) - p z‖ = |1 - ‖p z‖| := by
      have : hat (p z) - p z = (‖p z‖⁻¹ - 1) • p z := by rw [hat, sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs]
      conv_lhs => arg 2; rw [← abs_of_nonneg (norm_nonneg (p z))]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ h0, one_mul]
    have h3 : ‖p z - e‖ = ‖a‖ := by rw [ha, add_sub_cancel_left]
    have h4 : |1 - ‖p z‖| ≤ ‖a‖ := by
      have := abs_norm_sub_norm_le (e : Amb n) (p z)
      rw [spin_norm e, norm_sub_rev] at this
      exact this.trans_eq h3
    calc ‖hat (p z) - e‖ ≤ ‖hat (p z) - p z‖ + ‖p z - e‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 2 * t := by rw [h2, h3]; linarith
  have h0 (z : Site R R) : p z ≠ 0 := by
    intro h
    have := (hz z).1
    rw [h, norm_zero] at this
    linarith
  refine ⟨⟨h0, fun b => ?_⟩, fun z => (hz z).1⟩
  change ‖hat (p b.1) - hat (p b.tip)‖ < τ
  calc _ ≤ ‖hat (p b.1) - e‖ + ‖(e : Amb n) - hat (p b.tip)‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 2 * t + 2 * t := by
        rw [norm_sub_rev (e : Amb n)]
        exact add_le_add (hz _).2 (hz _).2
    _ < τ := by linarith

/-- The data of the tilt of the sites of `A` from an aligned configuration. -/
private theorem tilt_data {τ t β : ℝ} {F : Config (Site R R) n → ℝ} (h : Invariant τ F)
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsScalarHessian F K) (hτ : 0 < τ)
    (hjet : ∀ q ∈ chart (R := R) τ, ∀ (I : Fin 3 → Site R R) (v : Fin 3 → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → |jet F q I v| ≤ β)
    {e : Sph n} {u : Amb n} (hu : ‖u‖ = 1) (he : inner ℝ (e : Amb n) u = 0)
    (A : Finset (Site R R)) (ht : 0 ≤ t) (htτ : t ≤ τ / 8) :
    let g := fun s : ℝ => normalizedExtension F (aligned e + s • tiltDir A u)
    |g t - g 0 - (∑ x ∈ A, ∑ y ∈ A, K x y) * t ^ 2 / 2| ≤ (A.card : ℝ) ^ 3 * β * t ^ 3 := by
  intro g
  let w : Field R n := tiltDir A u
  have hw : w = ∑ x ∈ A, Pi.single x u := by
    funext z
    rw [Finset.sum_apply, Finset.sum_pi_single]
    rfl
  have hpt (s : ℝ) (hs : s ∈ Icc 0 t) := tilt_point hu he A hs.1 (hs.2.trans htτ) hτ
  have hsm (s : ℝ) (hs : s ∈ Icc 0 t) :
      ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension F) (aligned e + s • w) :=
    h.smooth.contDiffAt ((chart_open τ).mem_nhds (hpt s hs).1)
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hc : (aligned e : Field R n) + (0 : ℝ) • w = aligned e := by rw [zero_smul, add_zero]
  have hg (s : ℝ) (hs : s ∈ Icc 0 t) : ContDiffAt ℝ 3 g s :=
    ((hsm s hs).of_le (by exact WithTop.coe_le_coe.mpr le_top)).comp s
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have h1 : deriv g 0 = 0 := by
    have := iteratedDeriv_line (f := normalizedExtension F) (c := aligned e) (w := w)
      (s := 0) (k := 1) ((hsm 0 h0).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    rw [iteratedDeriv_one, hc, iteratedFDeriv_one_apply,
      aligned_gradient_zero h.smooth h.rot hτ e] at this
    simpa using this
  have h2 : iteratedDeriv 2 g 0 = ∑ x ∈ A, ∑ y ∈ A, K x y := by
    have := iteratedDeriv_line (f := normalizedExtension F) (c := aligned e) (w := w)
      (s := 0) (k := 2) ((hsm 0 h0).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    rw [hc, iteratedFDeriv_two_apply] at this
    refine this.trans ?_
    rw [hw, map_sum]
    simp only [map_sum, sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    let v : Bg.SpinTangent e := ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he⟩
    have hv := hK e x y v v
    rw [jet_two, iteratedFDeriv_two_apply] at hv
    change _ = K x y * inner ℝ u u at hv
    rw [real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hv
    exact hv
  have h3 (s : ℝ) (hs : s ∈ Icc 0 t) : |iteratedDeriv 3 g s| ≤ (A.card : ℝ) ^ 3 * β := by
    have := iteratedDeriv_line (f := normalizedExtension F) (c := aligned e) (w := w)
      (s := s) (k := 3) ((hsm s hs).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    rw [this, hw, ContinuousMultilinearMap.map_sum_finset
      (iteratedFDeriv ℝ 3 (normalizedExtension F) (aligned e + s • ∑ x ∈ A, Pi.single x u))
      (fun _ x => (Pi.single x u : Field R n)) (fun _ => A)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ β fun I _ => ?_).trans_eq ?_
    · rw [← hw]
      exact abs_deriv_le_of_jets h.smooth (hpt s hs).1 (hpt s hs).2 I
        (fun q hq v hv => hjet q hq I v hv) (fun _ => u) (fun _ => hu.le)
    · rw [Fintype.card_piFinset_const, nsmul_eq_mul, Nat.cast_pow]
  have := quad_remainder ht hg h1 h3
  rwa [h2] at this

/-- Matched increments control the matched sums of the scalar Hessians. -/
private theorem block_compare {τ t β v δ : ℝ} {F : Config (Site R R) n → ℝ}
    {F' : Config (Site R' R') n → ℝ} (h : Invariant τ F) (h' : Invariant τ F')
    {K : Matrix (Site R R) (Site R R) ℝ} {K' : Matrix (Site R' R') (Site R' R') ℝ}
    (hK : IsScalarHessian F K) (hK' : IsScalarHessian F' K') (hτ : 0 < τ)
    (hjet : ∀ q ∈ chart (R := R) τ, ∀ (I : Fin 3 → Site R R) (v : Fin 3 → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → |jet F q I v| ≤ β)
    (hjet' : ∀ q ∈ chart (R := R') τ, ∀ (I : Fin 3 → Site R' R') (v : Fin 3 → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → |jet F' q I v| ≤ β)
    (hinc : IncrementMatch false τ δ v 0 F F') (hR : R ≤ R')
    {e : Sph n} {u : Amb n} (hu : ‖u‖ = 1) (he : inner ℝ (e : Amb n) u = 0)
    (A : Finset (Site R R)) (s : ℕ) (hA : ∀ x ∈ A, Margin s x)
    (ht : 0 < t) (htτ : t ≤ τ / 8) :
    |(∑ x ∈ A, ∑ y ∈ A, K x y) -
        ∑ x ∈ A, ∑ y ∈ A, K' (moveSite R' x) (moveSite R' y)| ≤
      2 * (δ * A.card * Real.exp (-v * s)) / t ^ 2 + 4 * ((A.card : ℝ) ^ 3 * β) * t := by
  have hinj := moveSite_injective (R := R) hR
  let A' := A.image (moveSite R')
  have d := tilt_data h hK hτ hjet hu he A ht.le htτ
  have d' := tilt_data h' hK' hτ hjet' hu he A' ht.le htτ
  have hcard : A'.card = A.card := Finset.card_image_of_injective _ hinj
  have hsum : ∑ x ∈ A', ∑ y ∈ A', K' x y =
      ∑ x ∈ A, ∑ y ∈ A, K' (moveSite R' x) (moveSite R' y) := by
    rw [Finset.sum_image hinj.injOn]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_image hinj.injOn
  dsimp only at d d'
  rw [hsum, hcard] at d'
  obtain ⟨m, hm, hme⟩ := exists_crossMatch hR A s hA
  have p1 := (tilt_point hu he A ht.le htτ hτ).1
  have p1' := (tilt_point hu he A' ht.le htτ hτ).1
  obtain ⟨n1, c1⟩ := p1
  obtain ⟨n1', c1'⟩ := p1'
  have hi := hinc A A' s (Nat.zero_le _) m hm (fun _ => e) _ (fun _ => e) _
    (aligned_mem_chart e hτ) c1 (aligned_mem_chart e hτ) c1'
    (fun x hx => by
      apply Subtype.ext
      simp [aligned, tiltDir, hx]
      exact (congrArg Subtype.val (unitSpin_coe e)).symm)
    (fun x hx => by
      apply Subtype.ext
      simp [aligned, tiltDir, hx]
      exact (congrArg Subtype.val (unitSpin_coe e)).symm)
    (fun _ => rfl)
    (fun z => by
      apply Subtype.ext
      have hz : moveSite R' (z : Site R R) ∈ A' ↔ (z : Site R R) ∈ A := hinj.mem_finset_image
      change hat _ = hat ((aligned e + t • tiltDir A' u : Field R' n) (m.equiv z))
      rw [hme]
      simp only [Pi.add_apply, Pi.smul_apply, aligned, tiltDir, hz])
  have g0 : normalizedExtension F (aligned e + (0 : ℝ) • tiltDir A u) = F fun _ => e := by
    rw [zero_smul, add_zero]
    exact normalizedExtension_coe F fun _ => e
  have g0' : normalizedExtension F' (aligned e + (0 : ℝ) • tiltDir A' u) = F' fun _ => e := by
    rw [zero_smul, add_zero]
    exact normalizedExtension_coe F' fun _ => e
  have g1 : normalizedExtension F (aligned e + t • tiltDir A u) =
      F fun x => unitSpin ((aligned e + t • tiltDir A u : Field R n) x) (n1 x) := by
    unfold normalizedExtension
    rw [dite_eq_left n1]
  have g1' : normalizedExtension F' (aligned e + t • tiltDir A' u) =
      F' fun x => unitSpin ((aligned e + t • tiltDir A' u : Field R' n) x) (n1' x) := by
    unfold normalizedExtension
    rw [dite_eq_left n1']
  rw [g0, g1] at d
  rw [g0', g1'] at d'
  set P := ∑ x ∈ A, ∑ y ∈ A, K x y
  set Q := ∑ x ∈ A, ∑ y ∈ A, K' (moveSite R' x) (moveSite R' y)
  have hpq : |(P - Q) * t ^ 2 / 2| ≤ δ * A.card * Real.exp (-v * s) +
      2 * ((A.card : ℝ) ^ 3 * β * t ^ 3) := by
    rw [abs_le] at d d' hi ⊢
    constructor <;> nlinarith [d.1, d.2, d'.1, d'.2, hi.1, hi.2]
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg ht2.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← le_div_iff₀ ht2] at hpq
  refine hpq.trans_eq ?_
  field_simp
  ring

/-- Matched increments give matched scalar Hessians. The constant depends on the chart alone. -/
theorem hessian_compare (τ : ℝ) (hτ : 0 < τ) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ (n R R' : ℕ) [NeZero R] [NeZero R'], 2 ≤ n → R ≤ R' →
      ∀ (F : Config (Site R R) n → ℝ) (F' : Config (Site R' R') n → ℝ)
        (K : Matrix (Site R R) (Site R R) ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ),
      Invariant τ F → Invariant τ F' → IsScalarHessian F K → IsScalarHessian F' K' →
      K.transpose = K → K'.transpose = K' → ∀ β v : ℝ, 0 ≤ β →
      (∀ q ∈ chart (R := R) τ, ∀ (I : Fin 3 → Site R R) (w : Fin 3 → Amb n),
        (∀ j, ‖w j‖ ≤ 1) → |jet F q I w| ≤ β) →
      (∀ q ∈ chart (R := R') τ, ∀ (I : Fin 3 → Site R' R') (w : Fin 3 → Amb n),
        (∀ j, ‖w j‖ ≤ 1) → |jet F' q I w| ≤ β) →
      0 ≤ v → IncrementMatch false τ β v 0 F F' →
      ∀ (s : ℕ) (x y : Site R R), Margin s x → Margin s y →
        |K x y - K' (moveSite R' x) (moveSite R' y)| ≤ Γ * β * Real.exp (-v * s / 3) := by
  let t₀ := min (τ / 8) 1
  have ht₀ : 0 < t₀ := lt_min (by positivity) one_pos
  refine ⟨2 * (4 / t₀ ^ 2 + 32), by positivity, ?_⟩
  intro n R R' _ _ hn hR F F' K K' h h' hK hK' hs hs' β v hβ hjet hjet' hv hinc s x y hx hy
  obtain ⟨e, u, hu, he⟩ : ∃ (e : Sph n) (u : Amb n), ‖u‖ = 1 ∧ inner ℝ (e : Amb n) u = 0 := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    refine ⟨⟨EuclideanSpace.single a (1 : ℝ), by simp⟩, EuclideanSpace.single b (1 : ℝ),
      by simp, ?_⟩
    simp [EuclideanSpace.inner_single_left, hab]
  let E := Real.exp (-v * s / 3)
  let t := t₀ * E
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ v * s := mul_nonneg hv (Nat.cast_nonneg _)
    linarith
  have ht : 0 < t := mul_pos ht₀ hE
  have htτ : t ≤ τ / 8 := (mul_le_of_le_one_right ht₀.le hE1).trans (min_le_left _ _)
  have ht1 : t₀ ≤ 1 := min_le_right _ _
  let B := β * E * (4 / t₀ ^ 2 + 32)
  have block (A : Finset (Site R R)) (hc : A.card ≤ 2) (hA : ∀ z ∈ A, Margin s z) :
      |(∑ a ∈ A, ∑ b ∈ A, K a b) -
        ∑ a ∈ A, ∑ b ∈ A, K' (moveSite R' a) (moveSite R' b)| ≤ B := by
    refine (block_compare h h' hK hK' hτ hjet hjet' hinc hR hu he A s hA ht htτ).trans ?_
    have hc' : (A.card : ℝ) ≤ 2 := by exact_mod_cast hc
    have hc3 : (A.card : ℝ) ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hc' 3).trans_eq (by norm_num)
    have hexp : Real.exp (-v * s) = E ^ 3 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h1 : 2 * (β * A.card * Real.exp (-v * s)) / t ^ 2 ≤ β * E * (4 / t₀ ^ 2) := by
      rw [hexp, div_le_iff₀ (by positivity)]
      have e1 : β * E * (4 / t₀ ^ 2) * t ^ 2 = 2 * (β * 2 * E ^ 3) := by
        simp only [t]
        field_simp
        ring
      rw [e1]
      gcongr
    have h2 : 4 * ((A.card : ℝ) ^ 3 * β) * t ≤ β * E * 32 := by
      calc _ ≤ 4 * (8 * β) * (1 * E) := by
            simp only [t]
            gcongr
        _ = β * E * 32 := by ring
    exact (add_le_add h1 h2).trans_eq (by simp only [B]; ring)
  have hB : 0 ≤ B := by positivity
  have goal : 2 * (4 / t₀ ^ 2 + 32) * β * E = 2 * B := by
    simp only [B]
    ring
  change _ ≤ 2 * (4 / t₀ ^ 2 + 32) * β * E
  rw [goal]
  have single (z : Site R R) (hz : Margin s z) :
      |K z z - K' (moveSite R' z) (moveSite R' z)| ≤ B := by
    have := block {z} (by simp) (by simpa using hz)
    simpa only [Finset.sum_singleton] using this
  by_cases hxy : x = y
  · subst hxy
    exact (single x hx).trans (by linarith)
  have hpair := block {x, y} (Finset.card_le_two) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]
      exact hy)
  simp only [Finset.sum_pair hxy] at hpair
  have e1 : K y x = K x y := congrFun (congrFun hs x) y
  have e2 : K' (moveSite R' y) (moveSite R' x) = K' (moveSite R' x) (moveSite R' y) :=
    congrFun (congrFun hs' _) _
  rw [e1, e2] at hpair
  have a := single x hx
  have b := single y hy
  rw [abs_le] at hpair a b ⊢
  constructor <;> linarith [hpair.1, hpair.2, a.1, a.2, b.1, b.2]

end SigmaModel.CompactInitialGrid
