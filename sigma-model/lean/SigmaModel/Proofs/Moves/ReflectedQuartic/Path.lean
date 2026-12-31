module

public import SigmaModel.Proofs.Compact.Quartic.Taylor
public import SigmaModel.Proofs.Compact.Fold.FoldContract
public import SigmaModel.Proofs.Compact.MinimumMatch.RemainderIncrement

/-! Short simultaneous paths and localized increments for P2:L1212–1221. -/

public section

namespace SigmaModel.ReflectedQuartic

open Compact CompactQuartic Set
open scoped BigOperators

noncomputable section

variable {R n : ℕ} [NeZero R]

/-- The pointwise folding estimates used to interpolate a clamp step. -/
structure FoldBounds (n : ℕ) (V : ℝ) : Prop where
  bound : ∀ e q q' : Sph n, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖compactFoldContract e q t‖ = 1 ∧
    ‖compactFoldContract e q t - compactFoldContract e q' t‖ ≤
      ‖(q : Amb n) - (q' : Amb n)‖ ∧
    ‖deriv (compactFoldContract e q) t‖ ≤ V * ‖(q : Amb n) - (e : Amb n)‖
  start : ∀ e q : Sph n, compactFoldContract e q 0 = (e : Amb n)
  finish : ∀ e q : Sph n, ‖(q : Amb n) - (e : Amb n)‖ ≤ 1 / 2 →
    compactFoldContract e q 1 = q

omit [NeZero R] in
theorem foldBounds_exists (hn : 3 ≤ n) : ∃ V : ℝ, 0 < V ∧ FoldBounds n V := by
  obtain ⟨V, hV, h⟩ := CompactFoldContract.proof n hn
  exact ⟨V, hV, ⟨fun e q q' => (h e q q').1, fun e q => (h e q q).2.1,
    fun e q hq => (h e q q).2.2 (fold_agrees_of_chord hq)⟩⟩

/-- A single step between two configurations. Only the initial bond bound is needed. -/
structure SpinStep (R n : ℕ) (w : ℝ) where
  start : Config (Site R R) n
  finish : Config (Site R R) n
  chords : ∀ e : Bond R, chord start e ≤ w
  close : ∀ x, ‖(finish x : Amb n) - (start x : Amb n)‖ ≤ w

namespace SpinStep

variable {w V : ℝ} (P : SpinStep R n w)

def path (t : ℝ) : Site R R → Amb n :=
  fun x => compactFoldContract (P.start x) (P.finish x) t

def velocity (t : ℝ) : Site R R → Amb n :=
  fun x => deriv (compactFoldContract (P.start x) (P.finish x)) t

def config (h : FoldBounds n V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Config (Site R R) n :=
  fun x => ⟨P.path t x, mem_sphere_zero_iff_norm.mpr
    ((h.bound (P.start x) (P.finish x) (P.finish x) t ht).1)⟩

omit [NeZero R] in
theorem path_deriv (t : ℝ) : HasDerivAt P.path (P.velocity t) t :=
  hasDerivAt_pi.mpr fun x => (fold_differentiable (P.start x) (P.finish x) t).hasDerivAt

omit [NeZero R] in
private theorem fold_self (e : Sph n) (t : ℝ) : compactFoldContract e e t = e := by
  simp [compactFoldContract, Real.arccos_one, Real.pi_nonneg,
    min_eq_left (show (0 : ℝ) ≤ Real.pi / 4 by positivity)]

omit [NeZero R] in
theorem velocity_zero (t : ℝ) (x : Site R R) (hx : P.finish x = P.start x) :
    P.velocity t x = 0 := by
  unfold velocity
  rw [hx, show compactFoldContract (P.start x) (P.start x) =
    (fun _ : ℝ => (P.start x : Amb n)) from funext (fold_self (P.start x))]
  simp

omit [NeZero R] in
theorem config_close (h : FoldBounds n V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : Site R R) : ‖(P.config h t ht x : Amb n) - P.start x‖ ≤ w := by
  have hb := (h.bound (P.start x) (P.finish x) (P.start x) t ht).2.1
  rw [fold_self] at hb
  exact hb.trans (P.close x)

omit [NeZero R] in
theorem config_chord (h : FoldBounds n V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (e : Bond R) : chord (P.config h t ht) e ≤ 3 * w := by
  unfold chord
  have h₁ := P.config_close h t ht e.1
  have h₂ := P.config_close h t ht e.tip
  have h₃ := P.chords e
  unfold chord at h₃
  calc
    _ ≤ ‖(P.config h t ht e.1 : Amb n) - P.start e.1‖ +
        ‖(P.start e.1 : Amb n) - P.config h t ht e.tip‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ ‖(P.config h t ht e.1 : Amb n) - P.start e.1‖ +
        (‖(P.start e.1 : Amb n) - P.start e.tip‖ +
        ‖(P.start e.tip : Amb n) - P.config h t ht e.tip‖) := by
      gcongr
      exact norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by rw [norm_sub_rev (P.start e.tip : Amb n)]; linarith

omit [NeZero R] in
theorem velocity_bound (h : FoldBounds n V) (hV : 0 ≤ V)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) :
    ‖P.velocity t x‖ ≤ V * w :=
  ((h.bound (P.start x) (P.finish x) (P.finish x) t ht).2.2).trans
    (mul_le_mul_of_nonneg_left (P.close x) hV)

omit [NeZero R] in
theorem config_zero (h : FoldBounds n V) : P.config h 0 (by simp) = P.start := by
  funext x
  apply Subtype.ext
  exact h.start _ _

omit [NeZero R] in
theorem config_one (h : FoldBounds n V) (hw : w ≤ 1 / 2) :
    P.config h 1 (by simp) = P.finish := by
  funext x
  apply Subtype.ext
  exact h.finish _ _ ((P.close x).trans hw)

omit [NeZero R] in
theorem config_agree (Q : SpinStep R n w) (h : FoldBounds n V)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R)
    (h₀ : P.start x = Q.start x) (h₁ : P.finish x = Q.finish x) :
    P.config h t ht x = Q.config h t ht x := by
  apply Subtype.ext
  change P.path t x = Q.path t x
  simp [path, h₀, h₁]

omit [NeZero R] in
theorem velocity_agree (Q : SpinStep R n w) (t : ℝ) (x : Site R R)
    (h₀ : P.start x = Q.start x) (h₁ : P.finish x = Q.finish x) :
    P.velocity t x = Q.velocity t x := by
  simp [velocity, h₀, h₁]

/-- One site's contribution to the derivative along a clamp step. -/
def contribution (P : SpinStep R n w) (W : Config (Site R R) n → ℝ)
    (t : ℝ) (x : Site R R) : ℝ :=
  fderiv ℝ (normalizedExtension W) (P.path t) (Pi.single x (P.velocity t x))

omit [NeZero R] in
theorem contribution_zero (W : Config (Site R R) n → ℝ) (t : ℝ) (x : Site R R)
    (hx : P.finish x = P.start x) : P.contribution W t x = 0 := by
  simp [contribution, P.velocity_zero t x hx]

theorem contribution_bound (h : FoldBounds n V) (hV : 0 ≤ V)
    (W : Config (Site R R) n → ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : Site R R) {A : ℝ} (hA : 0 ≤ A)
    (hj : ∀ v : Amb n, ‖v‖ ≤ 1 → |jet W (P.config h t ht) ![x] ![v]| ≤ A) :
    |P.contribution W t x| ≤ A * (V * w) := by
  refine (CompactMinimumComparison.first_jet_scale W (P.config h t ht) x A hj
    (P.velocity t x)).trans ?_
  exact mul_le_mul_of_nonneg_left (P.velocity_bound h hV t ht x) hA

theorem contribution_agree (Q : SpinStep R n w) (h : FoldBounds n V) (hV : 0 ≤ V)
    {τ B r : ℝ} (hB : 0 ≤ B) (W : Config (Site R R) n → ℝ)
    (hW : IsRegularEnergy τ B r W) (hwτ : 3 * w < τ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) (s : ℕ)
    (ha : ∀ y, siteDist y x ≤ s → P.start y = Q.start y ∧ P.finish y = Q.finish y) :
    |P.contribution W t x - Q.contribution W t x| ≤
      B * Real.exp (-r * s) * (V * w) := by
  have hp : P.config h t ht ∈ chart τ := fun e => (P.config_chord h t ht e).trans_lt hwτ
  have hq : Q.config h t ht ∈ chart τ := fun e => (Q.config_chord h t ht e).trans_lt hwτ
  have hx := ha x (by simp [siteDist])
  have hv := P.velocity_agree Q t x hx.1 hx.2
  unfold contribution
  rw [← hv]
  refine (CompactMinimumComparison.fderiv_agreement hW hp hq x s
    (fun y hy => P.config_agree Q h t ht y (ha y hy).1 (ha y hy).2)
    (P.velocity t x)).trans ?_
  exact mul_le_mul_of_nonneg_left (P.velocity_bound h hV t ht x) (by positivity)

/-- The derivative of the energy along the simultaneous path is the sum of site terms. -/
theorem energy_deriv (h : FoldBounds n V)
    {τ B r : ℝ} {W : Config (Site R R) n → ℝ}
    (hW : IsRegularEnergy τ B r W) (hwτ : 3 * w < τ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun z => normalizedExtension W (P.path z))
      (∑ x, P.contribution W t x) t := by
  have hp : P.config h t ht ∈ chart τ := fun e => (P.config_chord h t ht e).trans_lt hwτ
  have hd := (smooth_at_config hW.1 hp).differentiableAt (by norm_num)
  have he : P.velocity t = ∑ x, Pi.single x (P.velocity t x) := by
    funext x
    simp
  have hf := hd.hasFDerivAt.comp_hasDerivAt t (P.path_deriv t)
  rw [he, map_sum] at hf
  exact hf

/-- Integrate a summable bound on the paired site derivatives. -/
theorem paired_increment (Q : SpinStep R n w) (h : FoldBounds n V)
    {τ B r : ℝ} {W : Config (Site R R) n → ℝ}
    (hW : IsRegularEnergy τ B r W) (hwτ : 3 * w < τ) (hw : w ≤ 1 / 2)
    (b : Site R R → ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      |P.contribution W t x - Q.contribution W t x| ≤ b x) :
    |(W P.finish - W Q.finish) - (W P.start - W Q.start)| ≤ ∑ x, b x := by
  let f (t : ℝ) := normalizedExtension W (P.path t) - normalizedExtension W (Q.path t)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (∑ x, (P.contribution W t x - Q.contribution W t x)) t := by
    rw [Finset.sum_sub_distrib]
    exact (P.energy_deriv h hW hwτ t ht).sub (Q.energy_deriv h hW hwτ t ht)
  have hc : DifferentiableOn ℝ f (Icc 0 1) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1)
    hc.continuousOn (hc.mono Ioo_subset_Icc_self)
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv] at he
  have hsum := (Finset.abs_sum_le_sum_abs
    (fun x => P.contribution W t x - Q.contribution W t x) Finset.univ).trans
      (Finset.sum_le_sum fun x _ => hb t (Ioo_subset_Icc_self ht) x)
  simp only [sub_zero, div_one] at he
  rw [he] at hsum
  have h₀ : f 0 = W P.start - W Q.start := by
    unfold f
    rw [show P.path 0 = (fun x => (P.config h 0 (by simp) x : Amb n)) from rfl,
      show Q.path 0 = (fun x => (Q.config h 0 (by simp) x : Amb n)) from rfl,
      normalizedExtension_coe, normalizedExtension_coe, P.config_zero, Q.config_zero]
  have h₁ : f 1 = W P.finish - W Q.finish := by
    unfold f
    rw [show P.path 1 = (fun x => (P.config h 1 (by simp) x : Amb n)) from rfl,
      show Q.path 1 = (fun x => (Q.config h 1 (by simp) x : Amb n)) from rfl,
      normalizedExtension_coe, normalizedExtension_coe, P.config_one h hw, Q.config_one h hw]
  rwa [h₀, h₁] at hsum

end SpinStep

end

end SigmaModel.ReflectedQuartic
