module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Proofs.Del.ChildInsertionPath.Profile
public import SigmaModel.Proofs.Compact.MinimumMatch.RemainderIncrement
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Energy estimates along normalised segments (P2:L4039–4049)

The quadratic part of the energy is convex, so no first variation of the kernel is needed for
the interpolation between two fields which differ by little. The remainder is controlled by its
first derivatives, the penalty is constant for small chords, and increments with a common
matched neighbourhood are close.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del

variable {R n : ℕ} [NeZero R]

/-! ### The quadratic form of an ambient field -/

/-- The quadratic form of the kernel on ambient fields. -/
noncomputable def quadForm (K : Matrix (Site R R) (Site R R) ℝ) (z : Site R R → Amb n) : ℝ :=
  (∑ x, ∑ y, K x y * inner ℝ (z x) (z y)) / 2

/-- The kernel applied to a field. -/
@[expose] noncomputable def kernelAt (K : Matrix (Site R R) (Site R R) ℝ) (z : Site R R → Amb n)
    (x : Site R R) : Amb n :=
  ∑ y, K x y • z y

/-- The facts on the precision kernel which are used. -/
structure KernelFacts (K : Matrix (Site R R) (Site R R) ℝ) (S : ℝ) : Prop where
  symm : K.transpose = K
  row : ∀ x, ∑ y, K x y = 0
  psd : ∀ f : Site R R → ℝ, 0 ≤ quadratic K f
  sum : ∀ x, ∑ y, |K x y| ≤ S

variable {K : Matrix (Site R R) (Site R R) ℝ} {S : ℝ}

private theorem kernel_swap (h : KernelFacts K S) (x y : Site R R) : K x y = K y x :=
  congrFun (congrFun h.symm y) x

private theorem sum_swap_inner (h : KernelFacts K S) (z e : Site R R → Amb n) :
    ∑ x, ∑ y, K x y * inner ℝ (z x) (e y) = ∑ x, inner ℝ (kernelAt K z x) (e x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kernelAt, sum_inner]
  exact Finset.sum_congr rfl fun x _ => by rw [real_inner_smul_left, kernel_swap h x y]

private theorem sum_inner_kernel (z e : Site R R → Amb n) :
    ∑ x, ∑ y, K x y * inner ℝ (e x) (z y) = ∑ x, inner ℝ (kernelAt K z x) (e x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_comm, kernelAt, inner_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [real_inner_smul_right]

theorem quadForm_add (h : KernelFacts K S) (z e : Site R R → Amb n) :
    quadForm K (fun x => z x + e x) =
      quadForm K z + ∑ x, inner ℝ (kernelAt K z x) (e x) + quadForm K e := by
  have key : ∑ x, ∑ y, K x y * inner ℝ (z x + e x) (z y + e y) =
      (∑ x, ∑ y, K x y * inner ℝ (z x) (z y)) + (∑ x, ∑ y, K x y * inner ℝ (z x) (e y)) +
        (∑ x, ∑ y, K x y * inner ℝ (e x) (z y)) +
        ∑ x, ∑ y, K x y * inner ℝ (e x) (e y) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [inner_add_left, inner_add_right, inner_add_right]
    ring
  unfold quadForm
  rw [key, sum_swap_inner h z e, sum_inner_kernel z e]
  ring

theorem quadForm_nonneg (h : KernelFacts K S) (e : Site R R → Amb n) : 0 ≤ quadForm K e := by
  have key : ∑ x, ∑ y, K x y * inner ℝ (e x) (e y) =
      ∑ a : Fin n, quadratic K (fun x => e x a) := by
    simp only [quadratic, PiLp.inner_apply, Real.inner_apply, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
  unfold quadForm
  rw [key]
  exact div_nonneg (Finset.sum_nonneg fun a _ => h.psd _) zero_le_two

theorem quadForm_le (h : KernelFacts K S) (e : Site R R → Amb n) :
    quadForm K e ≤ S / 2 * ∑ x, ‖e x‖ ^ 2 := by
  have h1 (x y : Site R R) : K x y * inner ℝ (e x) (e y) ≤
      |K x y| * ‖e x‖ ^ 2 / 2 + |K x y| * ‖e y‖ ^ 2 / 2 := by
    have h2 : K x y * inner ℝ (e x) (e y) ≤ |K x y| * (‖e x‖ * ‖e y‖) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖e x‖ ‖e y‖) (abs_nonneg (K x y))
    nlinarith
  have hx : ∑ x, ∑ y, |K x y| * ‖e x‖ ^ 2 / 2 ≤ S * (∑ x, ‖e x‖ ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.sum x) (sq_nonneg _)) zero_le_two
  have hy : ∑ x, ∑ y, |K x y| * ‖e y‖ ^ 2 / 2 ≤ S * (∑ x, ‖e x‖ ^ 2) / 2 := by
    rw [Finset.sum_comm]
    refine le_of_eq_of_le ?_ hx
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      rw [kernel_swap h x y]
  have key : ∑ x, ∑ y, K x y * inner ℝ (e x) (e y) ≤ S * ∑ x, ‖e x‖ ^ 2 := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y).trans ?_
    simp only [Finset.sum_add_distrib]
    linarith
  unfold quadForm
  linarith

theorem quadForm_lineAt_le (h : KernelFacts K S) (p q : Site R R → Amb n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quadForm K (fun x => lineAt (p x) (q x) t) ≤
      (1 - t) * quadForm K p + t * quadForm K q := by
  have key : quadForm K (fun x => lineAt (p x) (q x) t) =
      (1 - t) * quadForm K p + t * quadForm K q -
        t * (1 - t) * quadForm K (fun x => q x - p x) := by
    have e : ∑ x, ∑ y, K x y * inner ℝ (lineAt (p x) (q x) t) (lineAt (p y) (q y) t) =
        (1 - t) * (∑ x, ∑ y, K x y * inner ℝ (p x) (p y)) +
          t * (∑ x, ∑ y, K x y * inner ℝ (q x) (q y)) -
          t * (1 - t) * ∑ x, ∑ y, K x y * inner ℝ (q x - p x) (q y - p y) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [lineAt, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    unfold quadForm
    rw [e]
    ring
  rw [key]
  have h0 := quadForm_nonneg h (fun x => q x - p x)
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  linarith [mul_nonneg h1 h0]

theorem hasDerivAt_quadForm (h : KernelFacts K S) {γ : ℝ → Site R R → Amb n}
    {d : Site R R → Amb n} {t : ℝ} (hγ : ∀ x, HasDerivAt (fun u => γ u x) (d x) t) :
    HasDerivAt (fun u => quadForm K (γ u)) (∑ x, inner ℝ (kernelAt K (γ t) x) (d x)) t := by
  have h1 : HasDerivAt (fun u => ∑ x, ∑ y, K x y * inner ℝ (γ u x) (γ u y))
      (∑ x, ∑ y, K x y * (inner ℝ (γ t x) (d y) + inner ℝ (d x) (γ t y))) t :=
    HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      ((hγ x).inner ℝ (hγ y)).const_mul _
  have e : ∑ x, ∑ y, K x y * (inner ℝ (γ t x) (d y) + inner ℝ (d x) (γ t y)) =
      2 * ∑ x, inner ℝ (kernelAt K (γ t) x) (d x) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_swap_inner h, sum_inner_kernel]
    ring
  rw [e] at h1
  have h2 := h1.div_const 2
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h2
  exact h2

/-! ### Normalised interpolation of spin fields -/

/-- The normalised segment between two spin fields. -/
noncomputable def nlerp (q₀ q₁ : Config (Site R R) n) (t : ℝ) : Config (Site R R) n :=
  fun x => if h : lineAt (q₀ x : Amb n) (q₁ x) t ≠ 0 then unitSpin _ h else q₀ x

section
variable {q₀ q₁ : Config (Site R R) n} {ε : ℝ}

omit [NeZero R] in
theorem nlerp_coe (hε : ε ≤ 1) (h : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ ε) (t : ℝ) (x : Site R R) :
    (nlerp q₀ q₁ t x : Amb n) = hat (lineAt (q₀ x : Amb n) (q₁ x) t) := by
  have h1 := half_le_norm_lineAt (norm_eq_of_mem_sphere (q₀ x))
    (norm_eq_of_mem_sphere (q₁ x)) (by rw [norm_sub_rev]; exact (h x).trans hε) t
  have h0 : lineAt (q₀ x : Amb n) (q₁ x) t ≠ 0 := norm_pos_iff.mp (by linarith)
  unfold nlerp
  rw [dite_eq_left h0]
  rfl

omit [NeZero R] in
theorem nlerp_zero (hε : ε ≤ 1) (h : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ ε) :
    nlerp q₀ q₁ 0 = q₀ := by
  funext x
  refine Subtype.ext ?_
  rw [nlerp_coe hε h]
  simp [lineAt, hat_of_unit]

omit [NeZero R] in
theorem nlerp_one (hε : ε ≤ 1) (h : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ ε) :
    nlerp q₀ q₁ 1 = q₁ := by
  funext x
  refine Subtype.ext ?_
  rw [nlerp_coe hε h]
  simp [lineAt, hat_of_unit]

omit [NeZero R] in
theorem nlerp_of_eq (hε : ε ≤ 1) (h : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ ε) (t : ℝ) {x : Site R R}
    (hx : q₀ x = q₁ x) : nlerp q₀ q₁ t x = q₀ x := by
  refine Subtype.ext ?_
  rw [nlerp_coe hε h, ← hx]
  have : lineAt (q₀ x : Amb n) (q₀ x) t = q₀ x := by
    unfold lineAt
    module
  rw [this, hat_of_unit (norm_eq_of_mem_sphere _)]

omit [NeZero R] in
theorem norm_nlerp_sub_le (hε : ε ≤ 1) (h : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ ε) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Site R R) :
    ‖(nlerp q₀ q₁ t x : Amb n) - nlerp q₀ q₁ u x‖ ≤ 4 * ε * |t - u| := by
  rw [nlerp_coe hε h, nlerp_coe hε h]
  have hp := norm_eq_of_mem_sphere (q₀ x)
  have hq := norm_eq_of_mem_sphere (q₁ x)
  refine (norm_hat_lineAt_sub_hat hp hq (by rw [norm_sub_rev]; exact (h x).trans hε) ht
    hu).trans ?_
  rw [norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x) (by norm_num))
    (abs_nonneg _)

omit [NeZero R] in
theorem norm_nlerp_sub_left (hε : ε ≤ 1) (h : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ ε) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Site R R) :
    ‖(nlerp q₀ q₁ t x : Amb n) - q₀ x‖ ≤ 4 * ε := by
  have h1 := norm_nlerp_sub_le hε h ht (Set.left_mem_Icc.mpr zero_le_one) x
  rw [nlerp_zero hε h, sub_zero, abs_of_nonneg ht.1] at h1
  have h0 : 0 ≤ ε := (norm_nonneg _).trans (h x)
  exact h1.trans (mul_le_of_le_one_right (by linarith) ht.2)

end

/-! ### The remainder -/

theorem fderiv_single_le {U : Config (Site R R) n → ℝ} {q : Config (Site R R) n}
    {x : Site R R} {g : ℝ} (h : ∀ v : Amb n, ‖v‖ ≤ 1 → |jet U q ![x] ![v]| ≤ g) (w : Amb n) :
    |fderiv ℝ (normalizedExtension U) (fun y => (q y : Amb n)) (Pi.single x w)| ≤ g * ‖w‖ := by
  have hj (v : Amb n) : jet U q ![x] ![v] =
      fderiv ℝ (normalizedExtension U) (fun y => (q y : Amb n)) (Pi.single x v) := by
    unfold jet
    rw [iteratedFDeriv_one_apply]
    rfl
  by_cases hw : w = 0
  · simp [hw]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h1 := h (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  rw [hj, Pi.single_smul, map_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_le_iff₀ (by positivity)] at h1
  rwa [mul_comm]

/-- The data of a normalised segment with few moving sites and bounded remainder force. -/
structure Segment (K : Matrix (Site R R) (Site R R) ℝ) (U : Config (Site R R) n → ℝ)
    (τ : ℝ) (q₀ q₁ : Config (Site R R) n) (Ω : Finset (Site R R)) (ε g : ℝ) : Prop where
  small : ε ≤ 1
  eps_nonneg : 0 ≤ ε
  close : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ ε
  off : ∀ x ∉ Ω, q₀ x = q₁ x
  chart : ∀ t ∈ Set.Icc (0 : ℝ) 1, nlerp q₀ q₁ t ∈ Compact.chart τ
  smooth : ∀ q ∈ Compact.chart (R := R) (n := n) τ,
    DifferentiableAt ℝ (normalizedExtension (remainder K U)) (fun x => (q x : Amb n))
  grad_nonneg : 0 ≤ g
  force : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Ω, ∀ v : Amb n, ‖v‖ ≤ 1 →
    |jet (remainder K U) (nlerp q₀ q₁ t) ![x] ![v]| ≤ g

namespace Segment

variable {U : Config (Site R R) n → ℝ} {τ : ℝ} {q₀ q₁ : Config (Site R R) n}
  {Ω : Finset (Site R R)} {ε g : ℝ}

private theorem deriv_data (h : Segment K U τ q₀ q₁ Ω ε g) (t : ℝ) :
    ∃ d : Site R R → Amb n,
      (∀ x, HasDerivAt (fun u => hat (lineAt (q₀ x : Amb n) (q₁ x) u)) (d x) t) ∧
      (∀ x ∈ Ω, ‖d x‖ ≤ 4 * ε) ∧ ∀ x ∉ Ω, d x = 0 := by
  have hd (x : Site R R) := hasDerivAt_hat_lineAt (norm_eq_of_mem_sphere (q₀ x))
    (norm_eq_of_mem_sphere (q₁ x)) (by rw [norm_sub_rev]; exact (h.close x).trans h.small) t
  choose d hd hb using hd
  refine ⟨d, hd, fun x _ => (hb x).trans ?_, fun x hx => ?_⟩
  · rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (h.close x) (by norm_num)
  · have := hb x
    rw [h.off x hx, sub_self, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this

private theorem sum_on_le (Ω : Finset (Site R R)) {a : Site R R → ℝ} {c : ℝ}
    (ha : ∀ x ∈ Ω, a x ≤ c) (h0 : ∀ x ∉ Ω, a x = 0) : ∑ x, a x ≤ Ω.card * c := by
  rw [← Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => h0 x hx]
  exact (Finset.sum_le_card_nsmul Ω a c ha).trans_eq (nsmul_eq_mul _ _)

theorem remainder_sub (h : Segment K U τ q₀ q₁ Ω ε g) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |remainder K U (nlerp q₀ q₁ t) - remainder K U (nlerp q₀ q₁ u)| ≤
      Ω.card * (g * (4 * ε)) * |t - u| := by
  set F := normalizedExtension (remainder K U) with hF
  set γ : ℝ → Site R R → Amb n := fun s x => hat (lineAt (q₀ x : Amb n) (q₁ x) s) with hγ
  have hc (s : ℝ) : (fun x => (nlerp q₀ q₁ s x : Amb n)) = γ s :=
    funext fun x => nlerp_coe h.small h.close s x
  have hv (s : ℝ) : F (γ s) = remainder K U (nlerp q₀ q₁ s) := by
    rw [hF, ← hc]
    exact CompactMinimumComparison.normalizedExtension_coe _ _
  have hder (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∃ a : ℝ, HasDerivAt (fun r => F (γ r)) a s ∧ ‖a‖ ≤ Ω.card * (g * (4 * ε)) := by
    obtain ⟨d, hd, hb, h0⟩ := h.deriv_data s
    have hγ' : HasDerivAt γ d s := hasDerivAt_pi.mpr hd
    have hFd : DifferentiableAt ℝ F (γ s) := by
      rw [← hc]
      exact h.smooth _ (h.chart s hs)
    refine ⟨fderiv ℝ F (γ s) d, hFd.hasFDerivAt.comp_hasDerivAt s hγ', ?_⟩
    have e : fderiv ℝ F (γ s) d = ∑ x, fderiv ℝ F (γ s) (Pi.single x (d x)) := by
      rw [← map_sum, Finset.univ_sum_single]
    rw [e]
    refine (norm_sum_le _ _).trans (sum_on_le Ω (fun x hx => ?_) fun x hx => ?_)
    · have := fderiv_single_le (h.force s hs x hx) (d x)
      rw [← hF, hc] at this
      rw [Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_left (hb x hx) h.grad_nonneg)
    · rw [h0 x hx, Pi.single_zero, map_zero, norm_zero]
  choose! a ha hb using hder
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => F (γ r)) (f' := a) (C := Ω.card * (g * (4 * ε)))
    (fun s hs => (ha s hs).hasDerivWithinAt) (fun s hs => hb s hs) hu ht
  rwa [hv, hv, Real.norm_eq_abs, Real.norm_eq_abs] at this

private theorem norm_kernelAt_le (hK : KernelFacts K S) {z : Site R R → Amb n}
    (hz : ∀ x, ‖z x‖ ≤ 1) (x : Site R R) : ‖kernelAt K z x‖ ≤ S := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans (hK.sum x))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz y)

theorem quadForm_sub (h : Segment K U τ q₀ q₁ Ω ε g) (hK : KernelFacts K S) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |quadForm K (fun x => (nlerp q₀ q₁ t x : Amb n)) - quadForm K (fun x => (q₀ x : Amb n))| ≤
      Ω.card * (S * (4 * ε)) := by
  set γ : ℝ → Site R R → Amb n := fun s x => hat (lineAt (q₀ x : Amb n) (q₁ x) s) with hγ
  have hc (s : ℝ) : (fun x => (nlerp q₀ q₁ s x : Amb n)) = γ s :=
    funext fun x => nlerp_coe h.small h.close s x
  have hS : 0 ≤ S := (Finset.sum_nonneg fun y _ => abs_nonneg _).trans (hK.sum 0)
  have hder (s : ℝ) : ∃ a : ℝ, HasDerivAt (fun r => quadForm K (γ r)) a s ∧
      ‖a‖ ≤ Ω.card * (S * (4 * ε)) := by
    obtain ⟨d, hd, hb, h0⟩ := h.deriv_data s
    refine ⟨_, hasDerivAt_quadForm (γ := γ) hK hd,
      (norm_sum_le _ _).trans (sum_on_le Ω (fun x hx => ?_) fun x hx => ?_)⟩
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul (norm_kernelAt_le hK (fun y => ?_) x)
        (hb x hx) (norm_nonneg _) hS)
      rw [← hc]
      exact (norm_eq_of_mem_sphere (nlerp q₀ q₁ s y)).le
    · rw [h0 x hx, inner_zero_right, norm_zero]
  choose a ha hb using hder
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => quadForm K (γ r)) (f' := a) (C := Ω.card * (S * (4 * ε)))
    (fun s _ => (ha s).hasDerivWithinAt) (fun s _ => hb s) h0mem ht
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1, ← hc, ← hc,
    nlerp_zero h.small h.close] at this
  have h4 := h.eps_nonneg
  exact this.trans (mul_le_of_le_one_right (by positivity) ht.2)

theorem energy_eq (q : Config (Site R R) n) :
    U q = quadForm K (fun x => (q x : Amb n)) + remainder K U q := by
  unfold remainder quadForm spinQuadratic
  ring

/-- The energy changes by at most the number of moving sites times their displacement. -/
theorem energy_sub_le (h : Segment K U τ q₀ q₁ Ω ε g) (hK : KernelFacts K S) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |U (nlerp q₀ q₁ t) - U q₀| ≤ Ω.card * ((S + g) * (4 * ε)) := by
  have h1 := h.quadForm_sub hK ht
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h2 := h.remainder_sub ht h0mem
  rw [sub_zero, abs_of_nonneg ht.1, nlerp_zero h.small h.close] at h2
  have h3 : |remainder K U (nlerp q₀ q₁ t) - remainder K U q₀| ≤ Ω.card * (g * (4 * ε)) := by
    have h4 := h.eps_nonneg
    have h5 := h.grad_nonneg
    exact h2.trans (mul_le_of_le_one_right (by positivity) ht.2)
  rw [energy_eq (K := K) (U := U) (nlerp q₀ q₁ t), energy_eq (K := K) (U := U) q₀,
    add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans_eq ?_)
  ring

/-- Convexity of the quadratic part bounds the energy between the two ends. -/
theorem energy_le_convex (h : Segment K U τ q₀ q₁ Ω ε g) (hK : KernelFacts K S) {t κ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x ∈ Ω, ‖kernelAt K (fun y => lineAt (q₀ y : Amb n) (q₁ y) t) x‖ ≤ κ) :
    U (nlerp q₀ q₁ t) ≤ (1 - t) * U q₀ + t * U q₁ +
      Ω.card * (κ * ε ^ 2 + S / 2 * ε ^ 4 + g * (4 * ε)) := by
  set z : Site R R → Amb n := fun y => lineAt (q₀ y : Amb n) (q₁ y) t with hz
  set e : Site R R → Amb n := fun y => (nlerp q₀ q₁ t y : Amb n) - z y with he
  have hS : 0 ≤ S := (Finset.sum_nonneg fun y _ => abs_nonneg _).trans (hK.sum 0)
  have hb (x : Site R R) : ‖e x‖ ≤ ε ^ 2 := by
    have h1 := norm_hat_lineAt_sub (norm_eq_of_mem_sphere (q₀ x))
      (norm_eq_of_mem_sphere (q₁ x)) (by rw [norm_sub_rev]; exact (h.close x).trans h.small) ht
    simp only [he, hz]
    rw [nlerp_coe h.small h.close]
    refine h1.trans ?_
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.close x) 2
  have h0 (x : Site R R) (hx : x ∉ Ω) : e x = 0 := by
    simp only [he, hz]
    rw [nlerp_of_eq h.small h.close t (h.off x hx), ← h.off x hx]
    unfold lineAt
    module
  have hq : quadForm K (fun x => (nlerp q₀ q₁ t x : Amb n)) =
      quadForm K z + ∑ x, inner ℝ (kernelAt K z x) (e x) + quadForm K e := by
    rw [← quadForm_add hK]
    congr 1
    funext x
    simp only [he]
    abel
  have h1 : ∑ x, inner ℝ (kernelAt K z x) (e x) ≤ Ω.card * (κ * ε ^ 2) := by
    refine sum_on_le Ω (fun x hx => ?_) fun x hx => by rw [h0 x hx, inner_zero_right]
    exact (real_inner_le_norm _ _).trans (mul_le_mul (hκ x hx) (hb x) (norm_nonneg _) hκ0)
  have h2 : quadForm K e ≤ Ω.card * (S / 2 * ε ^ 4) := by
    refine (quadForm_le hK e).trans ?_
    have h3 : ∑ x, ‖e x‖ ^ 2 ≤ Ω.card * ε ^ 4 := by
      refine sum_on_le Ω (fun x _ => ?_) fun x hx => by
        rw [h0 x hx, norm_zero, zero_pow two_ne_zero]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2).trans_eq ?_
      ring
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  have h3 := quadForm_lineAt_le hK (fun y => (q₀ y : Amb n)) (fun y => (q₁ y : Amb n)) ht
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have r0 := h.remainder_sub ht h0mem
  have r1 := h.remainder_sub h1mem ht
  rw [sub_zero, abs_of_nonneg ht.1, nlerp_zero h.small h.close] at r0
  rw [nlerp_one h.small h.close, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t),
    abs_sub_comm] at r1
  set M := (Ω.card : ℝ) * (g * (4 * ε)) with hM
  have hM0 : 0 ≤ M := by
    have h4 := h.eps_nonneg
    have h5 := h.grad_nonneg
    positivity
  have hr : remainder K U (nlerp q₀ q₁ t) ≤
      (1 - t) * remainder K U q₀ + t * remainder K U q₁ + M := by
    have a0 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans r0)
      (by linarith [ht.2] : 0 ≤ 1 - t)
    have a1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans r1) ht.1
    have hp : (1 - t) * (M * t) + t * (M * (1 - t)) ≤ M := by
      have : 2 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
      nlinarith [mul_le_mul_of_nonneg_left this hM0]
    nlinarith
  rw [energy_eq (K := K) (U := U) (nlerp q₀ q₁ t), energy_eq (K := K) (U := U) q₀,
    energy_eq (K := K) (U := U) q₁, hq]
  have e' : (Ω.card : ℝ) * (κ * ε ^ 2 + S / 2 * ε ^ 4 + g * (4 * ε)) =
      Ω.card * (κ * ε ^ 2) + Ω.card * (S / 2 * ε ^ 4) + M := by
    rw [hM]
    ring
  rw [e']
  change quadForm K z ≤ _ at h3
  nlinarith

end Segment

/-! ### The penalty and the increments -/

/-- The penalty does not change when only small chords change. -/
theorem V_eq_of_small (d : Tests) (hδ : 0 < d.δ) {q q' : Config (Site R R) n}
    (Ω : Finset (Site R R)) (h : ∀ x ∉ Ω, q x = q' x) {θ : ℝ} (h1 : θ ≤ 1) (h2 : θ ≤ d.δ)
    (hc : ∀ e : Bond R, e.1 ∈ Ω ∨ e.tip ∈ Ω → chord q e ≤ θ ∧ chord q' e ≤ θ) :
    d.V q = d.V q' := by
  have hB (c : ℝ) (h0 : 0 ≤ c) (hcθ : c ≤ θ) : d.B d.δ c = 0 := by
    refine penalty_zero d hδ ?_
    have h3 : c * c ≤ c * 1 := mul_le_mul_of_nonneg_left (hcθ.trans h1) h0
    nlinarith
  unfold Tests.V
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.1 ∈ Ω ∨ e.tip ∈ Ω
  · have h0 (p : Config (Site R R) n) : 0 ≤ chord p e := norm_nonneg _
    rw [hB _ (h0 q) (hc e he).1, hB _ (h0 q') (hc e he).2]
  · rw [not_or] at he
    unfold chord
    rw [h _ he.1, h _ he.2]

/-- Two increments supported in `A` with the same data on a neighbourhood of `A` are close. -/
theorem increment_near {U : Config (Site R R) n → ℝ} {τ η : ℝ} {s₀ : ℕ}
    (hm : IncrementMatch true τ 1 η s₀ U U) (A : Finset (Site R R)) (s : ℕ) (hs : s₀ ≤ s)
    {q₀ q₁ v₀ v₁ : Config (Site R R) n} (h₀ : q₀ ∈ chart τ) (h₁ : q₁ ∈ chart τ)
    (k₀ : v₀ ∈ chart τ) (k₁ : v₁ ∈ chart τ) (hq : ∀ x ∉ A, q₀ x = q₁ x)
    (hv : ∀ x ∉ A, v₀ x = v₁ x) (a₀ : ∀ x ∈ neighbourhood A s, q₀ x = v₀ x)
    (a₁ : ∀ x ∈ neighbourhood A s, q₁ x = v₁ x) :
    |(U q₁ - U q₀) - (U v₁ - U v₀)| ≤ A.card * Real.exp (-η * s) := by
  let m : Match A A s :=
    { equiv := Equiv.refl _
      changed := fun _ => Iff.rfl
      adjacency := fun _ _ => Iff.rfl
      sign := fun _ => 1
      shift := fun _ => 0
      sign_ok := fun _ => Or.inl rfl
      sameGrid := true
      same_side := fun _ => rfl
      cross := fun h => by simp at h
      coordinate := fun x j => by simp
      margin := fun x _ j h => by simp at h
      target_margin := fun y _ j _ h => by simp at h }
  have := hm A A s hs m rfl q₀ q₁ v₀ v₁ h₀ h₁ k₀ k₁ hq hv (fun x => a₀ x x.2)
    fun x => a₁ x x.2
  rwa [one_mul] at this

end SigmaModel.DelChildInsertionPath
