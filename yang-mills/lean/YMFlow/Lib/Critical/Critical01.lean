module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Facts

/-!
# YMFlow.Lib.Critical.Critical01

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.CondLaw.Lat`
- `YMFlow.M1.Proofs.Lift.Lat`
- `YMFlow.M2.Proofs.CritField.Lat.Count`
- `YMFlow.M2.Proofs.CritField.Gen.Fix`
- `YMFlow.M2.Proofs.CritField.Lp.Tsum`
- `YMFlow.M2.Proofs.CritField.Gen.FixSmooth`
- `YMFlow.M2.Proofs.CritField.Gen.Terms`
- `YMFlow.M2.Proofs.CritField.Gen.Inv`
- `YMFlow.M2.Proofs.CritField.Gen.Slice`
- `YMFlow.M2.Proofs.CritField.Gen.Smooth`
- `YMFlow.M2.Proofs.CritField.Gen.Uniform`
- `YMFlow.M2.Proofs.CritField.Loc.Log`
- `YMFlow.M2.Proofs.CritField.Gen.Hess`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

theorem val_coarsePt {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) (α : Dir) :
    (coarsePt h y α).val = b * (y α).val := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · have := Lf.pos
      rw [h, h0] at this
      simp at this
    · exact h0
  have hlt : (y α).val < (Lc : ℕ) := ZMod.val_lt _
  have : b * (y α).val < (Lf : ℕ) := by
    rw [h]
    exact Nat.mul_lt_mul_of_pos_left hlt hb
  exact ZMod.val_natCast_of_lt this

theorem coarsePt_injective {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) :
    Function.Injective (coarsePt h) := by
  intro y y' hy
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · have := Lf.pos
      rw [h, h0] at this
      simp at this
    · exact h0
  funext α
  have := congrArg (fun x => (x α).val) hy
  simp only [val_coarsePt] at this
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hb this)

theorem cellBase_coarsePt {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) :
    cellBase b (coarsePt h y) = y := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · have := Lf.pos
      rw [h, h0] at this
      simp at this
    · exact h0
  funext α
  simp only [cellBase, val_coarsePt, Nat.mul_div_cancel_left _ hb]
  exact ZMod.natCast_zmod_val _

theorem cellOff_coarsePt {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) :
    cellOff b (coarsePt h y) = 0 := by
  funext α
  simp [cellOff, val_coarsePt]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open YMFlow

theorem pdist_sub_zero (x y : Pt ℤ) : pdist x y = pdist (x - y) 0 := by
  unfold pdist
  simp

theorem pdist_add_self (x y : Pt ℤ) : pdist (x + y) y = pdist x 0 := by
  rw [pdist_sub_zero (x + y) y, add_sub_cancel_right]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

/-- A family with at most one nonzero term `G`. -/
theorem one_term {P : Type*} {p : P → Prop} [DecidablePred p] (hp : ∀ x x', p x → p x' → x = x') {G : ℝ}
    (hG : 0 ≤ G) : Summable (fun x => if p x then G else 0) ∧ ∑' x, (if p x then G else 0) ≤ G := by
  classical
  by_cases h : ∃ x, p x
  · obtain ⟨x₀, hx₀⟩ := h
    have e : (fun x => if p x then G else 0) = fun x => if x = x₀ then G else 0 := by
      funext x
      by_cases hx : p x
      · rw [if_pos hx, if_pos (hp _ _ hx hx₀)]
      · rw [if_neg hx, if_neg fun h => hx (by rw [h]; exact hx₀)]
    rw [e]
    exact ⟨(hasSum_ite_eq x₀ G).summable, (tsum_ite_eq x₀ _).le⟩
  · have e : (fun x => if p x then G else 0) = fun _ => 0 := by
      funext x; exact if_neg fun hx => h ⟨x, hx⟩
    rw [e, tsum_zero]
    exact ⟨summable_zero, hG⟩

/-- A finite sum of such families. -/
theorem few_terms {P ι : Type*} (s : Finset ι) {p : ι → P → Prop} [∀ i, DecidablePred (p i)]
    (hp : ∀ i x x', p i x → p i x' → x = x') {G : ℝ} (hG : 0 ≤ G) :
    Summable (fun x => ∑ i ∈ s, if p i x then G else 0) ∧
      ∑' x, ∑ i ∈ s, (if p i x then G else 0) ≤ s.card * G := by
  refine ⟨summable_sum fun i _ => (one_term (hp i) hG).1, ?_⟩
  rw [Summable.tsum_finsetSum fun i _ => (one_term (hp i) hG).1, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => (one_term (hp i) hG).2

/-- A term `q x` chosen among finitely many kinds `κ x`, at most one term of each kind for each `i`. -/
theorem few_terms_kinds {P ι D : Type*} [Fintype D] [DecidableEq D] (s : Finset ι) (κ : P → D) {p : ι → P → Prop}
    [∀ i, DecidablePred (p i)] (hp : ∀ i x x', κ x = κ x' → p i x → p i x' → x = x') {G : ℝ} (hG : 0 ≤ G) :
    Summable (fun x => ∑ i ∈ s, if p i x then G else 0) ∧
      ∑' x, ∑ i ∈ s, (if p i x then G else 0) ≤ ∑ _d : D, s.card * G := by
  have hf := fun d : D => few_terms (P := P) s (p := fun i x => κ x = d ∧ p i x)
    (fun i x x' h h' => hp i x x' (h.1.trans h'.1.symm) h.2 h'.2) hG
  have e : (fun x => ∑ i ∈ s, if p i x then G else 0) =
      fun x => ∑ d : D, ∑ i ∈ s, if κ x = d ∧ p i x then G else 0 := by
    funext x
    rw [Finset.sum_eq_single (κ x)]
    · simp
    · intro d _ hd
      exact Finset.sum_eq_zero fun i _ => if_neg fun h => hd h.1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]
  refine ⟨summable_sum fun d _ => (hf d).1, ?_⟩
  rw [Summable.tsum_finsetSum fun d _ => (hf d).1]
  exact Finset.sum_le_sum fun d _ => (hf d).2

/-- Comparison. -/
theorem summable_le {P : Type*} {f g : P → ℝ} {M : ℝ} (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x)
    (hg : Summable g ∧ ∑' x, g x ≤ M) : Summable f ∧ ∑' x, f x ≤ M := by
  have hs := Summable.of_nonneg_of_le h0 h hg.1
  exact ⟨hs, (hs.tsum_le_tsum h hg.1).trans hg.2⟩

/-- Sums over pairs, the first variable first. -/
theorem summable_pairs {P Q : Type*} {f : P × Q → ℝ} (h0 : ∀ t, 0 ≤ f t) {H : Q → ℝ} (hH : Summable H)
    (h : ∀ q, Summable (fun x => f (x, q)) ∧ ∑' x, f (x, q) ≤ H q) :
    Summable f ∧ ∑' t, f t ≤ ∑' q, H q := by
  have h1 : Summable fun t : Q × P => f (t.2, t.1) := by
    refine (summable_prod_of_nonneg fun t => h0 _).2 ⟨fun q => (h q).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun q => tsum_nonneg fun x => h0 _) (fun q => (h q).2) hH
  have h2 : Summable f := (Equiv.prodComm P Q).symm.summable_iff.1 h1
  refine ⟨h2, ?_⟩
  rw [← (Equiv.prodComm P Q).symm.tsum_eq]
  have h3 := h1.tsum_prod' fun q => (h q).1
  refine (le_of_eq h3).trans ?_
  exact Summable.tsum_le_tsum (fun q => (h q).2) h1.prod hH

/-- Sums over a disjoint union. -/
theorem summable_union {P Q : Type*} {f : P ⊕ Q → ℝ} {M M' : ℝ}
    (h1 : Summable (fun x => f (.inl x)) ∧ ∑' x, f (.inl x) ≤ M)
    (h2 : Summable (fun x => f (.inr x)) ∧ ∑' x, f (.inr x) ≤ M') :
    Summable f ∧ ∑' t, f t ≤ M + M' := by
  have h := HasSum.sum (f := f) h1.1.hasSum h2.1.hasSum
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  exact add_le_add h1.2 h2.2

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivative in the first variable. -/
def dx (g : E × Y → E) (z : E × Y) : E →L[ℝ] E := (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ E Y)

/-- The data of the contraction. -/
structure FixData (g : E × Y → E) (ρ M₁ M₂ G : ℝ) (Γ : E →L[ℝ] E) : Prop where
  ρ_pos : 0 < ρ
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Metric.ball 0 ρ)
  d1 : ∀ z ∈ Metric.ball (0 : E × Y) ρ, ‖iteratedFDeriv ℝ 1 g z‖ ≤ M₁
  d2 : ∀ z ∈ Metric.ball (0 : E × Y) ρ, ‖iteratedFDeriv ℝ 2 g z‖ ≤ M₂
  zero : g 0 = 0
  G_nonneg : 0 ≤ G
  norm_Γ : ‖Γ‖ ≤ G
  left : Γ.comp (dx g 0) = ContinuousLinearMap.id ℝ E
  right : (dx g 0).comp Γ = ContinuousLinearMap.id ℝ E

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.FixData

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}

theorem contDiffAt (h : FixData g ρ M₁ M₂ G Γ) {z : E × Y} (hz : z ∈ Metric.ball 0 ρ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z :=
  h.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hz)

theorem M₂_nonneg (h : FixData g ρ M₁ M₂ G Γ) : 0 ≤ M₂ :=
  (norm_nonneg _).trans (h.d2 0 (Metric.mem_ball_self h.ρ_pos))

theorem M₁_nonneg (h : FixData g ρ M₁ M₂ G Γ) : 0 ≤ M₁ :=
  (norm_nonneg _).trans (h.d1 0 (Metric.mem_ball_self h.ρ_pos))

theorem norm_fderiv_le (h : FixData g ρ M₁ M₂ G Γ) {z : E × Y} (hz : z ∈ Metric.ball 0 ρ) :
    ‖fderiv ℝ g z‖ ≤ M₁ := by
  rw [← norm_iteratedFDeriv_one]; exact h.d1 z hz

/-- `∂_x g` along `x ↦ (x, y)`. -/
theorem hasFDerivAt_left (h : FixData g ρ M₁ M₂ G Γ) {x : E} {y : Y}
    (hz : (x, y) ∈ Metric.ball (0 : E × Y) ρ) :
    HasFDerivAt (fun x => g (x, y)) (dx g (x, y)) x :=
  ((h.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)

/-- The constraints on the radii. -/
structure Radii (h : FixData g ρ M₁ M₂ G Γ) (r ρB : ℝ) : Prop where
  r_pos : 0 < r
  ρB_pos : 0 < ρB
  lt : 2 * r + ρB < ρ
  contr : G * (M₂ * (2 * r + ρB)) ≤ 1 / 2
  small : G * (M₁ * ρB) ≤ r / 4

end YMFlow.Lib.Critical.FixData

namespace YMFlow.Lib.Critical.FixData.Radii

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}
variable {h : FixData g ρ M₁ M₂ G Γ} {r ρB : ℝ}

theorem norm_g0 (hr : Radii h r ρB) {y : Y} (hy : ‖y‖ < ρB) : ‖g (0, y)‖ ≤ M₁ * ‖y‖ := by
  have hin : ∀ w ∈ Metric.closedBall (0 : Y) ‖y‖, ((0 : E), w) ∈ Metric.ball (0 : E × Y) ρ :=
    fun w hw => by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero]
      have : ‖w‖ ≤ ‖y‖ := by simpa using hw
      exact lt_of_le_of_lt (max_le (norm_nonneg y) this) (by linarith [hr.r_pos, hr.lt])
  have hd : ∀ w ∈ Metric.closedBall (0 : Y) ‖y‖, HasFDerivAt (fun w => g (0, w))
      ((fderiv ℝ g (0, w)).comp (ContinuousLinearMap.inr ℝ E Y)) w := fun w hw =>
    ((h.contDiffAt (hin w hw)).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : E) w)
  have := (convex_closedBall (0 : Y) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (C := M₁) (x := 0) (y := y) (f := fun w => g (0, w)) (fun w hw => (hd w hw).differentiableAt) (fun w hw => by
      rw [(hd w hw).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (h.norm_fderiv_le (hin w hw)) (ContinuousLinearMap.norm_inr_le_one ℝ E Y)
        (norm_nonneg _) h.M₁_nonneg).trans (by rw [mul_one]))
    (Metric.mem_closedBall_self (norm_nonneg y)) (by simp)
  have h00 : g ((0 : E), (0 : Y)) = 0 := h.zero
  simpa [h00] using this

end YMFlow.Lib.Critical.FixData.Radii

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
universe u v
variable {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial sums of a bound sequence. -/
def psum (Mk : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 2), Mk j

theorem le_psum {Mk : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Mk k) {j k : ℕ} (hj : j ≤ k + 1) : Mk j ≤ psum Mk k :=
  Finset.single_le_sum (f := Mk) (fun i _ => h0 i) (Finset.mem_range.2 (by omega))

theorem psum_nonneg {Mk : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Mk k) (k : ℕ) : 0 ≤ psum Mk k :=
  Finset.sum_nonneg fun i _ => h0 i

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.FixData.Radii

open scoped Topology NNReal
open Filter
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {g : E × Y → E} {ρ M₁ M₂ G : ℝ} {Γ : E →L[ℝ] E}
variable {h : FixData g ρ M₁ M₂ G Γ} {r ρB : ℝ}

open Classical in
/-- The zero as a function of the parameter. -/
def sol (_hr : Radii h r ρB) (y : Y) : E :=
  if hy : ∃ x : E, ‖x‖ ≤ r / 2 ∧ g (x, y) = 0 then hy.choose else 0

end YMFlow.Lib.Critical.FixData.Radii

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bounded fields with values in `V`. -/
abbrev FE (𝔏 V : Type) [NormedAddCommGroup V] : Type := lp (fun _ : 𝔏 => V) ∞

/-- The pairs `(x, y)` of a bounded field and a parameter. -/
abbrev FZ (𝔏 Y V : Type) [NormedAddCommGroup V] : Type := FE 𝔏 V × Y

/-- The index set of the orthonormal basis of `V`. -/
abbrev BIdx (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Type := Fin (Module.finrank ℝ V)

/-- The orthonormal basis of `V` (for `V = 𝔰𝔲(N)` it is `lieBasis N`). -/
abbrev bas (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    OrthonormalBasis (BIdx V) ℝ V := stdOrthonormalBasis ℝ V

variable (Y) in
/-- The direction `X` at the fine link `e`, as a pair `(X 1_e, 0)`. -/
def ιe (e : 𝔏) : V →L[ℝ] FZ 𝔏 Y V :=
  (ContinuousLinearMap.inl ℝ _ _).comp (lp.singleContinuousLinearMap ℝ (fun _ : 𝔏 => V) ∞ e)

theorem ιe_apply (e : 𝔏) (X : V) : ιe Y e X = (lp.single ∞ e X, (0 : Y)) := rfl

theorem top_succ_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]

/-- The `k`-th derivative of `y ↦ Df(y)v` is the `(k+1)`-th derivative of `f` with `v` in the last slot. -/
theorem iteratedFDeriv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s)
    {z : E} (hz : z ∈ s) (v : E) (k : ℕ) (m : Fin k → E) :
    iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) z m =
      iteratedFDeriv ℝ (k + 1) f z (Fin.snoc m v) := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last,
    ← iteratedFDerivWithin_of_isOpen k hs hz, ← iteratedFDerivWithin_of_isOpen k hs hz,
    iteratedFDerivWithin_clm_apply_const_apply hs.uniqueDiffOn (hf.fderiv_of_isOpen hs top_succ_le)
      (by exact_mod_cast le_top) hz]

theorem norm_iteratedFDeriv_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s)
    {z : E} (hz : z ∈ s) (v : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f z‖ * ‖v‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDeriv_fderiv_apply hs hf hz v k m]
  refine ((iteratedFDeriv ℝ (k + 1) f z).le_opNorm _).trans (le_of_eq ?_)
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- A family of local terms. -/
structure LocalFam (𝔏 Y V : Type) [NormedAddCommGroup V] where
  /-- The index set of the terms. -/
  J : Type
  /-- The fine links on which a term depends. -/
  S : J → Finset 𝔏
  /-- The terms. -/
  τ : J → FZ 𝔏 Y V → ℝ
  /-- The bounds of the derivatives. -/
  b : J → ℕ → ℝ

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)

/-- The bound of the term `t` at the link `e`: `b_t(k)` if `e ∈ S_t`, else `0`. -/
def bAt (e : 𝔏) (k : ℕ) (t : T.J) : ℝ := if e ∈ T.S t then T.b t k else 0

/-- The assumptions on a family of local terms on the ball of radius `ρ`. -/
structure Good (ρ : ℝ) : Prop where
  smooth : ∀ t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (T.τ t) (Metric.ball 0 ρ)
  bound : ∀ t, ∀ z ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ, ∀ k, ‖iteratedFDeriv ℝ k (T.τ t) z‖ ≤ T.b t k
  b_nonneg : ∀ t k, 0 ≤ T.b t k
  loc : ∀ t (z z' : FZ 𝔏 Y V), z.2 = z'.2 → (∀ e ∈ T.S t, z.1 e = z'.1 e) → T.τ t z = T.τ t z'
  summ : ∀ k e, Summable (T.bAt e k)
  sbound : ∀ k, ∃ M, 0 ≤ M ∧ ∀ e, ∑' t, T.bAt e k t ≤ M

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}

theorem bAt_nonneg {ρ : ℝ} (hT : T.Good ρ) (e : 𝔏) (k : ℕ) (t : T.J) : 0 ≤ T.bAt e k t := by
  unfold bAt; split_ifs
  · exact hT.b_nonneg t k
  · exact le_rfl

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}

/-- A direction off `S_t` does not change the term. -/
theorem add_off {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {v : FZ 𝔏 Y V} (hv2 : v.2 = 0)
    (hv1 : ∀ e ∈ T.S t, v.1 e = 0) (z : FZ 𝔏 Y V) : T.τ t (z + v) = T.τ t z :=
  hT.loc t _ _ (by rw [Prod.snd_add, hv2, add_zero]) fun e he => by
    rw [Prod.fst_add, lp.coeFn_add, Pi.add_apply, hv1 e he, add_zero]

theorem fderiv_add_off {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {v : FZ 𝔏 Y V} (hv2 : v.2 = 0)
    (hv1 : ∀ e ∈ T.S t, v.1 e = 0) (z : FZ 𝔏 Y V) :
    fderiv ℝ (T.τ t) (z + v) = fderiv ℝ (T.τ t) z := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact hT.add_off t hv2 hv1 x

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}

theorem off_of_not_mem {t : T.J} {e : 𝔏} (he : e ∉ T.S t) (X : V) :
    ∀ e' ∈ T.S t, (ιe Y e X).1 e' = 0 := fun e' he' => by
  rw [ιe_apply]
  exact lp.single_apply_ne (E := fun _ : 𝔏 => V) ∞ e X (fun h => he (h ▸ he'))

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}

/-- The derivative of a term vanishes in the directions off `S_t`. -/
theorem fderiv_off {ρ : ℝ} (hT : T.Good ρ) (t : T.J) {v : FZ 𝔏 Y V} (hv2 : v.2 = 0)
    (hv1 : ∀ e ∈ T.S t, v.1 e = 0) (z : FZ 𝔏 Y V)
    (hd : DifferentiableAt ℝ (T.τ t) z) : fderiv ℝ (T.τ t) z v = 0 := by
  have hl : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h1 : HasDerivAt (fun s : ℝ => T.τ t (z + s • v)) (fderiv ℝ (T.τ t) z v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : (fun s : ℝ => T.τ t (z + s • v)) = fun _ => T.τ t z := by
    funext s
    refine hT.add_off t ?_ ?_ z
    · rw [Prod.smul_snd, hv2, smul_zero]
    · intro e he
      rw [Prod.smul_fst, lp.coeFn_smul, Pi.smul_apply, hv1 e he, smul_zero]
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) _)

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}
variable [FiniteDimensional ℝ V]

/-- Coordinates to vectors: `c ↦ Σ_α c_α u_α`. -/
def fromCoord : (BIdx V → ℝ) →L[ℝ] V :=
  ∑ α : BIdx V, (ContinuousLinearMap.proj α).smulRight (bas V α)

theorem fromCoord_apply (c : BIdx V → ℝ) : fromCoord c = ∑ α, c α • bas V α := by
  simp [fromCoord]

theorem norm_fromCoord_le : ‖(fromCoord : (BIdx V → ℝ) →L[ℝ] V)‖ ≤ Module.finrank ℝ V := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => ?_
  rw [fromCoord_apply]
  calc ‖∑ α, c α • bas V α‖ ≤ ∑ α : BIdx V, ‖c α • bas V α‖ := norm_sum_le _ _
    _ ≤ ∑ _α : BIdx V, ‖c‖ := Finset.sum_le_sum fun α _ => by
        rw [norm_smul, (bas V).orthonormal.1 α, mul_one]
        exact norm_le_pi_norm c α
    _ = Module.finrank ℝ V * ‖c‖ := by simp

theorem inner_fromCoord (c : BIdx V → ℝ) (X : V) :
    inner ℝ (fromCoord c) X = ∑ α, c α * inner ℝ (bas V α) X := by
  rw [fromCoord_apply, sum_inner]
  exact Finset.sum_congr rfl fun α _ => real_inner_smul_left _ _ _

theorem sum_basis (X : V) : ∑ α, inner ℝ (bas V α) X • bas V α = X := (bas V).sum_repr' X

/-- The term `t` of the gradient at the link `e`: `Σ_α Dτ_t(z)(u_α at e) u_α`. -/
def gterm (e : 𝔏) (t : T.J) (z : FZ 𝔏 Y V) : V :=
  fromCoord fun α => fderiv ℝ (T.τ t) z (ιe Y e (bas V α))

theorem inner_gterm (e : 𝔏) (t : T.J) (z : FZ 𝔏 Y V) (X : V) :
    inner ℝ (T.gterm e t z) X = fderiv ℝ (T.τ t) z (ιe Y e X) := by
  rw [gterm, inner_fromCoord]
  conv_rhs => rw [← sum_basis X]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}
variable [FiniteDimensional ℝ V]
variable (T)

/-- The gradient at the link `e`: `Σ_t Σ_α Dτ_t(z)(u_α at e) u_α`. -/
def gradAt (e : 𝔏) (z : FZ 𝔏 Y V) : V := ∑' t, T.gterm e t z

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}
variable [FiniteDimensional ℝ V]
variable (T)
variable {T}

theorem gterm_smooth {ρ : ℝ} (hT : T.Good ρ) (e : 𝔏) (t : T.J) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (T.gterm e t) (Metric.ball 0 ρ) := by
  refine fromCoord.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun α => ?_)
  exact ((hT.smooth t).fderiv_of_isOpen Metric.isOpen_ball top_succ_le).clm_apply contDiffOn_const

end YMFlow.Lib.Critical.LocalFam.Good

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : LocalFam 𝔏 Y V)
variable {T}
variable [FiniteDimensional ℝ V]
variable (T)
variable {T}

/-- The bound of the derivatives of the gradient at one link, uniform in the link. -/
def gradBound {ρ : ℝ} (hT : T.Good ρ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 2), Module.finrank ℝ V * (hT.sbound (j + 1)).choose

omit [FiniteDimensional ℝ V] in
theorem gradBound_nonneg {ρ : ℝ} (hT : T.Good ρ) (k : ℕ) : 0 ≤ gradBound hT k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hT.sbound (j + 1)).choose_spec.1

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝔏 : Type}
  {ι : Type} [Fintype ι]

/-- The scalar matrix of a kernel in an orthonormal basis (transposed: `⟨a(e',e) u_α, u_{α'}⟩`). -/
def kmat (u : OrthonormalBasis ι ℝ V) (a : 𝔏 → 𝔏 → V →L[ℝ] V) (p p' : 𝔏 × ι) : ℝ :=
  inner ℝ (a p'.1 p.1 (u p.2)) (u p'.2)

theorem abs_kmat_le (u : OrthonormalBasis ι ℝ V) (a : 𝔏 → 𝔏 → V →L[ℝ] V) (p p' : 𝔏 × ι) :
    |kmat u a p p'| ≤ ‖a p'.1 p.1‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [u.orthonormal.1, mul_one]
  refine ((a p'.1 p.1).le_opNorm _).trans ?_
  rw [u.orthonormal.1, mul_one]

/-- Parseval in the middle index. -/
theorem sum_kmat_mul (u : OrthonormalBasis ι ℝ V) (a b : 𝔏 → 𝔏 → V →L[ℝ] V) (p : 𝔏 × ι) (e' : 𝔏)
    (p'' : 𝔏 × ι) :
    ∑ α', kmat u a p (e', α') * kmat u b (e', α') p'' =
      inner ℝ (b p''.1 e' (a e' p.1 (u p.2))) (u p''.2) := by
  unfold kmat
  have h := congr_arg (fun x => inner ℝ (b p''.1 e' x) (u p''.2)) (u.sum_repr' (a e' p.1 (u p.2)))
  simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real] at h
  rw [← h]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [real_inner_comm (u α')]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝔏 : Type}
  {ι : Type} [Fintype ι]
variable [CompleteSpace V]

/-- **Products of scalar matrices**: `Σ_{p'} m_a(p,p') m_b(p',p'') = ⟨Σ_{e'} b(e'',e') a(e',e) u_α, u_{α''}⟩`,
absolutely convergent. -/
theorem kmat_mul (u : OrthonormalBasis ι ℝ V) (a b : 𝔏 → 𝔏 → V →L[ℝ] V) (p p'' : 𝔏 × ι)
    (hs : Summable fun e' => ‖b p''.1 e'‖ * ‖a e' p.1‖) :
    Summable (fun p' => kmat u a p p' * kmat u b p' p'') ∧
      ∑' p', kmat u a p p' * kmat u b p' p'' =
        inner ℝ (∑' e', b p''.1 e' (a e' p.1 (u p.2))) (u p''.2) := by
  have hb : ∀ p', |kmat u a p p' * kmat u b p' p''| ≤ ‖b p''.1 p'.1‖ * ‖a p'.1 p.1‖ := fun p' => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (abs_kmat_le u b p' p'') (abs_kmat_le u a p p') (abs_nonneg _) (norm_nonneg _)
  have hg : Summable fun p' : 𝔏 × ι => ‖b p''.1 p'.1‖ * ‖a p'.1 p.1‖ := by
    refine (summable_prod_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).2
      ⟨fun _ => Summable.of_finite, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hs.mul_left _
  have hS : Summable fun p' => kmat u a p p' * kmat u b p' p'' :=
    Summable.of_norm_bounded hg fun p' => by rw [Real.norm_eq_abs]; exact hb p'
  have hv : Summable fun e' => b p''.1 e' (a e' p.1 (u p.2)) := by
    refine Summable.of_norm_bounded hs fun e' => ?_
    refine ((b p''.1 e').le_opNorm _).trans ?_
    gcongr
    refine ((a e' p.1).le_opNorm _).trans ?_
    rw [u.orthonormal.1, mul_one]
  refine ⟨hS, ?_⟩
  rw [hS.tsum_prod]
  simp only [tsum_fintype]
  simp_rw [sum_kmat_mul]
  have := (innerSL ℝ (u p''.2)).map_tsum hv
  simp only [innerSL_apply_apply] at this
  rw [real_inner_comm, this]
  exact tsum_congr fun e' => real_inner_comm _ _

/-- The matrix entries of a kernel identity. -/
theorem kmat_mul_id [DecidableEq 𝔏] [DecidableEq ι] (u : OrthonormalBasis ι ℝ V) (a b : 𝔏 → 𝔏 → V →L[ℝ] V)
    (hs : ∀ e e'', Summable fun e' => ‖b e'' e'‖ * ‖a e' e‖)
    (hid : ∀ e'' e X, ∑' e', b e'' e' (a e' e X) = if e'' = e then X else 0) (p p'' : 𝔏 × ι) :
    Summable (fun p' => kmat u a p p' * kmat u b p' p'') ∧
      ∑' p', kmat u a p p' * kmat u b p' p'' = if p = p'' then 1 else 0 := by
  obtain ⟨h1, h2⟩ := kmat_mul u a b p p'' (hs p.1 p''.1)
  refine ⟨h1, ?_⟩
  rw [h2, hid]
  obtain ⟨e, α⟩ := p
  obtain ⟨e'', α''⟩ := p''
  by_cases he : e'' = e
  · subst he
    rw [if_pos rfl, orthonormal_iff_ite.1 u.orthonormal]
    by_cases hα : α = α'' <;> simp [hα]
  · rw [if_neg he, inner_zero_left, if_neg fun h => he (congr_arg Prod.fst h).symm]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {T : LocalFam 𝔏 Y V}

/-- The sum of the differences along a map `c`. -/
def sliceDiff (T : LocalFam 𝔏 Y V) (c : P → FZ 𝔏 Y V) (s : P) : ℝ :=
  ∑' t, (T.τ t (c s) - T.τ t (c 0))

/-- The assumptions on a slice: smooth on the ball `‖s‖ < r` with values in the ball of radius `ρ`, derivatives
bounded by `D^i`, the parameter fixed and only the links of `F` moved. -/
structure SliceOK (ρ : ℝ) (c : P → FZ 𝔏 Y V) (F : Finset 𝔏) (r D : ℝ) : Prop where
  r_pos : 0 < r
  smooth : ∀ s ∈ Metric.ball (0 : P) r, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c s
  maps : ∀ s ∈ Metric.ball (0 : P) r, c s ∈ Metric.ball (0 : FZ 𝔏 Y V) ρ
  deriv : ∀ s ∈ Metric.ball (0 : P) r, ∀ i, 1 ≤ i → ‖iteratedFDeriv ℝ i c s‖ ≤ D ^ i
  snd : ∀ s, (c s).2 = (c 0).2
  off : ∀ s, ∀ e ∉ F, (c s).1 e = (c 0).1 e

/-- The bound of the derivatives of the term `t` along a slice, for a link `e`. -/
def sliceU (T : LocalFam 𝔏 Y V) (D : ℝ) (e : 𝔏) (k : ℕ) (t : T.J) : ℝ :=
  k.factorial * (∑ i ∈ Finset.range (k + 1), T.bAt e i t) * D ^ k + 2 * T.bAt e 0 t

theorem sliceU_nonneg {ρ : ℝ} (hT : T.Good ρ) {D : ℝ} (hD : 0 ≤ D) (e : 𝔏) (k : ℕ) (t : T.J) :
    0 ≤ T.sliceU D e k t :=
  add_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => bAt_nonneg hT e i t)) (pow_nonneg hD k))
    (mul_nonneg zero_le_two (bAt_nonneg hT e 0 t))

theorem summable_sliceU {ρ : ℝ} (hT : T.Good ρ) (D : ℝ) (e : 𝔏) (k : ℕ) :
    Summable (T.sliceU D e k) := by
  unfold sliceU
  exact (((summable_sum fun i _ => hT.summ i e).mul_left _).mul_right _).add
    ((hT.summ 0 e).mul_left _)

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam.SliceOK

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {T : LocalFam 𝔏 Y V}

/-- A term which does not see the links of `F` is constant along the slice. -/
theorem term_const {ρ : ℝ} (hT : T.Good ρ) {c : P → FZ 𝔏 Y V} {F : Finset 𝔏} {r D : ℝ}
    (hc : SliceOK ρ c F r D) {t : T.J} (ht : ∀ e ∈ F, e ∉ T.S t) (s : P) :
    T.τ t (c s) = T.τ t (c 0) :=
  hT.loc t _ _ (hc.snd s) fun e he => hc.off s e fun heF => ht e heF he

end YMFlow.Lib.Critical.LocalFam.SliceOK

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {T : LocalFam 𝔏 Y V}

/-- A direction which moves only the links of `F` is the sum of its components there. -/
theorem eq_sum_ιe {w : FZ 𝔏 Y V} (hw2 : w.2 = 0) {F : Finset 𝔏} (hwF : ∀ e ∉ F, w.1 e = 0) :
    w = ∑ e ∈ F, ιe Y e (w.1 e) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    ext e'
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [ιe_apply]
    by_cases he' : e' ∈ F
    · rw [Finset.sum_eq_single e' (fun e _ hne => ?_) (fun h => absurd he' h)]
      · rw [lp.single_apply_self]
      · exact lp.single_apply_ne (E := fun _ : 𝔏 => V) ∞ e _ (Ne.symm hne)
    · rw [hwF e' he', Finset.sum_eq_zero fun e he => ?_]
      exact lp.single_apply_ne (E := fun _ : 𝔏 => V) ∞ e _ fun h => he' (h ▸ he)
  · rw [Prod.snd_sum, hw2]
    simp [ιe_apply]

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {E Y P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `∂_x g` is smooth where `g` is. -/
theorem contDiffOn_dx {g : E × Y → E} {ρ : ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Metric.ball 0 ρ)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dx g) (Metric.ball 0 ρ) := by
  have h1 := hg.fderiv_of_isOpen (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) Metric.isOpen_ball
    (by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add])
  exact h1.clm_comp contDiffOn_const

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ V]
  {T : LocalFam 𝔏 Y V}

/-- The bound of the derivatives of the gradient at one link. -/
def gbd (n : ℕ) (Mb : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 2), (n : ℝ) * Mb (j + 1)

theorem gbd_nonneg {n : ℕ} {Mb : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Mb k) (k : ℕ) : 0 ≤ gbd n Mb k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (h0 (j + 1))

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}

/-- The facts of Statement 2.8 which are used here. -/
structure SUFacts (N : ℕ) (c₁ : ℝ) : Prop where
  mul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W
  inv : ∀ V : SU N, absSU V⁻¹ = absSU V
  exp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖
  log : LogRadius N c₁

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.SUFacts

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}
variable {c₁ : ℝ}

theorem c₁_pos (h : SUFacts N c₁) : 0 < c₁ := h.log.1

theorem exp_log (h : SUFacts N c₁) {V : SU N} (hV : absSU V < c₁) : expSU (logSU V) = V :=
  (h.log.2.2.1 V hV).2.1

theorem norm_log_le (h : SUFacts N c₁) {V : SU N} (hV : absSU V < c₁) : ‖logSU V‖ ≤ 2 * absSU V := by
  refine (h.log.2.2.1 V hV).2.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  linarith [Real.pi_le_four]

theorem log_exp (h : SUFacts N c₁) {A : Lie N} (hA : ‖A‖ < c₁) : logSU (expSU A) = A :=
  h.log.2.2.2.1 A hA

end YMFlow.Lib.Critical.SUFacts

namespace YMFlow.Lib.Critical

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}

/-- `exp(A)exp(a)exp(-a₀)exp(-A₀)`. -/
def lamSU (p₀ p : Lie N × Lie N) : SU N :=
  expSU p.1 * expSU p.2 * (expSU (-p₀.2) * expSU (-p₀.1))

/-- Bounds of the jets of a smooth function on a compact set of a finite dimensional space. -/
theorem jet_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {S : Set E} (hS : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ k, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ K k := by
  have h : ∀ k : ℕ, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C := fun k =>
    hS.exists_bound_of_continuousOn fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose C hC using h
  exact ⟨fun k => |C k|, fun k => abs_nonneg _, fun k x hx => (hC k x hx).trans (le_abs_self _)⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.SUFacts

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}
variable {c₁ : ℝ}

theorem absSU_lamSU_le (h : SUFacts N c₁) (p₀ p : Lie N × Lie N) :
    absSU (lamSU p₀ p) ≤ 2 * ‖p‖ + 2 * ‖p₀‖ := by
  have e := fun A : Lie N => h.exp A
  have h1 := h.mul (expSU p.1 * expSU p.2) (expSU (-p₀.2) * expSU (-p₀.1))
  have h2 := h.mul (expSU p.1) (expSU p.2)
  have h3 := h.mul (expSU (-p₀.2)) (expSU (-p₀.1))
  have e1 := (e p.1).trans (norm_fst_le p)
  have e2 := (e p.2).trans (norm_snd_le p)
  have e3 := e (-p₀.2)
  have e4 := e (-p₀.1)
  rw [norm_neg] at e3 e4
  have e3' := e3.trans (norm_snd_le p₀)
  have e4' := e4.trans (norm_fst_le p₀)
  unfold lamSU
  linarith

theorem absSU_lamSU_lt (h : SUFacts N c₁) {p₀ p : Lie N × Lie N} (h0 : ‖p₀‖ < c₁ / 4)
    (hp : ‖p‖ < c₁ / 4) : absSU (lamSU p₀ p) < c₁ :=
  (h.absSU_lamSU_le p₀ p).trans_lt (by linarith)

end YMFlow.Lib.Critical.SUFacts

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter

/-- A function invariant under the translations by multiples of `v` has derivative `0` in the direction `v`. -/
theorem fderiv_apply_eq_zero_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z v : E} (hd : DifferentiableAt ℝ f z) (h : ∀ s : ℝ, f (z + s • v) = f z) :
    fderiv ℝ f z v = 0 := by
  have hl : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h1 : HasDerivAt (fun s : ℝ => f (z + s • v)) (fderiv ℝ f z v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : (fun s : ℝ => f (z + s • v)) = fun _ => f z := funext h
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) _)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.LocalFam

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

/-- The second derivative of the term `t` at `z` in the directions `v`, `w`. -/
def D2 (T : LocalFam 𝔏 Y V) (t : T.J) (z v w : FZ 𝔏 Y V) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (T.τ t) y w) z v

end YMFlow.Lib.Critical.LocalFam

namespace YMFlow.Lib.Critical.LocalFam.Good

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔏 : Type} [DecidableEq 𝔏] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : LocalFam 𝔏 Y V}

theorem dτ_smooth {ρ : ℝ} (hT : T.Good ρ) (t : T.J) (w : FZ 𝔏 Y V) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ (T.τ t) y w) (Metric.ball 0 ρ) :=
  ((hT.smooth t).fderiv_of_isOpen Metric.isOpen_ball top_succ_le).clm_apply contDiffOn_const

end YMFlow.Lib.Critical.LocalFam.Good
