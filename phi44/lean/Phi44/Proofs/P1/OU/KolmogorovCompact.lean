module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
import Phi44.Proofs.P1.OU.KolmogorovChain
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A compact set of paths with a prescribed modulus of continuity

Step 1 of Theorem D (paper line 4945, Kolmogorov's criterion): the set of paths in
`C([0,∞), E)` starting in the ball of radius `A` and whose increments over times at distance at most
`2⁻ᵐ` inside `[0,T]` are at most `19 (9/10)ᵐ` for `m ≥ N T` is compact in the compact-open topology
(Arzelà–Ascoli).
-/

open Filter Topology Set
open scoped NNReal

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E]

/-- The modulus condition of a function `f : ℝ≥0 → E`. -/
@[expose] public def OUModulus (N : ℕ → ℕ) (f : ℝ≥0 → E) : Prop :=
  ∀ T : ℕ, ∀ m ≥ N T, ∀ s t : ℝ≥0, s ≤ t → t ≤ T → t ≤ s + (1 / 2) ^ m →
    dist (f s) (f t) ≤ 19 * (9 / 10 : ℝ) ^ m

/-- Paths starting in the ball of radius `A` with the modulus condition. -/
@[expose] public def OUModSet (A : ℝ) (N : ℕ → ℕ) : Set C(ℝ≥0, E) :=
  {p | ‖p 0‖ ≤ A ∧ OUModulus N (p : ℝ≥0 → E)}

private theorem ou_close {N : ℕ → ℕ} (t₀ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ f : ℝ≥0 → E, OUModulus N f → ∀ x : ℝ≥0, dist x t₀ < δ →
      dist (f t₀) (f x) < ε := by
  set T : ℕ := ⌈t₀⌉₊ + 1 with hT
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 19 by positivity)
    (show (9 / 10 : ℝ) < 1 by norm_num)
  set m := max n (N T) with hm
  have hm1 : N T ≤ m := le_max_right _ _
  have hlt : 19 * (9 / 10 : ℝ) ^ m < ε := by
    have : (9 / 10 : ℝ) ^ m ≤ (9 / 10) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_max_left _ _)
    linarith [div_mul_cancel₀ ε (show (19 : ℝ) ≠ 0 by norm_num)]
  have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨(1 / 2) ^ m, by positivity, fun f hf x hx => ?_⟩
  have ht₀ : t₀ ≤ T := by
    have := Nat.le_ceil t₀
    exact this.trans (by simp [hT])
  simp only [NNReal.dist_eq] at hx
  rcases le_total x t₀ with hxt | hxt
  · have := hf T m hm1 x t₀ hxt ht₀ (by
      rw [← NNReal.coe_le_coe]
      push_cast
      have := (abs_lt.mp hx).1
      linarith [(abs_lt.mp hx).2])
    rw [dist_comm]
    exact lt_of_le_of_lt this hlt
  · have hxT : x ≤ T := by
      rw [← NNReal.coe_le_coe]
      push_cast [hT]
      have := (abs_lt.mp hx).2
      have h2 : (t₀ : ℝ) ≤ ⌈t₀⌉₊ := Nat.le_ceil _
      linarith
    have := hf T m hm1 t₀ x hxt hxT (by
      rw [← NNReal.coe_le_coe]
      push_cast
      have := (abs_lt.mp hx).1
      linarith [(abs_lt.mp hx).2])
    exact lt_of_le_of_lt this hlt

private theorem ou_continuous {N : ℕ → ℕ} {f : ℝ≥0 → E} (hf : OUModulus N f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := ou_close (E := E) (N := N) t₀ hε
  exact ⟨δ, hδ, fun x hx => by rw [dist_comm]; exact h f hf x hx⟩

private theorem ou_bound {N : ℕ → ℕ} {f : ℝ≥0 → E} (hf : OUModulus N f) (T : ℕ) :
    ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ T → t ≤ k * (1 / 2) ^ N T →
      dist (f t) (f 0) ≤ k * (19 * (9 / 10 : ℝ) ^ N T) := by
  intro k
  induction k with
  | zero =>
    intro t _ ht
    have : t = 0 := by simpa using ht
    simp [this]
  | succ k ih =>
    intro t htT ht
    set h : ℝ≥0 := (1 / 2) ^ N T with hh
    have hs : t - h ≤ k * h := by
      rw [tsub_le_iff_right]; push_cast at ht; rwa [add_mul, one_mul] at ht
    have h1 := ih (t - h) (tsub_le_self.trans htT) hs
    have h2 := hf T (N T) le_rfl (t - h) t tsub_le_self htT (le_tsub_add)
    calc dist (f t) (f 0) ≤ dist (f t) (f (t - h)) + dist (f (t - h)) (f 0) := dist_triangle _ _ _
      _ ≤ 19 * (9 / 10 : ℝ) ^ N T + k * (19 * (9 / 10 : ℝ) ^ N T) := by
        rw [dist_comm (f t)]; exact add_le_add h2 h1
      _ = ((k + 1 : ℕ) : ℝ) * (19 * (9 / 10 : ℝ) ^ N T) := by push_cast; ring

/-- The set of paths with a prescribed modulus of continuity is compact in `C(ℝ≥0, E)`. -/
public theorem isCompact_ouModSet [ProperSpace E] (A : ℝ) (N : ℕ → ℕ) :
    IsCompact (OUModSet (E := E) A N) := by
  let F : Set (ℝ≥0 → E) := {f | ‖f 0‖ ≤ A ∧ OUModulus N f}
  have himg : (ContinuousMap.toFun '' OUModSet (E := E) A N) = F := by
    ext f
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hf
      exact ⟨⟨f, ou_continuous hf.2⟩, hf, rfl⟩
  have hclosed : IsClosed F := by
    have : F = {f | ‖f 0‖ ≤ A} ∩ ⋂ T : ℕ, ⋂ m : ℕ, ⋂ (_ : N T ≤ m), ⋂ s : ℝ≥0, ⋂ t : ℝ≥0,
        ⋂ (_ : s ≤ t ∧ t ≤ T ∧ t ≤ s + (1 / 2) ^ m),
          {f : ℝ≥0 → E | dist (f s) (f t) ≤ 19 * (9 / 10 : ℝ) ^ m} := by
      ext f; simp only [F, OUModulus, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h T m hm s t ⟨h1, h2, h3⟩; exact h T m hm s t h1 h2 h3
      · intro h T m hm s t h1 h2 h3; exact h T m hm s t ⟨h1, h2, h3⟩
    rw [this]
    refine IsClosed.inter (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const) ?_
    refine isClosed_iInter fun T => isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) continuous_const
  have hsub : F ⊆ Set.pi univ (fun t : ℝ≥0 => Metric.closedBall (0 : E)
      (A + ⌈t⌉₊ * 2 ^ N ⌈t⌉₊ * 19)) := by
    intro f hf t _
    obtain ⟨h0, hmod⟩ := hf
    set T := ⌈t⌉₊
    have htT : t ≤ T := Nat.le_ceil t
    have hb := ou_bound hmod T (T * 2 ^ N T) t htT (by
      have : ((T * 2 ^ N T : ℕ) : ℝ≥0) * (1 / 2) ^ N T = T := by
        push_cast
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [this]; exact htT)
    have hp : (9 / 10 : ℝ) ^ N T ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [mem_closedBall_zero_iff]
    have : ‖f t‖ ≤ ‖f 0‖ + dist (f t) (f 0) := by
      have := norm_le_norm_add_norm_sub' (f t) (f 0)
      rw [dist_eq_norm]; linarith
    calc ‖f t‖ ≤ ‖f 0‖ + dist (f t) (f 0) := this
      _ ≤ A + ((T * 2 ^ N T : ℕ) : ℝ) * (19 * (9 / 10 : ℝ) ^ N T) := by
          have := hb; push_cast at this ⊢; linarith
      _ ≤ A + T * 2 ^ N T * 19 := by
          push_cast
          have : (0 : ℝ) ≤ T * 2 ^ N T := by positivity
          nlinarith
  have hcpt : IsCompact F :=
    (isCompact_univ_pi (fun t : ℝ≥0 => isCompact_closedBall (0 : E) _)).of_isClosed_subset hclosed hsub
  refine ArzelaAscoli.isCompact_of_equicontinuous _ (by rw [himg]; exact hcpt) ?_
  intro t₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := ou_close (E := E) (N := N) t₀ hε
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with x hx p
  exact h p.1 p.2.2 x hx

end Phi44.Proofs
