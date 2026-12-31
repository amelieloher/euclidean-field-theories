module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# ConditionalInterpolation: jets of polynomial growth
General facts used for the Gibbs domain of the potentials of P2:L2538–2557.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open Filter Set
open scoped Topology

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Every derivative of a smooth map grows at most polynomially. For real functions of
finitely many coordinates this is `Bg.HasPolynomialJets`. -/
@[expose] def PolyJets (f : E → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∀ n : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ k

theorem polyJets_of_bounded {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) : PolyJets f := by
  refine ⟨hf, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h n
  exact ⟨C, 0, (norm_nonneg _).trans (hC 0), fun x => by simpa using hC x⟩

theorem polyJets_const (c : F) : PolyJets (fun _ : E => c) := by
  refine polyJets_of_bounded contDiff_const fun n => ?_
  cases n with
  | zero => exact ⟨‖c‖, fun x => by simp⟩
  | succ n => exact ⟨0, fun x => by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]⟩

theorem polyJets_clm (L : E →L[ℝ] F) : PolyJets (fun x => L x) := by
  refine ⟨L.contDiff, fun n => ?_⟩
  match n with
  | 0 =>
    refine ⟨‖L‖, 1, norm_nonneg _, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_one]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  | n + 1 =>
    refine ⟨‖L‖, 0, norm_nonneg _, fun x => ?_⟩
    have h : fderiv ℝ (fun x => L x) = fun _ => L := funext fun _ => L.fderiv
    rw [← norm_iteratedFDeriv_fderiv, h, pow_zero, mul_one]
    cases n with
    | zero => simp
    | succ n => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

theorem polyJets_add {f g : E → F} (hf : PolyJets f) (hg : PolyJets g) :
    PolyJets (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun n => ?_⟩
  obtain ⟨C, k, hC, h⟩ := hf.2 n
  obtain ⟨D, l, hD, h'⟩ := hg.2 n
  refine ⟨C + D, k + l, add_nonneg hC hD, fun x => ?_⟩
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [fun_iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast le_top)).contDiffAt
    (hg.1.of_le (by exact_mod_cast le_top)).contDiffAt, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h x).trans ?_) ((h' x).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_right _ _)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_left _ _)) hD

theorem polyJets_sum {α : Type*} (s : Finset α) {f : α → E → F} (h : ∀ a ∈ s, PolyJets (f a)) :
    PolyJets (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyJets_const (E := E) (0 : F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact polyJets_add (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Uniform polynomial bound for all derivatives up to one order. -/
private theorem polyJets_upto {f : E → F} (hf : PolyJets f) (n : ℕ) :
    ∃ C : ℝ, ∃ k : ℕ, 1 ≤ C ∧ ∀ i ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * (1 + ‖x‖) ^ k := by
  choose C k hC h using hf.2
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, ∑ i ∈ Finset.range (n + 1), k i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC i), fun i hi x => ?_⟩
  have hm : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine (h i x).trans (mul_le_mul ?_ (pow_le_pow_right₀ hx ?_) (by positivity) ?_)
  · exact (Finset.single_le_sum (fun j _ => hC j) hm).trans (by linarith)
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) hm
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hC i)

theorem polyJets_comp {g : F → G} {f : E → F} (hg : PolyJets g) (hf : PolyJets f) :
    PolyJets (fun x => g (f x)) := by
  refine ⟨hg.1.comp hf.1, fun n => ?_⟩
  obtain ⟨C, k, hC, h⟩ := polyJets_upto hf n
  obtain ⟨D, l, hD, h'⟩ := polyJets_upto hg n
  refine ⟨n.factorial * (D * (1 + C) ^ l) * C ^ n, k * l + k * n, by positivity, fun x => ?_⟩
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hy : 1 + ‖f x‖ ≤ (1 + C) * (1 + ‖x‖) ^ k := by
    have h0 := h 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero] at h0
    nlinarith [one_le_pow₀ (n := k) hx]
  have hP : 1 ≤ C * (1 + ‖x‖) ^ k := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hx)
  have hbound := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hg.1 hf.1 (n := n) (by exact_mod_cast le_top)
    x (C := D * ((1 + C) * (1 + ‖x‖) ^ k) ^ l) (D := C * (1 + ‖x‖) ^ k)
    (fun i hi => (h' i hi (f x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy l) (by linarith)))
    (fun i h1 hi => (h i hi x).trans (le_self_pow₀ hP (by omega)))
  refine hbound.trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
  ring

theorem polyJets_bilinear (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    (hf : PolyJets f) (hg : PolyJets g) : PolyJets (fun x => B (f x) (g x)) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp (hf.1.prodMk hg.1), fun n => ?_⟩
  obtain ⟨C, k, hC, h⟩ := polyJets_upto hf n
  obtain ⟨D, l, hD, h'⟩ := polyJets_upto hg n
  have hB : (0 : ℝ) ≤ ‖B‖ := B.opNorm_nonneg
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * D, k + l,
    mul_nonneg hB (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)), fun x => ?_⟩
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x (n := n)
    (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc ‖B‖]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := by
    rw [Finset.mem_range] at hi
    omega
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h i hi' x) (Nat.cast_nonneg _))
    (h' (n - i) (Nat.sub_le _ _) x) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by linarith) (by positivity)))).trans_eq ?_
  rw [pow_add]
  ring

theorem polyJets_const_mul {f : E → ℝ} (hf : PolyJets f) (c : ℝ) :
    PolyJets (fun x => c * f x) :=
  polyJets_bilinear (ContinuousLinearMap.mul ℝ ℝ) (polyJets_const c) hf

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- A smooth function which no longer depends on a site variable once it is large has
bounded jets of every order. -/
theorem bounded_jets_of_saturated [DecidableEq ι] (hd : 0 < d) {f : EuclidCoords ι d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z w : EuclidCoords ι d, (∀ x, euclidSite z x = euclidSite w x ∨
      (R < ‖euclidSite z x‖ ∧ R < ‖euclidSite w x‖)) → f z = f w) (n : ℕ) :
    ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  classical
  have hsite (x : ι) : Continuous (fun z : EuclidCoords ι d => euclidSite z x) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclidCoords ι d)
    (R + 1)).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).continuousOn
  refine ⟨C, fun z => ?_⟩
  let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ (R + 1)
  have he : ‖e‖ = R + 1 := by
    simp [e, abs_of_nonneg (show 0 ≤ R + 1 by linarith)]
  let z' : EuclidCoords ι d := fun c => if R < ‖euclidSite z c.1‖ then e c.2 else z c
  have hz' (x : ι) : euclidSite z' x = if R < ‖euclidSite z x‖ then e else euclidSite z x := by
    ext a
    change (if R < ‖euclidSite z x‖ then e a else z (x, a)) = _
    split_ifs <;> rfl
  have hball : z' ∈ Metric.closedBall (0 : EuclidCoords ι d) (R + 1) := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro c
    simp only [z']
    split_ifs with hc
    · exact (PiLp.norm_apply_le e c.2).trans_eq he
    · exact (PiLp.norm_apply_le (euclidSite z c.1) c.2).trans (by linarith [not_lt.mp hc])
  have hev : (fun w => f (z + w)) =ᶠ[𝓝 0] fun w => f (z' + w) := by
    have hfar : ∀ᶠ w in 𝓝 (0 : EuclidCoords ι d), ∀ x, R < ‖euclidSite z x‖ →
        R < ‖euclidSite (z + w) x‖ ∧ R < ‖euclidSite (z' + w) x‖ := by
      rw [eventually_all]
      intro x
      by_cases hx : R < ‖euclidSite z x‖
      · have h1 : ∀ᶠ w in 𝓝 (0 : EuclidCoords ι d), R < ‖euclidSite (z + w) x‖ :=
          (((hsite x).comp (continuous_const_add z)).norm.tendsto 0).eventually
            (lt_mem_nhds (by simpa using hx))
        have h2 : ∀ᶠ w in 𝓝 (0 : EuclidCoords ι d), R < ‖euclidSite (z' + w) x‖ :=
          (((hsite x).comp (continuous_const_add z')).norm.tendsto 0).eventually
            (lt_mem_nhds (by
              simp only [Function.comp_apply, add_zero, hz', ite_eq_left hx, he]
              linarith))
        filter_upwards [h1, h2] with w a b _
        exact ⟨a, b⟩
      · exact Eventually.of_forall fun _ h => (hx h).elim
    filter_upwards [hfar] with w hw
    refine h _ _ fun x => ?_
    by_cases hx : R < ‖euclidSite z x‖
    · exact Or.inr (hw x hx)
    · refine Or.inl ?_
      ext a
      change z (x, a) + w (x, a) = z' (x, a) + w (x, a)
      simp only [z', ite_eq_right hx]
  have heq := (hev.iteratedFDeriv ℝ n).eq_of_nhds
  rw [iteratedFDeriv_comp_add_left, iteratedFDeriv_comp_add_left, add_zero, add_zero] at heq
  rw [heq]
  exact hC z' hball

end SigmaModel.ConditionalInterpolation
