module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecificLimits.Normed
public import YMFlow.Lib.Graphs.RAA1

/-!
# x.graphs, stage 2a: bounds of the derivatives of powers and of the resolvent of a contraction

`T : E → 𝔸` smooth with `‖DⁱT(x)‖ ≤ q aⁱ`; then `‖Dⁱ(Tⁿ)(x)‖ ≤ qⁿ(n a)ⁱ`, the derivatives of `R = (1 - T)⁻¹` are bounded by
numbers which depend only on `q < 1` and `a`, and `‖D^l(TⁿR)(x)‖ ≤ M_l (1+n)^l qⁿ`.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open scoped ContDiff

section Pow

variable {E 𝔸 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

end Pow

/-! ## Convergence of all derivatives at `0` -/

section JC

open Filter Topology

variable {V W W' W'' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']

/-- The functions `f m` are smooth and their derivatives of every order at `0` converge to those of `g`. -/
def JC (f : ℕ → V → W) (g : V → W) : Prop :=
  (∀ m, ContDiff ℝ ω (f m)) ∧ ContDiff ℝ ω g ∧
    ∀ k, Tendsto (fun m => ‖iteratedFDeriv ℝ k (fun x => f m x - g x) 0‖) atTop (𝓝 0)

theorem JC.const {f : ℕ → W} {g : W} (h : Tendsto f atTop (𝓝 g)) : JC (V := V) (fun m _ => f m) (fun _ => g) := by
  refine ⟨fun _ => contDiff_const, contDiff_const, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [norm_iteratedFDeriv_zero]
    simpa using (h.sub_const g).norm
  · simp only [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero]
    exact tendsto_const_nhds

theorem JC.refl {g : V → W} (h : ContDiff ℝ ω g) : JC (fun _ => g) g := by
  refine ⟨fun _ => h, h, fun k => ?_⟩
  have e : (fun x => g x - g x) = fun _ : V => (0 : W) := by funext x; exact sub_self _
  simp only [e, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  exact tendsto_const_nhds

theorem JC.add {f f' : ℕ → V → W} {g g' : V → W} (h : JC f g) (h' : JC f' g') :
    JC (fun m x => f m x + f' m x) (fun x => g x + g' x) := by
  refine ⟨fun m => (h.1 m).add (h'.1 m), h.2.1.add h'.2.1, fun k => ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using (h.2.2 k).add (h'.2.2 k))
  have e : (fun x => f m x + f' m x - (g x + g' x)) = (fun x => f m x - g x) + fun x => f' m x - g' x := by
    funext x; simp only [Pi.add_apply]; abel
  rw [e, iteratedFDeriv_add_apply (((h.1 m).sub h.2.1).of_le le_top).contDiffAt
    (((h'.1 m).sub h'.2.1).of_le le_top).contDiffAt]
  exact norm_add_le _ _

theorem JC.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → V → W} {g : ι → V → W} (h : ∀ i, JC (f i) (g i)) :
    JC (fun m x => ∑ i ∈ s, f i m x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JC.const (V := V) (tendsto_const_nhds (x := (0 : W)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem JC.bilin (B : W →L[ℝ] W' →L[ℝ] W'') {f : ℕ → V → W} {g : V → W} {f' : ℕ → V → W'} {g' : V → W'}
    (h : JC f g) (h' : JC f' g') : JC (fun m x => B (f m x) (f' m x)) (fun x => B (g x) (g' x)) := by
  have hB : ∀ {u : V → W} {v : V → W'}, ContDiff ℝ ω u → ContDiff ℝ ω v → ContDiff ℝ ω fun x => B (u x) (v x) :=
    fun hu hv => (B.contDiff.comp hu).clm_apply hv
  refine ⟨fun m => hB (h.1 m) (h'.1 m), hB h.2.1 h'.2.1, fun k => ?_⟩
  have hd := fun m => (h.1 m).sub h.2.1
  have hd' := fun m => (h'.1 m).sub h'.2.1
  let S : (V → W) → (V → W') → ℝ := fun u v => ‖B‖ * ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i u 0‖ * ‖iteratedFDeriv ℝ (k - i) v 0‖
  have hS : ∀ {u : V → W} {v : V → W'}, ContDiff ℝ ω u → ContDiff ℝ ω v →
      ‖iteratedFDeriv ℝ k (fun x => B (u x) (v x)) 0‖ ≤ S u v := fun hu hv =>
    B.norm_iteratedFDeriv_le_of_bilinear hu hv 0 le_top
  refine squeeze_zero (g := fun m => S (fun x => f m x - g x) (fun x => f' m x - g' x) +
    S (fun x => f m x - g x) g' + S g (fun x => f' m x - g' x)) (fun _ => norm_nonneg _) (fun m => ?_) ?_
  · have e : (fun x => B (f m x) (f' m x) - B (g x) (g' x)) =
        ((fun x => B (f m x - g x) (f' m x - g' x)) + fun x => B (f m x - g x) (g' x)) +
          fun x => B (g x) (f' m x - g' x) := by
      funext x
      simp only [Pi.add_apply, map_sub, _root_.sub_apply]
      abel
    have c1 := hB (hd m) (hd' m)
    have c2 := hB (hd m) h'.2.1
    have c3 := hB h.2.1 (hd' m)
    have c12 : ContDiff ℝ ω ((fun x => B (f m x - g x) (f' m x - g' x)) + fun x => B (f m x - g x) (g' x)) := c1.add c2
    rw [e, iteratedFDeriv_add_apply (c12.of_le le_top).contDiffAt (c3.of_le le_top).contDiffAt,
      iteratedFDeriv_add_apply (c1.of_le le_top).contDiffAt (c2.of_le le_top).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hS (hd m) (hd' m)) (hS (hd m) h'.2.1))) (hS h.2.1 (hd' m)))
  · have z : ∀ c : ℝ, c * 0 = 0 := fun c => mul_zero c
    have t1 : Tendsto (fun m => S (fun x => f m x - g x) (fun x => f' m x - g' x)) atTop (𝓝 0) := by
      have := (tendsto_finsetSum (Finset.range (k + 1)) fun i _ =>
        ((h.2.2 i).const_mul (k.choose i : ℝ)).mul (h'.2.2 (k - i))).const_mul ‖B‖
      simpa using this
    have t2 : Tendsto (fun m => S (fun x => f m x - g x) g') atTop (𝓝 0) := by
      have := (tendsto_finsetSum (Finset.range (k + 1)) fun i _ =>
        ((h.2.2 i).const_mul (k.choose i : ℝ)).mul_const ‖iteratedFDeriv ℝ (k - i) g' 0‖).const_mul ‖B‖
      simpa using this
    have t3 : Tendsto (fun m => S g (fun x => f' m x - g' x)) atTop (𝓝 0) := by
      have := (tendsto_finsetSum (Finset.range (k + 1)) fun i _ =>
        (h'.2.2 (k - i)).const_mul ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g 0‖)).const_mul ‖B‖
      simpa using this
    simpa using (t1.add t2).add t3

theorem JC.clm (L : W →L[ℝ] W') {f : ℕ → V → W} {g : V → W} (h : JC f g) :
    JC (fun m x => L (f m x)) (fun x => L (g x)) := by
  simpa using JC.bilin (ContinuousLinearMap.apply ℝ W') h (JC.refl (g := fun _ : V => L) contDiff_const)

theorem JC.tendsto {f : ℕ → V → W} {g : V → W} (h : JC f g) (k : ℕ) (v : Fin k → V) :
    Tendsto (fun m => iteratedFDeriv ℝ k (f m) 0 v) atTop (𝓝 (iteratedFDeriv ℝ k g 0 v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (by simpa using (h.2.2 k).mul_const (∏ i, ‖v i‖))
  have e : (fun x => f m x - g x) = f m - g := rfl
  rw [← sub_apply, ← iteratedFDeriv_sub_apply ((h.1 m).of_le le_top).contDiffAt (h.2.1.of_le le_top).contDiffAt, ← e]
  exact ContinuousMultilinearMap.le_opNorm _ _

end JC

end YMFlow.M3.Proofs.Graphs
