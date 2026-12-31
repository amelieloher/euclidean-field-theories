module

public import SigmaModel.Proofs.Loc.ActionDerivative.Jets
public import SigmaModel.Proofs.Loc.ActionDerivative.Flows
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Relative output derivatives of a single block for `LocActionDerivative`
(L2742, L2760), and the bilinear derivative estimate for both targets. -/

public section

namespace SigmaModel.LocDerivative

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem JetBound.inner {n r : ℕ} {f g : E → Amb n} {x : E} {a c B D : ℝ}
    (h : JetBound r f x a B) (k : JetBound r g x c D)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ha : 0 ≤ a)
    (hB : 0 ≤ B) :
    JetBound r (fun y => inner ℝ (f y) (g y)) x (a * c) (B + D) := by
  intro j hj
  apply (((innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x
    (n := j) (by simp) (norm_innerSL_le ℝ))).trans
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    _ ≤ (j.choose i : ℝ) * (a * B ^ i) * (c * D ^ (j - i)) := by
      gcongr
      · exact h i (hi'.trans hj)
      · exact k (j - i) (by omega)
    _ = _ := by ring

theorem flow_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G] (w : LocWord G n),
      w.length = r → w.IsUnit → ∀ (q : Config G n) (x : G),
      ContDiff ℝ (⊤ : ℕ∞) (fun t => Bg.rotFlow w t (Bg.ambientConfig q) x) ∧
      (∀ t, ‖Bg.rotFlow w t (Bg.ambientConfig q) x‖ = 1) ∧
      JetBound r (fun t => Bg.rotFlow w t (Bg.ambientConfig q) x) 0 1 C := by
  obtain ⟨C, hC, hb⟩ := rotation_path_bounds n r
  refine ⟨C, hC, fun {G} _ _ w hr hw q x => ?_⟩
  have hnorm t : ‖Bg.rotFlow w t (Bg.ambientConfig q) x‖ = 1 := by
    rw [rotFlow_norm w hw]
    simp [Bg.ambientConfig]
  refine ⟨?_, hnorm, fun j hj => ?_⟩
  · exact (contDiff_pi.mp ((rotFlow_smooth w).comp (contDiff_id.prodMk contDiff_const))) x
  · rw [one_mul]
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · simp [norm_iteratedFDeriv_zero, hnorm]
    · exact (hb w hr hw _ x (by simp [Bg.ambientConfig]) j hj).trans
        (le_pow_of_one_le hC hj₀)

theorem exp_inner_jet {n r : ℕ} {x : E} {u v : E → Amb n} {B D b : ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hU : JetBound r u x 1 B) (hV : JetBound r v x 1 D)
    (hb : 1 ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    JetBound r (fun t => Real.exp (b * inner ℝ (u t) (v t))) x
      (Real.exp (b * inner ℝ (u x) (v x))) (r.factorial * ((B + D) * b)) := by
  have hi := (hU.inner hV hu hv zero_le_one hB).const_smul (hu.inner ℝ hv) b
  refine exp_jet (by positivity) ((contDiff_const.mul (hu.inner ℝ hv)).contDiffAt.of_le (by simp))
    fun j hj hjr => ?_
  have ht := hi j hjr
  simp only [smul_eq_mul, abs_of_nonneg (zero_le_one.trans hb), mul_one] at ht
  refine ht.trans ?_
  rw [mul_pow, mul_comm b]
  exact mul_le_mul_of_nonneg_left (le_pow_of_one_le hb hj) (by positivity)

theorem output_kernel_jet {n r : ℕ} {x : E} (hn : 0 < n) {g : StepGrid}
    {A : ℕ → ℝ} (hg : g.IsRegular A) {b B : ℝ} (hb : 1 ≤ b) (hB : 0 ≤ B)
    (s : Lattice → Sph n) (pole : Sph n) (v : E → Amb n)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hnorm : ∀ t, ‖v t‖ = 1)
    (hV : JetBound r v x 1 B) :
    JetBound r (fun t => g.blockKernel b (fun k => (s k : Amb n)) (v t)) x
      (g.blockKernel b (fun k => (s k : Amb n)) (v x)) (r.factorial * (B * b)) := by
  let m := g.mean (fun k => (s k : Amb n))
  let p := selector ‖m‖
  let R := (r.factorial : ℝ) * (B * b)
  have hsel := Bg.SelectorFlatDeriv.proof
  have hp : 0 ≤ p := (hsel.2.1 _).1
  have hpc : 0 ≤ 1 - p := sub_nonneg.mpr (hsel.2.1 _).2
  have hw := weight_nonneg hg
  let e (u : Amb n) (t : E) := Real.exp (b * inner ℝ (v t) u)
  have he (u : Amb n) : ContDiff ℝ (⊤ : ℕ∞) (e u) :=
    (contDiff_const.mul (hv.inner ℝ contDiff_const)).exp
  have hj (u : Amb n) (hu : ‖u‖ ≤ 1) : JetBound r (e u) x (e u x) R := by
    have hU : JetBound r (fun _ : E => u) x 1 0 := by
      intro j hj
      cases j with
      | zero => simpa [norm_iteratedFDeriv_zero] using hu
      | succ j => simp [iteratedFDeriv_succ_const]
    simpa [e, R] using exp_inner_jet hv contDiff_const hV hU hb hB le_rfl
  let f (t : E) := ∑ k ∈ g.block, g.weight k * e (s k) t
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := ContDiff.sum fun k _ => contDiff_const.mul (he (s k))
  have hF : JetBound r f x (f x) R := by
    simpa only [f, smul_eq_mul, abs_of_nonneg (hw _)] using
      (JetBound.sum (s := g.block) (f := fun k t => g.weight k • e (s k) t)
        (fun k _ => (hj (s k) (by simp)).const_smul (he _) (g.weight k))
        (fun k _ => (he (s k)).const_smul _))
  let u := meanDir m
  have hmean := (hj u (norm_meanDir_le m)).const_smul (he u) p
  have hsample := hF.const_smul hf (1 - p)
  have hmix : JetBound r (fun t => p * e u t + (1 - p) * f t) x
      (p * e u x + (1 - p) * f x) R := by
    intro j hjr
    change ‖iteratedFDeriv ℝ j ((fun t => p * e u t) + fun t => (1 - p) * f t) x‖ ≤ _
    rw [iteratedFDeriv_add_apply ((contDiff_const.mul (he u)).contDiffAt.of_le (by simp))
      ((contDiff_const.mul hf).contDiffAt.of_le (by simp))]
    apply (norm_add_le _ _).trans
    rw [add_mul]
    apply add_le_add
    · simpa only [smul_eq_mul, abs_of_nonneg hp] using hmean j hjr
    · simpa only [smul_eq_mul, abs_of_nonneg hpc] using hsample j hjr
  have hmixSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun t => p * e u t + (1 - p) * f t) :=
    (contDiff_const.mul (he u)).add (contDiff_const.mul hf)
  have heq (t : E) :
      g.blockKernel b (fun k => (s k : Amb n)) (v t) =
        noiseScale b pole * (p * e u t + (1 - p) * f t) :=
    blockKernel_eq_branches g b pole _ (fun k _ => by simp) _ (hnorm t) hsel.2.2.1
  simp_rw [heq]
  simpa only [smul_eq_mul, abs_of_pos (noiseScale_pos hn b pole)] using
    hmix.const_smul hmixSmooth (noiseScale b pole)

end

end SigmaModel.LocDerivative
