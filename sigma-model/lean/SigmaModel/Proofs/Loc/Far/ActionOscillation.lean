module

public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
import SigmaModel.Proofs.Obs.Law.BlockKernel
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-spin oscillation of the observed action (L2886).
Use the ratio of the two last-observation kernels at the changed output. -/

public section

namespace SigmaModel.LocFar

open Classical LocDerivative MeasureTheory

private theorem kernelCompare {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) {b : ℝ} (hb : 0 ≤ b)
    (s : Lattice → Sph n) (u v : Sph n) :
    g.blockKernel b (fun k => (s k : Amb n)) u ≤
      Real.exp (2 * b) * g.blockKernel b (fun k => (s k : Amb n)) v := by
  let t := fun k => (s k : Amb n)
  let F := g.blockKernel b t
  let Z := noiseScale b u
  have hZ : 0 < Z := noiseScale_pos hn _ _
  have hk (q : Sph n) :
      Z * Real.exp (-b) ≤ F q ∧ F q ≤ Z * Real.exp b := by
    have he := blockKernel_eq_branches g b u t (fun k _ => by simp [t]) q
      (by simp) Bg.SelectorFlatDeriv.proof.2.2.1
    change F q = _ at he
    let α := selector ‖g.mean t‖
    obtain ⟨hα, hα'⟩ := Bg.SelectorFlatDeriv.proof.2.1 ‖g.mean t‖
    have hE (p : Amb n) (hp : ‖p‖ ≤ 1) :
        Real.exp (-b) ≤ Real.exp (b * inner ℝ (q : Amb n) p) ∧
        Real.exp (b * inner ℝ (q : Amb n) p) ≤ Real.exp b := by
      have hp' := (abs_real_inner_le_norm (q : Amb n) p).trans (by simpa)
      exact ⟨Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hp').1]),
        Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hp').2])⟩
    have hM := hE _ (norm_meanDir_le (g.mean t))
    have hS :
        Real.exp (-b) ≤ ∑ k ∈ g.block, g.weight k * Real.exp (b * inner ℝ (q : Amb n) (t k)) ∧
        (∑ k ∈ g.block, g.weight k * Real.exp (b * inner ℝ (q : Amb n) (t k))) ≤ Real.exp b := by
      constructor
      · convert Finset.sum_le_sum (s := g.block) (fun k _ =>
          mul_le_mul_of_nonneg_left (hE (t k) (by simp [t])).1 (weight_nonneg hg k)) using 1
        rw [← Finset.sum_mul, weight_sum hg, one_mul]
      · convert Finset.sum_le_sum (s := g.block) (fun k _ =>
          mul_le_mul_of_nonneg_left (hE (t k) (by simp [t])).2 (weight_nonneg hg k)) using 1
        rw [← Finset.sum_mul, weight_sum hg, one_mul]
    rw [he]
    constructor <;> apply mul_le_mul_of_nonneg_left _ hZ.le
    · have hm := mul_le_mul_of_nonneg_left hM.1 hα
      have hs := mul_le_mul_of_nonneg_left hS.1 (sub_nonneg.mpr hα')
      linarith only [add_le_add hm hs, show
        selector ‖g.mean t‖ * Real.exp (-b) + (1 - selector ‖g.mean t‖) * Real.exp (-b) =
          Real.exp (-b) by ring]
    · have hm := mul_le_mul_of_nonneg_left hM.2 hα
      have hs := mul_le_mul_of_nonneg_left hS.2 (sub_nonneg.mpr hα')
      linarith only [add_le_add hm hs, show
        selector ‖g.mean t‖ * Real.exp b + (1 - selector ‖g.mean t‖) * Real.exp b =
          Real.exp b by ring]
  calc
    F u ≤ Z * Real.exp b := (hk u).2
    _ = Real.exp (2 * b) * (Z * Real.exp (-b)) := by
      rw [mul_left_comm, ← Real.exp_add, show 2 * b + -b = b by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hk v).1 (Real.exp_pos _).le

/-- At a positive level the kernel ratio bounds the action change by twice the strength of
the last observation. -/
theorem actionOscillation {n : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i : ℕ)
    (hsteps : ∀ k ≤ i, (g k).IsRegular A ∧ 0 < b k)
    (x : X.Grp (i + 1)) (q q' : Config (X.Grp (i + 1)) n)
    (hq : Set.EqOn q q' ({x} : Set (X.Grp (i + 1)))ᶜ) :
    |X.locAction g b β (i + 1) q - X.locAction g b β (i + 1) q'| ≤ 2 * b i := by
  have hn' : 0 < n := by omega
  let f := ambientDensity (n := n) X g b β (i + 1)
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := partition_pos X hn' β
  have hfpos := (ambientDensity_smooth_pos X BlockKernel.proof (by omega : 2 ≤ n)
    g b β A (i + 1) (fun k hk => hsteps k (Nat.lt_succ_iff.mp hk))).2
  have ⟨hs, hpos⟩ := ambientDensity_smooth_pos X BlockKernel.proof (by omega : 2 ≤ n)
    g b β A i (fun k hk => hsteps k hk.le)
  have hg := (hsteps i le_rfl).1
  have hb := (hsteps i le_rfl).2
  let F (v : Config (X.Grp (i + 1)) n) (z : Config (X.Grp i) n) :=
    ambientDensity X g b β i (Bg.ambientConfig z) *
      ambientTransition X (g i) (b i) i (Bg.ambientConfig v, Bg.ambientConfig z)
  let μ := productUnif (X.Grp i) n
  have hInt (v : Config (X.Grp (i + 1)) n) : Integrable (F v) μ := by
    let _ := isProbabilityMeasure_sphUnif hn'
    have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
    have hc : Continuous (F v) :=
      (hs.continuous.comp ambientConfig_continuous).mul
        ((ambientTransition_smooth X BlockKernel.proof (by omega : 2 ≤ n) hg hb i).continuous.comp
          (continuous_const.prodMk ambientConfig_continuous))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrat (u v : Config (X.Grp (i + 1)) n)
      (huv : Set.EqOn u v ({x} : Set (X.Grp (i + 1)))ᶜ) :
      f (Bg.ambientConfig u) ≤ Real.exp (2 * b i) * f (Bg.ambientConfig v) := by
    change (∫ z, F u z ∂μ) ≤ Real.exp (2 * b i) * ∫ z, F v z ∂μ
    rw [← integral_const_mul]
    refine integral_mono (hInt u) ((hInt v).const_mul _) fun z => ?_
    let k (y : X.Grp (i + 1)) (w : Config (X.Grp (i + 1)) n) :=
      (g i).blockKernel (b i) (fun l => (z ((X.per i).siteOf (g i) (X.per (i + 1)) y l) :
        Amb n)) (w y)
    have he : (∏ y ∈ Finset.univ.erase x, k y u) = ∏ y ∈ Finset.univ.erase x, k y v := by
      exact Finset.prod_congr rfl fun y hy => by
        simp only [k, show u y = v y from huv (by simpa using Finset.ne_of_mem_erase hy)]
    change ambientDensity X g b β i (Bg.ambientConfig z) * (∏ y, k y u) ≤
      Real.exp (2 * b i) * (ambientDensity X g b β i (Bg.ambientConfig z) * (∏ y, k y v))
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ x), he]
    have hx := kernelCompare hn' hg hb.le
      (fun l => z ((X.per i).siteOf (g i) (X.per (i + 1)) x l)) (u x) (v x)
    have hprod : 0 ≤ ∏ y ∈ Finset.univ.erase x, k y v :=
      Finset.prod_nonneg fun y _ => (blockKernel_pos hn' hg _ _ _).le
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hprod) (hpos _).le
      using 1
    ring
  have hact (z : Config (X.Grp (i + 1)) n) :
      X.locAction g b β (i + 1) z = -(Real.log (f (Bg.ambientConfig z)) - Real.log Z) := by
    simp only [TorusChain.locAction, TorusChain.locDensity, f, Z, ← ambientDensity_eq]
    rw [Real.log_div (hfpos _).ne' hZ.ne']
  have hlog (u v : Config (X.Grp (i + 1)) n)
      (huv : Set.EqOn u v ({x} : Set (X.Grp (i + 1)))ᶜ) :
      Real.log (f (Bg.ambientConfig u)) ≤ 2 * b i + Real.log (f (Bg.ambientConfig v)) := by
    have h := Real.log_le_log (hfpos _) (hrat u v huv)
    rwa [Real.log_mul (Real.exp_pos _).ne' (hfpos _).ne', Real.log_exp] at h
  rw [hact q, hact q', abs_le]
  constructor <;> linarith [hlog q q' hq, hlog q' q hq.symm]

end SigmaModel.LocFar
