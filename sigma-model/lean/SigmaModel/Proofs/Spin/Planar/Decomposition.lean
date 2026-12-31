module

public import SigmaModel.Statements.Spin.Planar
import SigmaModel.Proofs.Spin.Planar.Green
import SigmaModel.Proofs.Spin.Planar.Step
import SigmaModel.Proofs.Spin.Planar.Vanishing
import SigmaModel.Proofs.Obs.Fold.LaplaceForm
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# The planar variance decomposition

`SpinPlanarDecomposition` at L3789–L3794. Start with the last-level reciprocal
Fourier form and reconstruct bounded lattice fields by L899–L904. The
nearest-neighbour Green solution identifies the field at level zero.
-/

public section

namespace SigmaModel

open MeasureTheory Filter ObsFold
open scoped Topology

namespace SpinPlanar

noncomputable section

variable {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
  {A : ℕ → ℝ} {F : FormClass}

private theorem chain_abs (ht : IsFreeTower g κ C)
    (hr : ∀ i, (g i).IsRegular A ∧ IsForm F (κ i)) (i : ℕ) :
    AbsBound (predChain g C 0 i) := by
  induction i with
  | zero => exact absBound_one
  | succ i ih =>
    simpa only [predChain, Nat.zero_add] using (ih.mul (pred_abs (hr i).1 (ht.cov i))).2

private theorem row_eq (c : Lattice →₀ ℂ) (i : ℕ) :
    spinPlanarRow g C i c = rowAction c (predChain g C 0 i) := by
  classical
  funext y
  rw [rowAction, fieldAction, spinPlanarRow, Finsupp.sum]
  rw [tsum_eq_sum (s := c.support)]
  · simp only [kerT, mul_comm]
  · intro x hx
    rw [Finsupp.notMem_support_iff.mp hx, mul_zero]

private theorem row_zero (c : Lattice →₀ ℂ) : spinPlanarRow g C 0 c = c := by
  rw [row_eq]
  have ht : kerT (kerOne : Lattice → Lattice → ℝ) = kerOne := by
    funext x y
    simp [kerT, kerOne, eq_comm]
  rw [rowAction, predChain, ht, fieldAction_one]

private theorem row_succ (ht : IsFreeTower g κ C)
    (hr : ∀ i, (g i).IsRegular A ∧ IsForm F (κ i)) (c : Lattice →₀ ℂ)
    (hc : Summable fun x => ‖c x‖) (i : ℕ) :
    spinPlanarRow g C (i + 1) c = rowAction (spinPlanarRow g C i c) ((g i).pred (C i)) := by
  rw [row_eq, row_eq]
  simp only [rowAction, predChain, Nat.zero_add, kerT_mul]
  exact fieldAction_comp (pred_abs (hr i).1 (ht.cov i)).transpose
    (chain_abs ht hr i).transpose (bounded_of_summable hc)

private theorem row_mass (ht : IsFreeTower g κ C)
    (hr : ∀ i, (g i).IsRegular A ∧ IsForm F (κ i)) (c : Lattice →₀ ℂ)
    (hc : Summable fun x => ‖c x‖) (hz : HasSum (fun x => c x) 0) (i : ℕ) :
    Summable (fun y => ‖spinPlanarRow g C i c y‖) ∧ HasSum (spinPlanarRow g C i c) 0 := by
  induction i with
  | zero => simpa only [row_zero] using And.intro hc hz
  | succ i ih =>
    rw [row_succ ht hr c hc i]
    have hp := pred_abs (hr i).1 (ht.cov i)
    have hs := rowAction_summable ih.1 hp
    refine ⟨hs, ?_⟩
    have hm := (rowAction_mass ih.1 hp (pred_mass (hr i).1 (hr i).2 (ht.cov i))).trans
      ih.2.tsum_eq
    rw [← hm]
    exact hs.of_norm.hasSum

private theorem first_moment {a B : ℝ} (ha : 0 < a)
    (hb : ∀ i x, StarLe a (ancestor g 0 x i) (predChain g C 0 i x) B)
    (c : Lattice →₀ ℂ) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : Finset Lattice,
      ∑ y ∈ s, euclNorm y * ‖spinPlanarRow g C i c y‖ ≤ M := by
  classical
  let D (x : Lattice) := 1 + euclNorm (ancestor g 0 x i)
  have hD (x : Lattice) : 0 ≤ D x := by
    unfold D
    linarith [ObsTorus.euclNorm_nonneg (ancestor g 0 x i)]
  refine ⟨∑ x ∈ c.support, ‖c x‖ * D x * max B 0,
    Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hD x))
      (le_max_right _ _)), fun s => ?_⟩
  have hd (x y : Lattice) : euclNorm y ≤ D x *
      ((1 + euclNorm (y - ancestor g 0 x i)) ^ 3 *
        Real.exp (a * euclNorm (y - ancestor g 0 x i))) := by
    let o := ancestor g 0 x i
    let r := euclNorm (y - o)
    have hr : 0 ≤ r := ObsTorus.euclNorm_nonneg _
    have ho := ObsTorus.euclNorm_nonneg o
    calc
      _ ≤ r + euclNorm o := by simpa [r] using ObsTorus.euclNorm_add_le (y - o) o
      _ ≤ D x * (1 + r) := by dsimp [D, o]; nlinarith only [mul_nonneg hr ho]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hD x)
        calc
          _ ≤ (1 + r) ^ 3 := by
            simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1 + r by linarith)
              (show (1 : ℕ) ≤ 3 by decide)
          _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (mul_nonneg ha.le hr))
  calc
    _ ≤ ∑ y ∈ s, ∑ x ∈ c.support, ‖c x‖ * (euclNorm y * |predChain g C 0 i x y|) := by
      apply Finset.sum_le_sum
      intro y _
      rw [spinPlanarRow, Finsupp.sum]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le c.support
        (fun x => c x * (predChain g C 0 i x y : ℂ))) (ObsTorus.euclNorm_nonneg y)).trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    _ = ∑ x ∈ c.support, ∑ y ∈ s, ‖c x‖ * (euclNorm y * |predChain g C 0 i x y|) :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      simp only [← Finset.mul_sum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hd x y)
        (abs_nonneg _))).trans ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      have h := hb i x s
      simp only [mul_assoc] at h
      exact mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (hD x)

private theorem covariance_pair (ht : IsFreeTower g κ C)
    (hr : ∀ i, (g i).IsRegular A ∧ IsForm F (κ i)) (c : Lattice →₀ ℂ)
    (hc : Summable fun x => ‖c x‖) (i : ℕ) :
    let u := spinPlanarRow g C i c
    fieldPair u (fieldAction (C i) u) =
      (c.sum fun x a => c.sum fun y b => a * star b * (spinPlanarCov g C i x y : ℂ)).re := by
  classical
  intro u
  let T := predChain g C 0 i
  have hT : AbsBound T := chain_abs ht hr i
  have hC := cov_abs (ht.cov i)
  have hu : u = rowAction c T := row_eq c i
  have hcb := bounded_of_summable hc
  have huv : FieldBounded u := by
    rw [hu]
    exact fieldAction_bounded hT.transpose hcb
  calc
    _ = fieldPair (fun x => c x) (fieldAction T (fieldAction (C i) u)) := by
      rw [fieldPair_action hc hT (fieldAction_bounded hC huv), ← hu]
    _ = fieldPair (fun x => c x) (fieldAction (spinPlanarCov g C i) c) := by
      rw [hu, rowAction, ← fieldAction_comp hC hT.transpose hcb,
        ← fieldAction_comp hT (hC.mul hT.transpose).2 hcb]
      unfold spinPlanarCov
      rw [kerMul_assoc hT hC hT.transpose]
    _ = _ := by
      unfold fieldPair
      rw [tsum_eq_sum (s := c.support) (fun x hx => by
        change c x * _ = 0
        rw [Finsupp.notMem_support_iff.mp hx, zero_mul])]
      congr 1
      simp only [Finsupp.sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [fieldAction, tsum_eq_sum (s := c.support) (fun y hy => by
        rw [Finsupp.notMem_support_iff.mp hy, mul_zero])]
      simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

private theorem reconstruct_tower (ht : IsFreeTower g κ C)
    (hr : ∀ i, (g i).IsRegular A ∧ IsForm F (κ i))
    (c : Lattice →₀ ℂ) (hc : Summable fun x => ‖c x‖) (hz : HasSum (fun x => c x) 0)
    (m : ℕ) (v : Lattice → ℂ) (hv : Tendsto v cofinite (𝓝 0))
    (hs : fieldAction (convKer (κ m)) v = spinPlanarRow g C m c) :
    ∃ f : Lattice → ℂ, Tendsto f cofinite (𝓝 0) ∧ fieldAction (convKer (κ 0)) f = c ∧
      fieldPair (fun x => c x) f =
        (∑ i ∈ Finset.range m,
          (c.sum fun x a => c.sum fun y b => a * star b * (spinPlanarCov g C i x y : ℂ)).re) +
        fieldPair (spinPlanarRow g C m c) v := by
  induction m generalizing v with
  | zero => exact ⟨v, hv, by simpa only [row_zero] using hs,
      by simp only [Finset.range_zero, Finset.sum_empty, zero_add, row_zero]⟩
  | succ i ih =>
    let u := spinPlanarRow g C i c
    let P := (g i).pred (C i)
    let w := fieldAction (C i) u + fieldAction P v
    have hP : AbsBound P := pred_abs (hr i).1 (ht.cov i)
    have hC := cov_abs (ht.cov i)
    have hu : Summable (fun y => ‖u y‖) := (row_mass ht hr c hc hz i).1
    have hua := bounded_of_summable hu
    have hvb : FieldBounded v := by
      have hvn : Tendsto (fun y => ‖v y‖) cofinite (𝓝 0) := by
        simpa only [norm_zero] using hv.norm
      obtain ⟨B, hB⟩ := hvn.bddAbove_range_of_cofinite
      exact ⟨max B 0, le_max_right _ _,
        fun y => (hB (Set.mem_range_self y)).trans (le_max_left _ _)⟩
    have hw : Tendsto w cofinite (𝓝 0) := by
      have huc : Tendsto u cofinite (𝓝 0) := hu.of_norm.tendsto_cofinite_zero
      change Tendsto (fun x => fieldAction (C i) u x + fieldAction P v x) cofinite (𝓝 0)
      simpa only [zero_add] using (fieldAction_cofinite hC huc).add (fieldAction_cofinite hP hv)
    have hnext : IsForm F ((g i).nextForm (C i)) := by rw [← ht.next i]; exact (hr (i + 1)).2
    have hv' : fieldAction (convKer ((g i).nextForm (C i))) v = rowAction u P := by
      simpa only [← ht.next i, u, P, ← row_succ ht hr c hc i] using hs
    have hws : fieldAction (convKer (κ i)) w = u :=
      reconstruct_step (hr i).1 (hr i).2 (ht.cov i) hnext hua hvb hv'
    obtain ⟨f, hfc, hfs, he⟩ := ih w hw hws
    refine ⟨f, hfc, hfs, ?_⟩
    rw [he, Finset.sum_range_succ]
    have hpair : fieldPair u w = _ := fieldPair_add hu (fieldAction_bounded hC hua)
      (fieldAction_bounded hP hvb)
    rw [hpair, covariance_pair ht hr c hc i, fieldPair_action hu hP hvb, row_succ ht hr c hc i]
    ring

end

end SpinPlanar

theorem SpinPlanarDecomposition.proof : SpinPlanarDecomposition.Stmt := by
  intro g κ C A F hzero ht hr a K ha hb c hc m u rest
  obtain ⟨hs, hz, M, hM, hm⟩ := SpinPlanar.finsupp_row_data c hc
  obtain ⟨hu, huz⟩ := SpinPlanar.row_mass ht hr c hs hz m
  obtain ⟨B, hB, hbm⟩ := SpinPlanar.first_moment ha hb c m
  obtain ⟨D, _, hD⟩ := SpinPlanarRemainder.proof F
  have hrest : IntegrableOn rest Bg.unitMomentumCube :=
    (hD (κ m) (hr m).2 0 u B hB hu huz (by simpa only [sub_zero] using hbm)).1
  refine ⟨hu, huz, hrest, ?_⟩
  have hi := SpinPlanar.greenDensity_integrable (hr m).2 hB hu huz hbm
  have hi₀ := SpinPlanar.greenDensity_integrable (hr 0).2 hM hs hz hm
  obtain ⟨f, hf, hf₀, hpair⟩ := SpinPlanar.reconstruct_tower ht hr c hs hz m
    (SpinPlanar.greenField (κ m) u) (SpinPlanar.greenField_cofinite _ _)
    (SpinPlanar.greenField_solves (hr m).2 hu huz hi)
  have he : f = SpinPlanar.greenField (κ 0) c :=
    SpinPlanar.laplace_vanishing_unique hf (SpinPlanar.greenField_cofinite _ _)
      (by rw [← hzero, hf₀, SpinPlanar.greenField_solves (hr 0).2 hs hz hi₀])
  rw [he, SpinPlanar.greenField_energy _ hs hi₀, SpinPlanar.greenField_energy _ hu hi] at hpair
  unfold spinMinusSq
  simpa only [hzero, funext LaplaceForm.proof.2, SpinPlanar.row_fourier_finsupp c, rest, u]
    using hpair

end SigmaModel
