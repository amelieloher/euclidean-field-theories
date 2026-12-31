module

public import SigmaModel.Proofs.Step.FormalBounds.Energy
public import SigmaModel.Proofs.Step.FormalBounds.Locality
public import SigmaModel.Proofs.Obs.TorusStep.Grid
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Kernel bounds for the formal step (L1904–L1933, L1962)

The rows, precision, and adjoint have weighted bounds on the fine carrier.
Coarse distances rescale by the side of the grid.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Exponential costs can be decreased pointwise. -/
theorem kernel_cost_mono {H J : Type} {d e : H → J → ℝ} {a b R C : ℝ}
    {A : H → J → ℝ} (h : KernelLe d a A R C)
    (hle : ∀ x y, b * e x y ≤ a * d x y) : KernelLe e b A R C := by
  constructor
  · intro x
    have hle' (y : J) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hle x y))
      (norm_nonneg (A x y))
    have hs := (h.1 x).1.of_nonneg_of_le (fun y => by positivity) hle'
    exact ⟨hs, (hs.tsum_le_tsum hle' (h.1 x).1).trans (h.1 x).2⟩
  · intro y
    have hle' (x : H) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hle x y))
      (norm_nonneg (A x y))
    have hs := (h.2 y).1.of_nonneg_of_le (fun x => by positivity) hle'
    exact ⟨hs, (hs.tsum_le_tsum hle' (h.2 y).1).trans (h.2 y).2⟩

theorem kernel_transpose (T : Periods G) {H J : Type} (x : H → G) (y : J → G)
    {a R C : ℝ} {A : H → J → ℝ}
    (h : KernelLe (fun i j => T.dist (x i) (y j)) a A R C) :
    KernelLe (fun j i => T.dist (y j) (x i)) a (kerT A) C R := by
  constructor
  · intro j
    simpa only [kerT, dist_symm T (y j)] using h.2 j
  · intro i
    simpa only [kerT, dist_symm T _ (x i)] using h.1 i

/-- Joining the row sets adds their column bounds. -/
theorem kernel_row_sum (T : Periods G) {H J L : Type}
    (x : H → G) (y : J → G) (z : L → G) {a r c R C : ℝ}
    {A : H → L → ℝ} {B : J → L → ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hA : KernelLe (fun i k => T.dist (x i) (z k)) a A r c)
    (hB : KernelLe (fun j k => T.dist (y j) (z k)) a B R C) :
    KernelLe (fun i k => T.dist (Sum.elim x y i) (z k)) a (Sum.elim A B) (r + R) (c + C) := by
  constructor
  · intro i
    cases i with
    | inl i => exact ⟨(hA.1 i).1, (hA.1 i).2.trans (le_add_of_nonneg_right hR)⟩
    | inr j => exact ⟨(hB.1 j).1, (hB.1 j).2.trans (le_add_of_nonneg_left hr)⟩
  · intro k
    let f : H ⊕ J → ℝ := fun i =>
      Real.exp (a * T.dist (Sum.elim x y i) (z k)) * ‖Sum.elim A B i k‖
    have h1 : Summable (f ∘ Sum.inl) := (hA.2 k).1
    have h2 : Summable (f ∘ Sum.inr) := (hB.2 k).1
    refine ⟨Summable.sum f h1 h2, ?_⟩
    rw [(HasSum.sum h1.hasSum h2.hasSum).tsum_eq]
    exact add_le_add (hA.2 k).2 (hB.2 k).2

private theorem rowKernel_col_bound (T : Periods G) {c B c₀ : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) {E : EdgeOf G → EdgeOf G → ℝ}
    (hE : KernelLe (fun e f => T.dist e.1 f.1) c E B B) (x : G) :
    Summable (fun r : RowOf G => Real.exp (c * T.dist r.2.1 x) * ‖rowKer T.step c₀ E r x‖) ∧
      (∑' r : RowOf G, Real.exp (c * T.dist r.2.1 x) * ‖rowKer T.step c₀ E r x‖) ≤
        (√c₀ + B) * (4 * Real.exp c) := by
  have hg := grad_bound T hc
  have h0 := (kernel_scale (Real.sqrt_nonneg c₀) hg).2 x
  obtain ⟨_, h1⟩ := weighted_mul T (Prod.fst : EdgeOf G → G) Prod.fst id
    hc hB hB (by positivity) (by positivity) hE hg
  let f : RowOf G → ℝ := fun r => Real.exp (c * T.dist r.2.1 x) * ‖rowKer T.step c₀ E r x‖
  have hf0 (e : EdgeOf G) : f (0, e) =
      Real.exp (c * T.dist e.1 x) * ‖√c₀ * gradKer T.step e x‖ := by simp [f, rowKer]
  have hf1 (e : EdgeOf G) : f (1, e) =
      Real.exp (c * T.dist e.1 x) * ‖kerMul E (gradKer T.step) e x‖ := by simp [f, rowKer]
  have hs (i : Fin 2) : Summable fun e => f (i, e) := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simpa only [hf0] using h0.1
    · simpa only [hf1, id_eq] using (h1.2 x).1
  have hsum := (summable_prod_of_nonneg (f := f) (fun r => by dsimp [f]; positivity)).mpr
    ⟨hs, Summable.of_finite⟩
  refine ⟨hsum, ?_⟩
  change (∑' r, f r) ≤ _
  rw [hsum.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  simp only [hf0, hf1]
  rw [add_mul]
  exact add_le_add h0.2 (by simpa only [id_eq] using (h1.2 x).2)

theorem rowKernel_full_bound (T : Periods G) {c B c₀ : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    {E : EdgeOf G → EdgeOf G → ℝ}
    (hE : KernelLe (fun e f => T.dist e.1 f.1) c E B B) :
    KernelLe (fun (r : RowOf G) x => T.dist (rowSite r) x) c (rowKer T.step c₀ E)
      ((√c₀ + B) * (2 * Real.exp c)) ((√c₀ + B) * (4 * Real.exp c)) := by
  constructor
  · intro r
    simpa only [Real.norm_eq_abs, rowSite] using rowKernel_bound T hc hB hE r
  · exact rowKernel_col_bound T hc hB hE

/-- The fine distance of two block bases is at most the grid side times the coarse distance. -/
theorem base_dist_upper (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) (Y Z : G') :
    I.fine.dist (I.fine.blockBase I.grid I.coarse Y) (I.fine.blockBase I.grid I.coarse Z) ≤
      I.grid.side * I.coarse.dist Y Z := by
  obtain ⟨z, hz, hnorm⟩ := ObsTorus.exists_shortest I.coarse Y Z
  have hpy : I.coarse.proj (I.coarse.lift Y + z) = Z := by
    rw [map_add, I.coarse.proj_lift, hz]
    abel
  have hb := ObsTorus.base_project hT (I.coarse.lift Y + z)
  rw [hpy, Matrix.mulVec_add, map_add] at hb
  have hd : I.fine.proj (I.grid.mat *ᵥ z) =
      I.fine.blockBase I.grid I.coarse Z - I.fine.blockBase I.grid I.coarse Y := by
    change _ = I.fine.siteOf I.grid I.coarse Z 0 - I.fine.siteOf I.grid I.coarse Y 0
    rw [hb, Periods.siteOf, add_zero]
    abel
  rw [← hnorm, ← ObsTorus.norm_mat hg]
  exact ObsTorus.dist_le I.fine hd

theorem coarse_kernel_bound (I : FormalInput G G') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) {H J : Type} (x : H → G') (y : J → G')
    {c r R C : ℝ} (hr : 0 ≤ r) (hrc : r * I.grid.side ≤ c)
    {A : H → J → ℝ}
    (hA : KernelLe (fun i j => I.coarse.dist (x i) (y j)) c A R C) :
    KernelLe (fun i j => I.fine.dist (I.fine.blockBase I.grid I.coarse (x i))
      (I.fine.blockBase I.grid I.coarse (y j))) r A R C := by
  apply kernel_cost_mono hA
  intro i j
  calc
    _ ≤ r * (I.grid.side * I.coarse.dist (x i) (y j)) :=
      mul_le_mul_of_nonneg_left (base_dist_upper I hg hT _ _) hr
    _ = (r * I.grid.side) * I.coarse.dist (x i) (y j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrc (dist_nonneg I.coarse _ _)

theorem full_kernel_bound (I : FormalInput G G') {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hO : I.ops.SmallOn I.grid I.fine I.coarse c B) :
    KernelLe (fun (h : RowOf G ⊕ G') x =>
      I.fine.dist (Sum.elim rowSite (I.fine.blockBase I.grid I.coarse) h) x) c I.full
      ((√I.c₀ + B) * (2 * Real.exp c) + B) ((√I.c₀ + B) * (4 * Real.exp c) + B) := by
  have hD := rowKernel_full_bound I.fine (c₀ := I.c₀) hc hB hO.root
  have hQ : KernelLe (fun Y x => I.fine.dist (I.fine.blockBase I.grid I.coarse Y) x)
      c (fun Y x => -I.ops.avg Y x) B B := by
    simpa only [Bg.KernelBound, norm_neg] using hO.avg
  have he : I.full = Sum.elim I.rows (fun Y x => -I.ops.avg Y x) := by
    funext h x
    cases h <;> rfl
  rw [he]
  exact kernel_row_sum I.fine rowSite (I.fine.blockBase I.grid I.coarse) id
    (A := I.rows) (B := fun Y x => -I.ops.avg Y x) (by positivity) hB hD hQ

theorem prec_kernel_bound (I : FormalInput G G') {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hO : I.ops.SmallOn I.grid I.fine I.coarse c B) :
    KernelLe I.fine.dist c I.prec
      (((√I.c₀ + B) * (4 * Real.exp c)) * ((√I.c₀ + B) * (2 * Real.exp c)) + B * B)
      (((√I.c₀ + B) * (4 * Real.exp c)) * ((√I.c₀ + B) * (2 * Real.exp c)) + B * B) := by
  have hD := rowKernel_full_bound I.fine (c₀ := I.c₀) hc hB hO.root
  obtain ⟨_, hD'⟩ := weighted_gram I.fine rowSite hc (by positivity) (by positivity) hD
  obtain ⟨_, hQ'⟩ := weighted_gram I.fine (I.fine.blockBase I.grid I.coarse) hc hB hB hO.avg
  exact kernel_add hD' hQ'

end SigmaModel.FormalBoundsEstimates
