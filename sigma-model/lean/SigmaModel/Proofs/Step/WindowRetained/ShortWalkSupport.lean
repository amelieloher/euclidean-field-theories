module

public import SigmaModel.Proofs.Exp.MatrixTerms.Counts
public import SigmaModel.Proofs.Exp.Marginals.Buffers
public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Ordinary matrix walks of retained orders cannot leave a short buffer of their
origin, LowWindowRetainedBound, L2036–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpMatrixTerms ExpMarginals

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Summing the lengths of consecutive short links bounds the distance to every
vertex of the path. -/
theorem short_walk_distance {k : ℕ} (v : Fin (k + 1) → G) (t : ℝ)
    (hv : ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ t) (i : Fin (k + 1)) :
    X.T.dist (v 0) (v i) ≤ (i.val : ℝ) * t := by
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul]
    simpa [euclNorm] using (ObsTorus.dist_le X.T (x := v 0) (y := v 0) (z := 0) (by simp))
  | succ i ih =>
    have hi := hv i
    refine (Tools.dist_triangle X.T (v 0) (v i.castSucc) (v i.succ)).trans ?_
    calc
      _ ≤ (i.val : ℝ) * t + t := add_le_add ih hi
      _ = _ := by simp; ring

/-- A nonzero retained walk count with at most five links requires its label
support to lie in the 22-M buffer of its origin. -/
theorem short_walk_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {k : ℕ} (hk : k ≤ 5)
    (o : G') (P : Finset G') (j : Fin 3) (hcount : walkCount X k o P ≠ 0) :
    X.supp (.term (.mat j) o P 0) ⊆ wide X.g X.T' X.M 22 {o} := by
  obtain ⟨v,hv⟩ := walkCount_witness X hcount
  have hstart : ((v 0 : X.sites P) : G) ∈ X.sites {o} := by
    apply (sites_mem X hg hc _ _).mpr
    simpa using hv.1
  have hv' (i : Fin (k + 1)) :
      ((v i : X.sites P) : G) ∈ X.sites (wide X.g X.T' X.M 1 {o}) := by
    apply local_site X hg hc hM Finset.Subset.rfl hstart
    apply site_close X.T
    have hdist := short_walk_distance X (fun i => (v i : G)) X.range hv.2.2 i
    have hi : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
    exact hdist.trans (by
      nlinarith only [mul_le_mul hi (ExpMarginals.range_le X) (by positivity : 0 ≤ (X.range : ℝ))
        (by norm_num : (0 : ℝ) ≤ 5), Nat.cast_nonneg (α := ℝ) X.M])
  have hP : P ⊆ wide X.g X.T' X.M 1 {o} := by
    intro y hy
    rw [← hv.2.1] at hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (sites_mem X hg hc _ _).mp (hv' i)
  have hw : insert o P ⊆ wide X.g X.T' X.M 1 {o} := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact IntegralBase.wide_place_subset X.g X.T' X.M (by norm_num) _ (mem_singleton_self _)
    · exact hP hy
  have hside : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hchain : (1 : ℝ) * X.M / X.g.side + 3 + (20 * X.M / X.g.side + 3) ≤
      22 * X.M / X.g.side + 3 := by
    field_simp
    linarith
  intro y hy
  simp only [StepOn.supp, StepLabel.IsMark, StepOn.place] at hy
  obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hy
  exact IntegralBase.wide_chain X.g X.T' X.M hchain (hw hz)
    (mem_biUnion.mpr ⟨z,mem_singleton_self _,by simpa using hyz⟩)

end SigmaModel.WindowRetained
