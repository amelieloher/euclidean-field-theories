module

public import SigmaModel.Proofs.Exp.WeightFactor.LinearJets
public import SigmaModel.Proofs.Bg.Gauss.Charts.Difference
import SigmaModel.Proofs.Bg.Gauss.Jets.Basic

/-! # Joint pointwise jet bounds and composition of nearby arguments (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore Bg Set

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The factorial jet norm is controlled by a common bound on each derivative. -/
theorem jetNorm_le_of_jetAt {r : ℕ} {f : E → V} {x : E} {B : ℝ}
    (h : JetAt r f x B) : jetNorm r f x ≤ (r+1)*B := by
  unfold jetNorm jetNormOver
  calc
    _ ≤ ∑ j ∈ Finset.range (r+1), B := by
      apply Finset.sum_le_sum
      intro j hj
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        (h.norm_le j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)
    _ = _ := by simp [nsmul_eq_mul]

/-- The pointwise derivative form of the factorial jet estimate. -/
theorem jetAt_of_jetNorm {r : ℕ} {f : E → V} {x : E} {B : ℝ}
    (hf : ContDiffAt ℝ r f x) (hB : jetNorm r f x ≤ B) :
    JetAt r f x ((r.factorial : ℝ)*B) := by
  refine ⟨hf, fun j hj => ?_⟩
  exact (Bg.ChartEstimates.derivativeLeJet hj f x).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

/-- The smallness bound is retained under a common smooth function on a compact convex domain.
The constant depends on the domain, readout and input jet bound only. -/
theorem compact_composition_difference [CompleteSpace W] (r : ℕ) (F : V → W)
    (S : Set V) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hF : ∀ y ∈ S, ContDiffAt ℝ (r+1 : ℕ) F y) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ (f g : E → V) (x : E) (t : ℝ),
      f x ∈ S → g x ∈ S → JetAt r f x B → JetAt r g x B →
      JetAt r (fun z => f z - g z) x t →
      JetAt r (fun z => F (f z) - F (g z)) x (L*t) := by
  obtain ⟨M,hM,hMF⟩ := JetAt.compact hS hF
  obtain ⟨C,hC,hC'⟩ := JetNormCompDifference.proof r
  let A := 1 + 4 * (r+1 : ℝ)*B
  let L := (r.factorial : ℝ)*C*((r+2 : ℝ)*M)*A^r*(r+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨L, by dsimp [L,A]; positivity, ?_⟩
  intro f g x t hfx hgx hf hg hfg
  have hb (y : V) (hy : y ∈ segment ℝ (f x) (g x)) :
      ContDiffAt ℝ (r+1 : ℕ) F y ∧ jetNorm (r+1) F y ≤ (r+2)*M := by
    have hy' := hconv.segment_subset hfx hgx hy
    refine ⟨hF y hy', ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      jetNorm_le_of_jetAt (hMF y hy')
  have hs : ContDiffAt ℝ r (fun z => F (f z) - F (g z)) x :=
    (((hF (f x) hfx).of_le (by exact_mod_cast Nat.le_succ r)).comp x hf.smooth).sub
      (((hF (g x) hgx).of_le (by exact_mod_cast Nat.le_succ r)).comp x hg.smooth)
  have ha (q : E → V) (hq : JetAt r q x B) :
      jetNorm r (fun z => q z - q x) x ≤ (r+1)*(2*B) := by
    have hqx : ‖q x‖ ≤ B := by simpa [norm_iteratedFDeriv_zero] using hq.norm_le 0 (by omega)
    exact (jetNorm_le_of_jetAt (hq.sub ((JetAt.const r (q x) x).mono hqx))).trans_eq
      (by ring)
  have ha' : 1 + jetNorm r (fun u => f u - f x) x +
      jetNorm r (fun u => g u - g x) x ≤ A := by
    dsimp [A]
    linarith [ha f hf,ha g hg]
  have h0 : 0 ≤ 1 + jetNorm r (fun u => f u - f x) x +
      jetNorm r (fun u => g u - g x) x := by
    linarith [JetNormNonneg.proof r (fun u => f u - f x) x,
      JetNormNonneg.proof r (fun u => g u - g x) x]
  have H := hC' F f g x ((r+2)*M) hf.smooth hg.smooth hb
  have hd : jetNorm r (fun z => F (f z) - F (g z)) x ≤
      C*((r+2)*M)*A^r*((r+1)*t) := by
    refine H.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 ha' r)
      (by positivity)) (jetNorm_le_of_jetAt hfg)
      (JetNormNonneg.proof _ _ _) (by positivity)
  refine (jetAt_of_jetNorm hs hd).mono ?_
  dsimp [L]
  exact le_of_eq (by ring)

end SigmaModel.WeightFactor
