module

public import YMFlow.M1.Proofs.PolyZero.Fine
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Compare
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# PolyZero, helper: `Σ_{e'}|Γ^Λ(e,e')| ≤ C` and `Σ_f |J^Λ(e,f)| ≤ C`

Statement 6.1 puts `K̃_m` in the class (e.class); Statement 4.9(vi) for `K̃_m` bounds `Γ^Λ` and `J^Λ`
by `C e^{-c |·|}` on every pair of tori, and the sums of `e^{-c|·|}` over the links are bounded
uniformly in the side (`sum_exp_link`, `sum_exp_coarse`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem sum_free_le {L : ℕ+} (b : ℕ) (g : Link (Torus L) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x : FreeT b L, g x.1 ≤ ∑ x, g x := by
  classical
  have : ∑ x : FreeT b L, g x.1 = ∑ x ∈ Finset.univ.filter (fun x => ¬ inTreeT b x), g x :=
    (Finset.sum_subtype _ (by simp) g).symm
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hg x

theorem gamma_jmap_sums (hF : Fluctuation.Stmt N ε K) (hK : KForm.Stmt N ε K) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e : Link (Torus (F.side m))),
      (∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1| ≤ C₁) ∧
      ∑ f : Link (Torus (F.side (m + 1))),
        |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f| ≤ C₁ := by
  obtain ⟨η₀, ν₀, hη, hη1, hν, hKF⟩ := hK
  obtain ⟨c, C, hc, hBody⟩ := hF η₀ ν₀ hη hη1 hν
  refine ⟨max C 0 * cs c, mul_nonneg (le_max_right _ _) (cs_nonneg c), fun F m hm1 e => ?_⟩
  have hVI := (hBody _ (hKF F m hm1.prev).1).2.2.2.2.2 (F.side (m + 1)) (F.side m) (F.side_succ hm1)
  obtain ⟨-, -, -, -, -, -, -, -, hG, hJ, -⟩ := hVI
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC' : C ≤ max C 0 := le_max_left _ _
  constructor
  · calc ∑ e' : FreeT K.b (F.side m), |F.GammaL m hm1 e e'.1|
        ≤ ∑ e' : Link (Torus (F.side m)), |F.GammaL m hm1 e e'| :=
          sum_free_le K.b _ fun _ => abs_nonneg _
      _ ≤ ∑ e' : Link (Torus (F.side m)), max C 0 * Real.exp (-c * (pdist e.1 e'.1 : ℝ)) := by
          refine Finset.sum_le_sum fun e' _ => ?_
          have := hG e e'
          rw [neg_mul]
          exact this.trans (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le)
      _ ≤ max C 0 * cs c := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hC
          calc ∑ e' : Link (Torus (F.side m)), Real.exp (-c * (pdist e.1 e'.1 : ℝ))
              = ∑ e' : Link (Torus (F.side m)), Real.exp (-c * (pdist e'.1 e.1 : ℝ)) :=
                Finset.sum_congr rfl fun _ _ => by rw [Lib.LatticeSym.pdist_comm]
            _ ≤ cs c := sum_exp_link hc e.1
  · calc ∑ f : Link (Torus (F.side (m + 1))),
          |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f|
        ≤ ∑ f : Link (Torus (F.side (m + 1))),
            max C 0 * Real.exp (-c * (pdist e.1 (coarsePt (F.side_succ hm1) f.1) : ℝ)) := by
          refine Finset.sum_le_sum fun f _ => ?_
          have := hJ e f
          rw [neg_mul]
          exact this.trans (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le)
      _ ≤ max C 0 * cs c := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_exp_coarse (F.side_succ hm1) hc e.1) hC

end YMFlow.M1.PolyZero
