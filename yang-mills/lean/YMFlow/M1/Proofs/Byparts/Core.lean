module

public import YMFlow.M1.Proofs.Byparts.Total
public import YMFlow.M1.Proofs.Byparts.Asymp
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.OneStep.OneStep06

/-!
# Byparts, helper: the bound for one setting

With `T = {e' : |e - e'| ≤ ℓ⁵}` and `R_f = ⌈2ℓ⁵⌉`: the near links are in `bY` with the margins of
`near_link`, the far links have the a priori bound `Fb(P + 1)`, and `final_bound` applies.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The radius `R_f = ⌈2ℓ⁵⌉` and the margin `R' = (R_Y - 1)b - R_f`. -/
def Rf (_S : EventSetting F m hm1 c₁ χ₀ D) : ℕ := ⌈2 * Real.log (F.βs m) ^ 5⌉₊

def Rp : ℝ := (((S.RY - 1) * K.b : ℕ) : ℝ) - Rf S

theorem geom_nat (hL1 : 1 ≤ Real.log (F.βs m))
    (hR6 : 4 * (K.R₀ : ℝ) + 4 * Real.log (F.βs m) ^ 5 + 5 ≤ Real.log (F.βs m) ^ 6) :
    2 * K.R₀ + Rf S + 1 ≤ S.RY ∧ Rf S ≤ (S.RY - 1) * K.b ∧ Rlow (Real.log (F.βs m)) ≤ Rp S := by
  have hRf : (Rf S : ℝ) < 2 * Real.log (F.βs m) ^ 5 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hRY := S.RY_lo
  have h1 : ((2 * K.R₀ + Rf S + 1 : ℕ) : ℝ) ≤ S.RY := by push_cast; linarith
  have h1' : 2 * K.R₀ + Rf S + 1 ≤ S.RY := by exact_mod_cast h1
  have hb := K.three_le_b
  have h2 : S.RY - 1 ≤ (S.RY - 1) * K.b := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨h1', by omega, ?_⟩
  have h3 : ((S.RY - 1 : ℕ) : ℝ) ≤ (((S.RY - 1) * K.b : ℕ) : ℝ) := by exact_mod_cast h2
  have h4 : ((S.RY - 1 : ℕ) : ℝ) = S.RY - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  unfold Rp Rlow
  linarith

theorem Rp_nonneg (hL1 : 1 ≤ Real.log (F.βs m))
    (hR6 : 4 * (K.R₀ : ℝ) + 4 * Real.log (F.βs m) ^ 5 + 5 ≤ Real.log (F.βs m) ^ 6) :
    0 ≤ Rp S := by
  have := (geom_nat S hL1 hR6).2.1
  unfold Rp
  have : (Rf S : ℝ) ≤ (((S.RY - 1) * K.b : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- The near link set. -/
def Tn (_S : EventSetting F m hm1 c₁ χ₀ D) (e : FreeT K.b (F.side m)) :
    Finset (FreeT K.b (F.side m)) :=
  Finset.univ.filter fun e' => (ldist e.1 e'.1 : ℝ) ≤ Real.log (F.βs m) ^ 5

theorem near_props (hL1 : 1 ≤ Real.log (F.βs m))
    (hR6 : 4 * (K.R₀ : ℝ) + 4 * Real.log (F.βs m) ^ 5 + 5 ≤ Real.log (F.βs m) ^ 6)
    (e : FreeT K.b (F.side m))
    (he : (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Real.log (F.βs m) ^ 5)
    (e' : FreeT K.b (F.side m)) (he' : e' ∈ Tn S e) :
    pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf S ∧
      LinkOfCellsT (F.side_succ hm1) S.o S.RY e'.1 ∧
      ∀ f, ¬ LinkOfCellsT (F.side_succ hm1) S.o S.RY f → Rp S ≤ (ldist e'.1 f : ℝ) := by
  obtain ⟨_, h2, _⟩ := geom_nat S hL1 hR6
  have hd : (ldist e.1 e'.1 : ℝ) ≤ Real.log (F.βs m) ^ 5 := (Finset.mem_filter.1 he').2
  have hp : pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf S := by
    have h3 := Lib.LatticeSym.pdist_triangle_Realise e'.1.1 e.1.1 (coarsePt (F.side_succ hm1) S.o)
    rw [Lib.LatticeSym.pdist_comm e'.1.1 e.1.1] at h3
    have h4 : ((pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) : ℕ) : ℝ) ≤
        2 * Real.log (F.βs m) ^ 5 := by
      have : ((pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) : ℕ) : ℝ) ≤
          (ldist e.1 e'.1 : ℝ) + pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) := by
        unfold ldist; exact_mod_cast h3
      linarith
    exact_mod_cast h4.trans (Nat.le_ceil _)
  have hg := Lib.OneStep.near_geom (F.side_succ hm1) (by have := K.three_le_b; omega) S.o S.RY_pos h2 e'.1 hp
  exact ⟨hp, hg.1, hg.2⟩

end YMFlow.M1.Byparts
