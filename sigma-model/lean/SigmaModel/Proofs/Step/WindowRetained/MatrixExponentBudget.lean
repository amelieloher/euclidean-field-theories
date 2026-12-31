module

public import SigmaModel.Proofs.Step.WindowRetained.MatrixInputs
public import SigmaModel.Proofs.Exp.Marginals.Buffers

/-! Common polynomial envelope of every ordinary retained matrix exponent,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore ExpMatrixTerms

variable {G G' D : Type} [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn ℝ n G G') (B : Finset G') (V : D → Config G' n)
  (q : D → Config G n) (a : D)

local notation "st" => (fun t => StepState.mk B ∅ (V t) (q t))

/-- The retained matrix coefficients are bounded by their finite walk counts,
with a polynomial constant depending on the link-jet budget. -/
theorem matrix_exp_budget (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (j : Fin 2) (o : G') (P : Finset G') (K R : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hA : ∀ x y, |X.prec x y| ≤ K)
    (hC : ∀ x y, |X.covK B ∅ x y| ≤ K)
    (hzeroA : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0)
    (hzeroC : ∀ x y, X.range < X.T.dist x y → X.covK B ∅ x y = 0)
    (hSym : ∀ x y, X.T.dist x y = X.T.dist y x)
    (hp : ∀ x ∈ X.free B ∅, LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) x : Amb n)) a R)
    (hz : ∀ x ∈ X.free B ∅, LiftFlatScore.JetAt 8 (fun t => X.coord (V t) (q t) x) a R)
    (hm : ∀ x ∈ X.free B ∅, LiftFlatScore.JetAt 8 (fun t => X.mu (st t) x) a R) :
    let S := (2 ^ 8 * (1 + 2 ^ 16)) * K * R ^ 4;
    LiftFlatScore.JetAt 8 (fun t => X.matExp (st t) j.castSucc o P) a
      (5 ^ 8 * (1 + |X.b|) * S ^ 5 *
        (walkCount X (2*(j.val+1)) o P + walkCount X (2*j.val+3) o P)) := by
  intro S
  let s := st a
  have hS : 1 ≤ S := by
    dsimp [S]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hK) (one_le_pow₀ hR)
  have hfree (x : G) (hx : x ∈ X.freeIn s P) : x ∈ X.free B ∅ :=
    (Finset.mem_inter.mp hx).1
  have hlink (x y : G) (hx : x ∈ X.freeIn s P) (hy : y ∈ X.freeIn s P) :=
    retained_links_path_jet X s V q a P K R hK hR (fun x _ y _ => hA x y)
      (fun x _ y _ => hC x y) (fun x hx => hp x (hfree x hx))
      (fun t => X.coord (V t) (q t)) (fun x hx => hz x (hfree x hx)) j.val x hx y hy
  have hlink' (x y : G) (hx : x ∈ X.freeIn s P) (hy : y ∈ X.freeIn s P) :=
    retained_links_path_jet X s V q a P K R hK hR (fun x _ y _ => hA x y)
      (fun x _ y _ => hC x y) (fun x hx => hp x (hfree x hx))
      (fun t => X.mu (st t)) (fun x hx => hm x (hfree x hx)) j.val x hx y hy
  have H := matrix_degree_path_jet X s hg hc V q a j.val o P S
    (zero_le_one.trans hS) (fun t x y hxy =>
      ⟨(retained_links_zero X (st t) hzeroA hzeroC hSym j.val (X.coord (V t) (q t))
        x y hxy).1,
      (retained_links_zero X (st t) hzeroA hzeroC hSym j.val (X.coord (V t) (q t))
        x y hxy).2,
      (retained_links_zero X (st t) hzeroA hzeroC hSym j.val (X.mu (st t)) x y hxy).2⟩)
    (fun x hx y hy i => (hlink x y hx hy).1 i)
    (fun x hx y hy i => ⟨(hlink x y hx hy).2 i,(hlink' x y hx hy).2 i⟩)
  have he : (fun t => X.matExp (st t) j.castSucc o P) =
      fun t => matDegree X (st t) j.val o P := by
    funext t
    have hj : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
    simp [StepOn.matExp,matDegree,hj]
  rw [he]
  apply H.mono
  have h₁ : 2*(j.val+1) ≤ 5 := by omega
  have h₂ : 2*j.val+3 ≤ 5 := by omega
  have hc₁ := walkCount_nonneg X (2*(j.val+1)) o P
  have hc₂ := walkCount_nonneg X (2*j.val+3) o P
  have hfac : 1 ≤ 1 + |X.b| := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 2 * |X.b / 2| ≤ 1 + |X.b| := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  rw [mul_add (5^8 * (1 + |X.b|) * S^5)]
  apply add_le_add
  · calc
      _ ≤ 5^8 * S^5 * walkCount X (2*(j.val+1)) o P := by
        gcongr
        exact_mod_cast (max_le (by decide) h₁)
      _ ≤ _ := by
        calc
          _ ≤ (1+|X.b|) * (5^8 * S^5 * walkCount X (2*(j.val+1)) o P) :=
            le_mul_of_one_le_left (by positivity) hfac
          _ = _ := by ring
  · calc
      _ ≤ (1+|X.b|) * 5^8 * S^5 * walkCount X (2*j.val+3) o P := by
        gcongr
        exact_mod_cast (max_le (by decide) h₂)
      _ = _ := by ring

end SigmaModel.WindowRetained
