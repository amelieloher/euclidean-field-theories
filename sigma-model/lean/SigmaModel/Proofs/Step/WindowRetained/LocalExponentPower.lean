module

public import SigmaModel.Proofs.Step.WindowRetained.LocalPhysicalBudget
public import SigmaModel.Proofs.Step.WindowRetained.PowerBudget

/-! A polynomial majorant for the retained local exponent on the active chart,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore Finset

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B : Finset G') (V : D → Config G' n)
  (q : D → Config G n) (a : D) (T R : ℝ)

/-- A common bound on cardinalities and on the strength bounds the scalar local sums.
The power of the scale is independent of the site count. -/
theorem local_exponent_majorant (hT : 65540 ≤ T) (hR : 0 ≤ R)
    (he : ((X.edges B).card : ℝ) ≤ T) (hb : (B.card : ℝ) ≤ T)
    (hf : ((X.T'.bondsIn B).card : ℝ) ≤ T)
    (hp : ((X.T'.plaquettesIn B).card : ℝ) ≤ T)
    (hz : ((X.free B ∅).card : ℝ) ≤ T)
    (hstrength : |X.b| ≤ T)
    (hw : ∀ e o, |endWeight X.g X.T X.T' e o| ≤ 1)
    (hw' : ∀ e o, |coarseEndWeight X.T' e o| ≤ 1)
    (hw'' : ∀ y o, |cornerWeight X.T' y o| ≤ 1)
    (h : LocalPhysicalInputs X B V q a T R) (o : G') :
    LiftFlatScore.JetAt 8 (fun t => X.locExp ⟨B,∅,V t,q t⟩ o) a
      (T ^ 8 * (1 + R) ^ 2) := by
  have hT₀ : 0 ≤ T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have h := local_physical_budget X B V q a T R hT₀ hR h o
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
  let S := T ^ 4 * (1 + R) ^ 2
  have hs₀ : 0 ≤ S := by dsimp [S]; positivity
  have hs : _ := h
  have hS : LocalPathBudget X B V q a S o := by
    have hle : 3 * 2 ^ 8 * (2 * R) ^ 2 / 2 +
      2 * 2 ^ 8 * R * (2 * (X.edges B).card * T * R + B.card * T * R + R) +
      2 ^ 8 * R * (R + (2 * (X.edges B).card + B.card) * T * R +
        (2 * (X.T'.bondsIn B).card + (X.T'.plaquettesIn B).card) * T * R) +
      2 * (2 ^ 8 * R ^ 2 / 2) + R ≤ S := by
      calc
        _ ≤ 3 * 2 ^ 8 * (2 * R) ^ 2 / 2 +
            2 * 2 ^ 8 * R * (2 * T * T * R + T * T * R + R) +
            2 ^ 8 * R * (R + (2 * T + T) * T * R + (2 * T + T) * T * R) +
            2 * (2 ^ 8 * R ^ 2 / 2) + R := by gcongr
        _ ≤ 4096 * (1 + T ^ 2) * (1 + R) ^ 2 := by
          nlinarith [sq_nonneg R, mul_nonneg (sq_nonneg T) (sq_nonneg R),
            mul_nonneg (sq_nonneg T) hR]
        _ ≤ S := by
          have hh : 4096 * (1 + T ^ 2) ≤ T ^ 4 := by
            have hT₂ : 1 ≤ T ^ 2 := one_le_pow₀ hT₁
            nlinarith only [hT₂, mul_nonneg (show 0 ≤ T ^ 2 - 8192 by nlinarith [hT])
              (sq_nonneg T)]
          exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    exact ⟨fun e he hw i => (hs.fine e he hw i).mono hle,
      fun h => (hs.block h).mono hle,fun f hf => (hs.bond f hf).mono hle,
      fun y hy => (hs.plaquette y hy).mono hle,fun x hx ho => (hs.area x hx ho).mono hle⟩
  have H := local_exp_path_jet X B V q a S o hS
  have hfine : ∑ e ∈ X.edges B, |endWeight X.g X.T X.T' e o| ≤ T := by
    refine (sum_le_sum (fun e _ => hw e o)).trans ?_
    simpa using he
  have hcoarse : ∑ f : X.T'.bondsIn B, |coarseEndWeight X.T' f.1 o| ≤ T := by
    refine (sum_le_sum (s := (univ : Finset (X.T'.bondsIn B))) (fun f _ => hw' f.1 o)).trans ?_
    simpa using hf
  have hplaquette : ∑ y : X.T'.plaquettesIn B, |cornerWeight X.T' y.1 o| ≤ T := by
    refine (sum_le_sum (s := (univ : Finset (X.T'.plaquettesIn B))) (fun y _ => hw'' y.1
        o)).trans ?_
    simpa using hp
  apply H.mono
  have hblock : ((B.filter (· = o)).card : ℝ) ≤ T :=
    (show ((B.filter (· = o)).card : ℝ) ≤ B.card by
      exact_mod_cast card_filter_le B (· = o)).trans hb
  have hfree : (((X.free B ∅).filter (fun y => X.T.blockOf X.g X.T' y = o)).card : ℝ) ≤ T :=
    (show (((X.free B ∅).filter (fun y => X.T.blockOf X.g X.T' y = o)).card : ℝ) ≤
      (X.free B ∅).card by exact_mod_cast card_filter_le (X.free B ∅) _).trans hz
  calc
    _ ≤ T * (2 * T + T + T + T) * S + T * S := by gcongr
    _ = (5 * T ^ 2 + T) * S := by ring
    _ ≤ T ^ 4 * S := by
      apply mul_le_mul_of_nonneg_right _ hs₀
      have hT₂ : T ≤ T ^ 2 := le_self_pow₀ hT₁ (by norm_num)
      nlinarith only [hT₂,mul_nonneg (show 0 ≤ T ^ 2 - 6 by nlinarith [hT]) (sq_nonneg T)]
    _ = _ := by dsimp [S]; rw [show (8 : ℕ) = 4 + 4 by decide,pow_add]; ring

end SigmaModel.WindowRetained
