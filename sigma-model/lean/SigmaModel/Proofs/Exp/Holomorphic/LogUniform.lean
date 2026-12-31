module

public import SigmaModel.Proofs.Exp.Holomorphic.LogBounds

/-! Uniform step thresholds for the absolute log series at L1721–L1739 and L7030.
The multipliers and choice of thresholds are those in Statements/Exp/Assembly.lean. -/

public section

namespace SigmaModel.HolomorphicOutputAux

open Bg.Polymer
open scoped Classical

private theorem constant_bound_mono {n : ℕ}
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

/-- The absolute tuple and join estimates use a common numerical bound across regular inputs. -/
theorem logDomain_uniform (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hB : SelectionBound.Stmt) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ _ _ _ X => LogDomain X.selections X.T' X.u' := by
  obtain ⟨sT, hsT, hT⟩ := LogTupleBounds.proof 0 le_rfl
  obtain ⟨sJ, hsJ, hJ⟩ := LogJoinBounds.proof 0 le_rfl
  choose CT NT hCT hT using hT
  choose CJ NJ hCJ hJ using hJ
  let s := max sT sJ
  let C : ℕ → ℝ := fun m => ∑ r ∈ Finset.range 9, (CT r m + CJ r m)
  let N : ℕ → ℕ := fun m => ∑ r ∈ Finset.range 9, (NT r m + NJ r m)
  have hC : ∀ r ≤ 8, ∀ m, CT r m ≤ C m ∧ CJ r m ≤ C m := by
    intro r hr m
    have h := Finset.single_le_sum (f := fun r => CT r m + CJ r m)
      (fun i _ => by linarith [hCT i m, hCJ i m]) (Finset.mem_range.2 (by omega : r < 9))
    change CT r m + CJ r m ≤ C m at h
    constructor <;> linarith [hCT r m, hCJ r m]
  have hN : ∀ r ≤ 8, ∀ m, NT r m ≤ N m ∧ NJ r m ≤ N m := by
    intro r hr m
    have h := Finset.single_le_sum (f := fun r => NT r m + NJ r m)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : r < 9))
    change NT r m + NJ r m ≤ N m at h
    constructor <;> omega
  let D : ℕ → ℕ := fun m => m + N m + 1
  have h := (hB n Cl s hn hCl (hsT.trans (le_max_left _ _))).atAccuracy 11
  have h' : ForDiskSteps n Cl (fun _ _ _ _ _ X =>
      X.selections.IsLocal X.T' X.u' → LogDomain X.selections X.T' X.u') := by
    refine h.step hS hn D (fun m => m) (fun m K => 4 * C m * K ^ 2)
      (fun _ K => K) (fun _ _ h => h) ?_
    intro m K X₀ hK hLg hB 𝕜 _ G G' _ _ X r δ κ he hreg hlocal
    subst X₀
    obtain ⟨a, ha, hb⟩ := hB 𝕜 G G' X r δ κ rfl hreg
    have hX : 1 ≤ X.big := hLg.normal.big
    have hXp : 0 < X.big := zero_lt_one.trans_le hX
    have hC1 : 1 ≤ C m := (hCT 0 m).trans (hC 0 (by norm_num) m).1
    have hbpos : 0 < X.b := zero_lt_one.trans_le hLg.normal.strength
    have he : 0 < X.eps := by unfold StepData.eps; positivity
    have hy : X.eps * X.big ^ D m ≤ 1 := by
      have h := hLg.small
      rw [mul_assoc, ← mul_comm X.eps] at h
      exact (le_mul_of_one_le_left (by positivity) (le_max_left _ _)).trans h
    have hsite := siteLe_expMult hb hK hX he (D := D m) (by dsimp [D]; omega) hy
    have hbig : 4 * C m * K ^ 2 ≤ X.big := by
      have h := (le_max_right 1 (4 * C m * K ^ 2)).trans hLg.range.1
      unfold StepData.big
      linarith [hLg.one_le_p]
    have hsmall : C m * K * X.big ^ N m * (4 * K / X.big ^ D m) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      calc
        _ = X.big ^ N m * (4 * C m * K ^ 2) := by ring
        _ ≤ X.big ^ N m * X.big := mul_le_mul_of_nonneg_left hbig (by positivity)
        _ = X.big ^ (N m + 1) := (pow_succ _ _).symm
        _ ≤ X.big ^ D m := pow_le_pow_right₀ hX (by dsimp [D]; omega)
    have hε : 0 ≤ 4 * K / X.big ^ D m := by positivity
    have hsmall' (c : ℝ) (q : ℕ) (hc : 1 ≤ c) (hc' : c ≤ C m) (hq : q ≤ N m) :
        c * K * X.big ^ q * (4 * K / X.big ^ D m) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hε) hsmall
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc' (by linarith))
        (pow_le_pow_right₀ hX hq) (by positivity) (by positivity)
    have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
    have hM : 1 ≤ X.M' := by
      have hh := (le_max_left 1 (4 * C m * K ^ 2)).trans hLg.range.2
      exact_mod_cast hh
    have hMX : (X.M' : ℝ) ≤ X.big := by
      have h : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hLg.ratioM.1
      unfold StepData.big
      linarith [hLg.one_le_p]
    have : Countable G := X.T.countable
    have : Countable G' := X.T'.countable
    let t : StepLabel G G' → ℝ := expMult (X.eps * X.big ^ D m) X.eps X.p
    have he1 : X.eps ≤ 1 := by
      unfold StepData.eps
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hLg.normal.strength)
    have ht : ∀ l, 1 ≤ t l := one_le_expMult (by positivity) hy he he1
    have hta : ∀ l, 0 ≤ t l * a l := fun l => mul_nonneg (zero_le_one.trans (ht l)) (ha.nonneg l)
    have hst := hsite.mono (le_max_left sT sJ) (fun _ => le_rfl) hta le_rfl
    have hsj := hsite.mono (le_max_right sT sJ) (fun _ => le_rfl) hta le_rfl
    have hsmT := hsmall' _ _ (hCT r m) (hC r hreg.order m).1 (hN r hreg.order m).1
    have hsmJ := hsmall' _ _ (hCJ r m) (hC r hreg.order m).2 (hN r hreg.order m).2
    obtain ⟨W, hw, hj, hsum, _, _⟩ := hT r m 𝕜 n G' (StepLabel G G') X.selections
      X.T' X.u' X.M' K X.big (4 * K / X.big ^ D m) a t
      hlocal hu hM hMX hK ha ht hst hε hsmT
    obtain ⟨W', hw', hv', hsite', _⟩ := hJ r m 𝕜 n G' (StepLabel G G') X.selections
      X.T' X.u' X.M' K X.big (4 * K / X.big ^ D m) a t
      hlocal hu hM hMX hK ha ht hsj hε hsmJ
    exact ⟨tuple_subsum hu W hw hj hsum hsmT, cover_subsum hlocal W' hw' hv' hsite' hsmJ⟩
  refine ((h'.and (by omega : 2 ≤ n) (hL n Cl hn hCl)
    (constant_bound_mono _) (constant_bound_mono _)).mono (by omega : 2 ≤ n)) ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ he hreg
  have ⟨h1, h2⟩ := h 𝕜 G G' X r δ κ he hreg
  exact h1 h2

end SigmaModel.HolomorphicOutputAux
