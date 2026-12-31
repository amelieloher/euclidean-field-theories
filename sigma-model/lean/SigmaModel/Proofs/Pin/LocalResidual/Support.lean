module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Lift.Chords.Weights
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Logarithmic support counting for the sources of L4567. -/

public section

open scoped ENNReal Matrix
namespace SigmaModel.PinLocalResidual

open Tools

noncomputable section

open Classical in
@[expose] def sourceSupport {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain)
    (i : ℕ) (x : X.Grp i) : Finset (PinSource (X.Grp (i+1)) n) :=
  let U := X.liftBlocks D.grid i x (Real.log D.strength ^ 22) ×ˢ
    (Finset.univ : Finset (Bg.RotPlane n))
  U.disjSum (U ×ˢ U)

open Classical in
@[expose] def inputSupport (X : TorusChain) (i : ℕ) (s : ℝ) (x : X.Grp i) : Finset (X.Grp i) :=
  Finset.univ.filter fun y => (X.per i).dist x y ≤ s ^ 13

open Classical in
theorem inputSupport_card :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : TorusChain) (i : ℕ) (s : ℝ),
      1 ≤ s → ∀ x, ((inputSupport X i s x).card : ℝ) ≤ C*s^26 := by
  obtain ⟨K,hK,hcard⟩ := TorusSiteDist.proof
  refine ⟨4*K, by positivity, ?_⟩
  intro X i s hs x
  have h := (hcard _ (X.per i)).growth x (s^13) (inputSupport X i s x) (by positivity)
    (fun y hy => by
      rw [Tools.dist_symm]
      exact (Finset.mem_filter.mp hy).2)
  refine h.trans ?_
  calc
    _ ≤ K * (2*s^13)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ hs (n := 13)]) _) hK.le
    _ = _ := by ring

open Classical in
theorem sourceSupport_card (n L : ℕ) [NeZero L] :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : LiftStepData n L) (X : TorusChain) (i : ℕ),
      D.grid.IsLawful → D.grid.side = L → (X.per i).IsCoarse D.grid (X.per (i+1)) →
      1 ≤ Real.log D.strength → ∀ x,
      ((sourceSupport D X i x).card : ℝ) ≤ C * Real.log D.strength ^ 88 := by
  obtain ⟨K,hK,hcard⟩ := TorusSiteDist.proof
  let C := 9*K*(Fintype.card (Bg.RotPlane n)+1)
  have hC : 0 < C := by positivity
  refine ⟨C+C^2,by positivity,?_⟩
  intro D X i hg hL hc hs x
  let s := Real.log D.strength
  let U := X.liftBlocks D.grid i x (s^22)
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hU : (U.card:ℝ) ≤ K*(1+(s^22+1))^2 := by
    apply (hcard _ (X.per (i+1))).growth ((X.per i).blockOf D.grid (X.per (i+1)) x)
      _ U (by positivity)
    intro Y hY
    have hh : X.liftParentDist D.grid i x Y ≤ s^22 := (Finset.mem_filter.mp hY).2
    have hd := LiftChordProof.parentDist_lower X hg i hc x Y
    rw [hL] at hd
    let t := (X.per (i+1)).dist ((X.per i).blockOf D.grid (X.per (i+1)) x) Y
    rw [Tools.dist_symm]
    change t ≤ _
    by_cases h : 0 ≤ t - 1
    · nlinarith [mul_le_mul_of_nonneg_left hL' h]
    · linarith [one_le_pow₀ hs (n := 22)]
  have hU' : (U.card:ℝ) ≤ 9*K*s^44 := calc
    _ ≤ K * (3*s^22)^2 := hU.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ hs (n := 22)]) _) hK.le)
    _ = _ := by ring
  let N := (U.card:ℝ)*Fintype.card (Bg.RotPlane n)
  have hN : N ≤ C*s^44 := by
    calc
      _ ≤ 9*K*s^44*Fintype.card (Bg.RotPlane n) :=
        mul_le_mul_of_nonneg_right hU' (by positivity)
      _ ≤ _ := by dsimp [C]; nlinarith [show 0 ≤ 9*K*s^44 by positivity]
  have hN0 : 0 ≤ N := by positivity
  change ((sourceSupport D X i x).card:ℝ) ≤ _
  have he : ((sourceSupport D X i x).card:ℝ) = N+N^2 := by
    simp only [sourceSupport, Finset.card_disjSum, Finset.card_product, Finset.card_univ,
      Nat.cast_add, Nat.cast_mul, N, U, s]
    ring
  rw [he]
  calc
    _ ≤ C*s^44+(C*s^44)^2 := add_le_add hN (pow_le_pow_left₀ hN0 hN _)
    _ ≤ C*s^88+C^2*s^88 := by
      rw [mul_pow, ← pow_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) hC.le)
        le_rfl
    _ = _ := by ring

end
end SigmaModel.PinLocalResidual
