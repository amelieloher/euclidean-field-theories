module

public import SigmaModel.Proofs.Count.TransferSmooth.BasisJets
public import SigmaModel.Proofs.Count.TransferSmooth.ScalarFold
public import SigmaModel.Proofs.Step.ChangeBounds.Affine
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! # Folding aligned and affine counterterms (L7005–L7015, L7071). -/

public section

namespace SigmaModel.CountTransfer

open Classical

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The aligned and two affine corrections of a plane smooth family. -/
@[expose] noncomputable def affineCorrection (R : Restoration ℂ n) (F : TermFamily ℂ n Lattice) :
    TermFamily ℂ n Lattice :=
  fun Y P E q => R.testValue (F Y P E) +
    ∑ μ : Fin 2, R.testSlope μ Y (F Y P E) * (axisSquare μ Y q : ℂ)

private abbrev FoldFiber (T : Periods G) (P : Finset G) (E : Finset (EdgeOf G)) :=
  {k : Finset Lattice × Finset (EdgeOf Lattice) //
    k.1.image T.proj = P ∧ k.2.image T.projEdge = E}

private theorem affine_fold_eq (R : Restoration ℂ n) (F : TermFamily ℂ n Lattice)
    (T : Periods G) (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hc : Summable (fun k : FoldFiber T P E => ‖R.testValue (F (T.lift Y) k.val.1 k.val.2)‖))
    (ha : ∀ μ : Fin 2, Summable (fun k : FoldFiber T P E =>
      ‖R.testSlope μ (T.lift Y) (F (T.lift Y) k.val.1 k.val.2)‖)) :
    Summable (fun k : FoldFiber T P E =>
        ‖affineCorrection R F (T.lift Y) k.val.1 k.val.2 (fun x => q (T.proj x))‖) ∧
      T.foldTerms (affineCorrection R F) Y P E q =
        (∑' k : FoldFiber T P E, R.testValue (F (T.lift Y) k.val.1 k.val.2)) +
        ∑ μ : Fin 2, (∑' k : FoldFiber T P E,
          R.testSlope μ (T.lift Y) (F (T.lift Y) k.val.1 k.val.2)) * axisSquareOn T μ Y q := by
  let c (k : FoldFiber T P E) := R.testValue (F (T.lift Y) k.val.1 k.val.2)
  let a (μ : Fin 2) (k : FoldFiber T P E) :=
    R.testSlope μ (T.lift Y) (F (T.lift Y) k.val.1 k.val.2)
  let f (μ : Fin 2) := axisSquareOn T μ Y q
  have hterm (k : FoldFiber T P E) :
      affineCorrection R F (T.lift Y) k.val.1 k.val.2 (fun x => q (T.proj x)) =
        c k + ∑ μ : Fin 2, a μ k * f μ := by
    unfold affineCorrection
    simp_rw [axisSquare_fold]
    rfl
  have hs (μ : Fin 2) : Summable (fun k : FoldFiber T P E => ‖a μ k * f μ‖) := by
    simp only [norm_mul]
    exact (ha μ).mul_right _
  have hs' : Summable (fun k : FoldFiber T P E => ‖c k‖ +
      ∑ μ : Fin 2, ‖a μ k * f μ‖) := hc.add (summable_sum fun μ _ => hs μ)
  refine ⟨hs'.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_, ?_⟩
  · rw [hterm]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
  · change (∑' k : FoldFiber T P E, affineCorrection R F (T.lift Y) k.val.1 k.val.2
      (fun x => q (T.proj x))) = _
    simp_rw [hterm]
    rw [hc.of_norm.tsum_add (summable_sum fun μ _ => (hs μ).of_norm)]
    rw [Summable.tsum_finsetSum (fun μ _ => (hs μ).of_norm)]
    simp_rw [tsum_mul_right]
    rfl

/-- The folded affine corrections have absolute fibres, smooth tested values and a bounded
weighted norm. The constant is uniform over every period at the fixed rotation scale. -/
theorem foldAffine_budget (n r : ℕ) (u : ℝ) (hu : 0 < u) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] (T : Periods G)
      (R : Restoration ℂ n) (F : TermFamily ℂ n Lattice) (p N : ℝ),
      R.u = u → 0 < R.M → 0 ≤ p →
      F.IsLocal Periods.plane r R.u → F.NormLe Periods.plane r R.M R.u p N →
      (∀ Y P E (q : Config G n), Summable (fun k : {k : Finset Lattice × Finset (EdgeOf Lattice) //
          k.1.image T.proj = P ∧ k.2.image T.projEdge = E} =>
          ‖affineCorrection R F (T.lift Y) k.val.1 k.val.2 (fun x => q (T.proj x))‖)) ∧
      (∀ Y P E q m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => T.foldTerms (affineCorrection R F) Y P E
          (rotateSpins A z q)) 0) ∧
      (T.foldTerms (affineCorrection R F)).NormLe T r R.M R.u p (C * N) := by
  obtain ⟨K, hK, hAxis⟩ := axisSquareOn_jet n r u hu
  let C := 1 + 2 * K / u ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro G _ T R F p N he hM hp hL hN
  have hu' : 0 < R.u := he ▸ hu
  obtain ⟨b, hb, hsum⟩ := hN
  let c (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :=
    R.testValue (F Y P E)
  let a (μ : Fin 2) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :=
    R.testSlope μ Y (F Y P E)
  have ht := ChangeBudget.term_tests R hr hu' F hL b hb
  obtain ⟨B, hc, hB⟩ := scalar_fold_budget T hM hp c b (fun Y P E => (ht Y P E).1) hsum
  have ha_sum (Y : Lattice) (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))) :
      ∑ k ∈ S, Real.exp (p * Periods.plane.load R.M k.1) *
        (b Y k.1 k.2 / u ^ 2) ≤ N / u ^ 2 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hsum Y S) (sq_nonneg u)
  have ha_b (μ : Fin 2) := scalar_fold_budget T hM hp (a μ)
    (fun Y P E => b Y P E / u ^ 2) (fun Y P E => by simpa [he] using (ht Y P E).2 μ) ha_sum
  choose A ha hA using ha_b
  have heq (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n) :=
    affine_fold_eq R F T Y P E q (hc Y P E).1 (fun μ => (ha μ Y P E).1)
  refine ⟨fun Y P E q => (heq Y P E q).1, ?_, ?_⟩
  · intro Y P E q m Z
    simp_rw [(heq Y P E _).2]
    exact contDiffAt_const.add (ContDiffAt.sum fun μ _ =>
      contDiffAt_const.mul (axisSquareOn_smooth T μ Y Z q))
  · refine ⟨fun Y P E => B Y P E + K * ∑ μ, A μ Y P E, ?_, ?_⟩
    · intro Y P E
      have hconst := Tools.jetLe_mono (Tools.jetLe_const
        (T := T) (r := r) (u := R.u) (o := Y) (E := E) (n := n)
          (∑' k : FoldFiber T P E, c (T.lift Y) k.val.1 k.val.2)) (hc Y P E).2
      have haxis (μ : Fin 2) : T.JetLe r R.u Y E (axisSquareOn (n := n) T μ Y) K := by
        rw [he]
        exact hAxis T μ Y E
      have hterm (μ : Fin 2) : T.JetLe r R.u Y E
          (fun q : Config G n => (∑' k : FoldFiber T P E, a μ (T.lift Y) k.val.1 k.val.2) *
            axisSquareOn T μ Y q) (K * A μ Y P E) := by
        apply Tools.jetLe_mono (Tools.jetLe_const_mul _ (haxis μ)
          (fun q _ m Z => axisSquareOn_smooth T μ Y Z q))
        rw [mul_comm K]
        exact mul_le_mul_of_nonneg_right (ha μ Y P E).2 hK.le
      have hj := Tools.jetLe_sum Finset.univ (fun μ _ => hterm μ)
        (fun μ _ q _ m Z => contDiffAt_const.mul (axisSquareOn_smooth T μ Y Z q))
      have h := Tools.jetLe_add hconst hj (fun _ _ _ _ => contDiffAt_const)
        (fun q _ m Z => ContDiffAt.sum fun μ _ =>
          contDiffAt_const.mul (axisSquareOn_smooth T μ Y Z q))
      rw [← Finset.mul_sum] at h
      exact Tools.jetLe_congr_test hu' h (fun q _ => (heq Y P E q).2.symm)
    · intro Y S
      simp only [mul_add, Finset.sum_add_distrib]
      calc
        _ ≤ N + K * (2 * (N / u ^ 2)) := by
          apply add_le_add (hB Y S)
          have hs : ∑ k ∈ S, Real.exp (p * T.load R.M k.1) * (K * ∑ μ, A μ Y k.1 k.2) =
              K * ∑ μ : Fin 2, ∑ k ∈ S,
                Real.exp (p * T.load R.M k.1) * A μ Y k.1 k.2 := by
            simp_rw [mul_left_comm _ K, Finset.mul_sum]
            rw [Finset.sum_comm]
          rw [hs]
          apply mul_le_mul_of_nonneg_left _ hK.le
          rw [show 2 * (N / u ^ 2) = ∑ _ : Fin 2, N / u ^ 2 by simp [nsmul_eq_mul]]
          exact Finset.sum_le_sum fun μ _ => hA μ Y S
        _ = _ := by dsimp [C]; ring

end SigmaModel.CountTransfer

