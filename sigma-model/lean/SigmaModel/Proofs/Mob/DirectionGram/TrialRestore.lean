module

public import SigmaModel.Proofs.Mob.DirectionGram.Restore
public import SigmaModel.Proofs.Mob.DirectionGram.FinePair

/-! Restoring the trial profile in l.mob.trials/iv, L5559. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace SigmaModel.MobTrialPairing

open MobTrialGradientProof

noncomputable section

theorem finish_pair {R n L J k : ℕ} [NeZero R] [NeZero L]
    (hn : 3 ≤ n) (hR : 2*L^J ≤ R)
    (β r p : ℝ) (hp : 2 ≤ p) (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ)
    (scalar C Cf Cg Cd : ℝ) (hC : 0 ≤ C) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hβ : 0 < β) (hB : 1 ≤ B J) (a : Site R R) (b c : Site R R → ℂ)
    (hc : MobProfileBound (square a (L^J)) r C (L^J : ℕ) c)
    (hg : MobExteriorBound (n := n) β (square a (L^J)) (2*p) (Cg*mobEpsilon (B J))
      (MobTrialEstimate.gradient.At (L := L) ρ c₀ β r scalar B J k a b c))
    (hd : MobExteriorBound (n := n) β (square a (L^J)) (2*p) (Cd*(B J)^(-2 : ℝ))
      (MobTrialEstimate.projectedDifference.At (L := L) ρ c₀ β r scalar B J k a b c))
    (hf : MobExteriorBound (n := n) β (square a (L^J)) p (Cf*mobEpsilon (B J))
      (fun η E =>
        let Q := square a (L^J)
        let ν := condLaw β Q η
        let e := mobRightDir a (L^J) η
        let A := mobTrialRotation e
        let bMean := fun x => let D := costCellOf a (L^k) x
          (D.card : ℂ)⁻¹ * ∑ y ∈ D, b y
        let F := mobTrialDirection (L := L) ρ c₀ B k (L^(J-k)) scalar a Q c
        ‖((Real.sqrt (mobilityScale n β (B J)))⁻¹ : ℂ) *
          ⟪mobTrialProjected β (B J/β) Q η A bMean, mobTrialGradient ν F⟫_ℂ -
          (‖Matrix.toEuclideanLin A e‖^2 : ℂ) * ∑ x ∈ Q, conj (b x)*c x‖ ≤ E)) :
    MobExteriorBound (n := n) β (square a (L^J)) p
      ((Cf+Cd*(C+1+Cg))*mobEpsilon (B J))
      (MobTrialEstimate.pairing.At (L := L) ρ c₀ β r scalar B J k a b c) := by
  classical
  let Q := square a (L^J)
  let θ := mobilityScale n β (B J)
  let t := B J/β
  let e (η : Config (Site R R) n) := mobRightDir a (L^J) η
  let A (η : Config (Site R R) n) := mobTrialRotation (e η)
  let bMean := fun x => let D := costCellOf a (L^k) x
    (D.card : ℂ)⁻¹ * ∑ y ∈ D, b y
  let F := mobTrialDirection (n := n) (L := L) ρ c₀ B k (L^(J-k)) scalar a Q c
  let U := fun η => mobTrialProjected β t Q η (A η) b
  let V := fun η => mobTrialProjected β t Q η (A η) bMean
  let D := fun η => mobTrialGradient (condLaw β Q η) F
  let T := fun η => (‖Matrix.toEuclideanLin (A η) (e η)‖^2 : ℂ) *
    ∑ x ∈ Q, conj (b x)*c x
  have hθ : 0 < θ := by unfold θ mobilityScale; positivity
  have hε : 0 ≤ mobEpsilon (B J) := by unfold mobEpsilon; positivity
  have hε₁ : mobEpsilon (B J) ≤ 1 := by
    unfold mobEpsilon
    exact Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num)
  have hdiff : MobExteriorBound β Q (2*p) (Cd*mobEpsilon (B J))
      (fun η E => ‖U η-V η‖ ≤ E) := by
    obtain ⟨E,hE,hext,hm,hae⟩ := hd
    refine ⟨E,hE,hext,hm.trans (ENNReal.ofReal_le_ofReal ?_),hae⟩
    gcongr
    unfold mobEpsilon
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  have hgrad : MobExteriorBound β Q (2*p) (Cg*mobEpsilon (B J))
      (fun η E => θ⁻¹*‖D η‖^2 ≤ C^2+E) := by
    obtain ⟨E,hE,hext,hm,hae⟩ := hg
    refine ⟨E,hE,hext,hm,?_⟩
    have hN : (square (a+(((L^J : ℕ) : ZMod R),0)) (L^J)).Nonempty := by
      exact ⟨CostTuples.squareCorner _ 0 0, CostTuples.mem_square_coords.mpr
        ⟨0,Nat.pow_pos (NeZero.pos L),0,Nat.pow_pos (NeZero.pos L),rfl⟩⟩
    have hcount : ∑ x ∈ Q, ‖c x‖^2 ≤ C^2 := by
      have hs : 0 < (L^J : ℕ) := Nat.pow_pos (NeZero.pos L)
      have hval (x : Site R R) (hx : x ∈ Q) : ‖c x‖ ≤ C / (L^J : ℕ) :=
        (le_div_iff₀ (by exact_mod_cast hs)).mpr (by rw [mul_comm]; exact hc.1 x hx)
      calc
        _ ≤ ∑ _x ∈ Q, (C / (L^J : ℕ))^2 := Finset.sum_le_sum fun x hx => by gcongr; exact hval x hx
        _ = C^2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, Q,
            CostTuples.square_card _ (by omega : L^J ≤ R), Nat.cast_pow]
          field_simp [show (L : ℝ) ≠ 0 by exact_mod_cast NeZero.ne L]
    filter_upwards [hae, MeanSpinNonzero.proof n (by omega) β R _ hN] with η hη hu
    have hae' : |θ⁻¹ * ‖D η‖^2 - ‖Matrix.toEuclideanLin (A η) (e η)‖^2 *
        ∑ x ∈ Q, ‖c x‖^2| ≤ E η := hη.2
    have ha : ‖Matrix.toEuclideanLin (A η) (e η)‖^2 ≤ 1 := by
      change ‖Matrix.toEuclideanLin (mobTrialRotation (e η)) (e η)‖^2 ≤ 1
      rw [rotation_sq (by omega) (e η) hu.2, projection_diag]
      nlinarith
    refine ⟨hη.1, ?_⟩
    have h := mul_le_mul ha hcount (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    linarith [le_abs_self (θ⁻¹ * ‖D η‖^2 - ‖Matrix.toEuclideanLin (A η) (e η)‖^2 *
        ∑ x ∈ Q, ‖c x‖^2)]
  unfold MobTrialEstimate.At
  dsimp only
  simpa only [T, U, V, D, Q, θ, t, A, e, F, Complex.ofReal_pow] using
    restore_pair (by omega) β Q p hp θ C Cf Cd Cg (mobEpsilon (B J)) hθ hC
      hCf hCd hCg hε hε₁ U V D T hf hdiff hgrad

end

end SigmaModel.MobTrialPairing
