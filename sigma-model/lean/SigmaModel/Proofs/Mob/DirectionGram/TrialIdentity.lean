module

public import SigmaModel.Proofs.Mob.DirectionGram.PairingIdentity
public import SigmaModel.Proofs.Mob.TrialDifference.Profile
public import SigmaModel.Proofs.Mob.TrialGradient.Profile

/-! Exact fine-cell trial pairing, L5553–L5557. -/

public section

open MeasureTheory Matrix SigmaModel.FormCalc
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.MobTrialPairing

open MobTrialGradientProof

noncomputable section

/-- The first-coordinate wedge is skew. -/
theorem rotation_skew {n : ℕ} (e : Amb n) :
    (mobTrialRotation e).transpose = -mobTrialRotation e := by
  simp [mobTrialRotation, Matrix.transpose_vecMulVec, neg_sub]

private theorem mean_cell {R s d : ℕ} [NeZero R] (a : Site R R)
    (hs : 0 < s) (hR : s*d ≤ R) (hdiv : s ∣ R) (o : MobOffset d) (x : MobOffset s)
    (b : Site R R → ℂ) :
    let z := mobSite (cellCorner (s := s) a o) x
    let D := costCellOf a s z
    (D.card : ℂ)⁻¹ * ∑ y ∈ D, b y = mobProfileMean b (cellCorner (s := s) a o) s := by
  classical
  dsimp only
  have hm : mobSite (cellCorner (s := s) a o) x ∈ square (cellCorner (s := s) a o) s :=
    CostTuples.mem_square_coords.mpr ⟨_, x.1.isLt, _, x.2.isLt, rfl⟩
  have hcell := MobTrialDifference.child_cell_eq a hR hs hdiv o hm
  change costCellOf a s (mobSite (cellCorner (s := s) a o) x) =
    square (cellCorner (s := s) a o) s at hcell
  rw [hcell, profile_mean_eq]
  have hd : 0 < d := Nat.zero_lt_of_lt o.1.isLt
  have hsR : s ≤ R := (Nat.le_mul_of_pos_right _ hd).trans hR
  rw [CostTuples.square_card _ hsR, ← Finset.sum_attach _ b, ← Finset.univ_eq_attach,
    ← (CostTuples.squareEquiv (cellCorner (s := s) a o) hsR).sum_comp]
  simp only [Nat.cast_pow, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  rfl

/-- The projection may be dropped in the pairing with a fine-cell trial gradient. -/
theorem fine_trial_pairing {R n L J k : ℕ} [NeZero R] [NeZero L]
    (hn : 0 < n) (hk : k ≤ J) (a : Site R R) (hR : L^J ≤ R) (hdiv : L^k ∣ R)
    (β t scalar : ℝ) (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ)
    (b c : Site R R → ℂ) (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A)
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (MobOffset (L^k)) n),
      mobDirection (L := L) ρ c₀ B k (ambient (rotConfig g q)) =
        g (mobDirection (L := L) ρ c₀ B k (ambient q))) :
    let Q := square a (L^J)
    let ν := condLaw β Q η
    let bMean := fun x => let D := costCellOf a (L^k) x
      (D.card : ℂ)⁻¹ * ∑ y ∈ D, b y
    let F := mobTrialDirection (L := L) ρ c₀ B k (L^(J-k)) scalar a Q c
    ⟪mobTrialProjected β t Q η A bMean, mobTrialGradient ν F⟫_ℂ =
      ((Real.sqrt t)⁻¹ : ℂ) * ∫ q, ∑ o : MobOffset (L^(J-k)),
        conj (mobProfileMean b (cellCorner (s := L^k) a o) (L^k)) *
          ((scalar : ℂ) * ((L^k : ℕ) : ℂ)^2 *
            mobProfileMean c (cellCorner (s := L^k) a o) (L^k)) *
          (firstCoord (Matrix.toEuclideanLin A
            (mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins
              (cellCorner (s := L^k) a o) (glue Q q η))))) : ℂ) ∂ν := by
  classical
  dsimp only
  let s := L^k
  let d := L^(J-k)
  let Q := square a (L^J)
  let ν := condLaw β Q η
  let := isProbabilityMeasure_condLaw hn β Q η
  have hs : 0 < s := Nat.pow_pos (NeZero.pos L)
  have hd : 0 < d := Nat.pow_pos (NeZero.pos L)
  have hsD : s*d = L^J := by dsimp [s,d]; rw [← pow_add, Nat.add_sub_of_le hk]
  let e := (cellEquiv a hs hd (hsD ▸ hR)).trans
      (Equiv.cast (congrArg (fun v : ℕ => ↥(square a v)) hsD))
  let u (o : MobOffset d) := mobProfileMean b (cellCorner (s := s) a o) s
  let v (o : MobOffset d) := (scalar : ℂ) * (s : ℂ)^2 *
    mobProfileMean c (cellCorner (s := s) a o) s
  let y := mobDirection (n := n) (L := L) ρ c₀ B k
  let bMean := fun x => let D := costCellOf a s x
    (D.card : ℂ)⁻¹ * ∑ z ∈ D, b z
  have hcast {v v' : ℕ} (h : v = v') (x : square a v) :
      ((Equiv.cast (congrArg (fun v : ℕ => ↥(square a v)) h) x :
        square a v') : Site R R) = (x : Site R R) := by subst v'; rfl
  have heq (o : MobOffset d) (x : MobOffset s) :
      (e (o,x) : Site R R) = mobSite (cellCorner (s := s) a o) x := by
    unfold e
    rw [Equiv.trans_apply, hcast hsD, cellEquiv_apply]
  have hu (x : Q) : bMean x = u (e.symm x).1 := by
    obtain ⟨⟨o,z⟩, rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply]
    unfold bMean u
    rw [heq]
    exact mean_cell a hs (hsD ▸ hR) hdiv o z b
  have hU : boxArr Q (rotArr bMean (fun _ => A)) η =
      rotArr (fun x : Q => u (e.symm x).1) (fun _ => A) := by
    funext q I
    simp [boxArr, rotArr, oneArr, glue, (I 0).1.property, hu]
  have hF := trial_direction_eq_sum (n := n) hk a hR ρ c₀ B scalar c
  dsimp only at hF
  change ⟪mobTrialProjected β t Q η A bMean, mobTrialGradient ν _⟫_ℂ = _
  rw [hF]
  unfold mobTrialProjected boxCls
  rw [hU]
  rw [← Complex.ofReal_inv]
  change ⟪(((Real.sqrt t)⁻¹ : ℝ) : ℂ) •
    mobProjectGradient ν (cls ν (rotArr (fun x : Q => u (e.symm x).1) (fun _ => A))),
    mobTrialGradient ν (fun z => ∑ o, v o * (firstCoord (y (cellRead e o z)) : ℂ))⟫_ℂ = _
  let U := mobProjectGradient ν (cls ν (rotArr (fun x : Q => u (e.symm x).1) (fun _ => A)))
  let DF := mobTrialGradient ν (fun z => ∑ o, v o * (firstCoord (y (cellRead e o z)) : ℂ))
  change ⟪(((Real.sqrt t)⁻¹ : ℝ) : ℂ) • U, DF⟫_ℂ = _
  rw [inner_smul_left U DF (((Real.sqrt t)⁻¹ : ℝ) : ℂ), Complex.conj_ofReal]
  dsimp only [U, DF]
  have hpair := partition_pairing hn e ν y hy he A hA u v
  dsimp only at hpair
  rw [hpair]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with q
  apply Finset.sum_congr rfl
  intro o _
  have hread : (fun x : MobOffset s => q (e (o,x))) =
      mobCellSpins (cellCorner (s := s) a o) (glue Q q η) := by
    funext x
    unfold mobCellSpins glue
    have hm := (e (o,x)).property
    rw [heq] at hm
    rw [dite_eq_left hm]
    congr 1
    exact Subtype.ext (heq o x)
  rw [hread]

end

end SigmaModel.MobTrialPairing
