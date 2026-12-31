module

public import SigmaModel.Proofs.Mob.DirectionGram.PairMoment
public import SigmaModel.Proofs.Mob.DirectionGram.ConditionalPair
public import SigmaModel.Proofs.Mob.DirectionGram.TrialIdentity
public import SigmaModel.Proofs.Mob.TrialGradient.Direction

/-! The fine-cell pairing bound at L5553–L5557, after conditional integration. -/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace SigmaModel.MobTrialPairing

open MobTrialGradientProof

noncomputable section

private theorem right_dir_exterior {R n S : ℕ} [NeZero R] (a : Site R R)
    (hR : 2*S ≤ R) {η η' : Config (Site R R) n}
    (hη : Set.EqOn η η' (square a S : Set (Site R R))ᶜ) :
    mobRightDir a S η = mobRightDir a S η' := by
  have hdis := (SquareGeometry.proof R S a (by omega)).2 hR
  unfold mobRightDir meanDir
  have he : ∑ x ∈ square (a + ((S : ZMod R),0)) S, (η x : Amb n) =
      ∑ x ∈ square (a + ((S : ZMod R),0)) S, (η' x : Amb n) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hη (fun h => Finset.disjoint_left.mp hdis h hx)]
  rw [he]

theorem fine_pair_error {R n L J k : ℕ} [NeZero R] [NeZero L]
    (hn : 3 ≤ n) (hk : k ≤ J) (hR : 2*L^J ≤ R) (hdiv : L^k ∣ R)
    (β r : ℝ) (p : ℝ≥0) (hp : 1 ≤ p) (ρ : ℝ → ℝ) (c₀ : ℝ)
    (B : ℕ → ℝ) (scalar C Cl Cd ε : ℝ)
    (hC : 0 ≤ C) (hCl : 0 ≤ Cl) (hCd : 0 ≤ Cd) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hside : (L^k-1 : ℕ)/r ≤ ε) (hr : 0 < r)
    (hlam : 0 ≤ scalar / (Real.sqrt (mobilityScale n β (B J))*Real.sqrt (B J/β)))
    (hscale : |scalar / (Real.sqrt (mobilityScale n β (B J))*Real.sqrt (B J/β))-1| ≤ Cl*ε)
    (a : Site R R) (b c : Site R R → ℂ)
    (hb : MobProfileBound (square a (L^J)) r C (L^J : ℕ) b)
    (hc : MobProfileBound (square a (L^J)) r C (L^J : ℕ) c)
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (hyn : ∀ q : Config (MobOffset (L^k)) n,
      ‖mobDirection (L := L) ρ c₀ B k (ambient q)‖ ≤ 1)
    (hye : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (MobOffset (L^k)) n),
      mobDirection (L := L) ρ c₀ B k (ambient (rotConfig g q)) =
        g (mobDirection (L := L) ρ c₀ B k (ambient q)))
    (hchord : SpinLpLe (torusLaw β R R n) p (fun q =>
      MobTrialGradientProof.average fun o : MobOffset (L^(J-k)) =>
        ‖mobDirection (L := L) ρ c₀ B k
          (ambient (mobCellSpins (cellCorner (s := L^k) a o) q)) -
          mobRightDir a (L^J) q‖) (Cd*ε)) :
    MobExteriorBound (n := n) β (square a (L^J)) (p : ℝ)
      ((2*(1+Cl)*C^2*Cd+(Cl+8)*C^2)*ε)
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
          (‖Matrix.toEuclideanLin A e‖^2 : ℂ) * ∑ x ∈ Q, conj (b x)*c x‖ ≤ E) := by
  classical
  let s := L^k
  let d := L^(J-k)
  let S := L^J
  let Q := square a S
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let : NeZero d := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  let e (q : Config (Site R R) n) := mobRightDir a S q
  let y (o : MobOffset d) (q : Config (Site R R) n) :=
    mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins (cellCorner (s := s) a o) q))
  let w (o : MobOffset d) := (s : ℂ)^2 *
    conj (mobProfileMean b (cellCorner (s := s) a o) s) *
    mobProfileMean c (cellCorner (s := s) a o) s
  let T := ∑ x ∈ Q, conj (b x)*c x
  let θ := mobilityScale n β (B J)
  let t := B J/β
  let lam := scalar/(Real.sqrt θ*Real.sqrt t)
  let f (q : Config (Site R R) n) := (lam : ℂ) * ∑ o,
    w o * (firstCoord (Matrix.toEuclideanLin (mobTrialRotation (e q)) (y o q)) : ℂ)
  let g (q : Config (Site R R) n) :=
    (firstCoord (Matrix.toEuclideanLin (mobTrialRotation (e q)) (e q)) : ℂ)*T
  have hpow : s*d = S := by dsimp [s,d,S]; rw [← pow_add, Nat.add_sub_of_le hk]
  have he : Measurable e := SigmaModel.measurable_meanDir _
  have hym (o : MobOffset d) : Measurable (y o) :=
    (hy.continuous.comp (continuous_pi fun x => continuous_subtype_val.comp
      (continuous_apply (mobSite (cellCorner (s := s) a o) x)))).measurable
  have hN : (square (a+((S : ZMod R),0)) S).Nonempty := by
    exact ⟨CostTuples.squareCorner (a+((S : ZMod R),0)) 0 0,
      CostTuples.mem_square_coords.mpr ⟨0, Nat.pow_pos (NeZero.pos L), 0,
        Nat.pow_pos (NeZero.pos L), rfl⟩⟩
  have hunit : ∀ᵐ q ∂μ, ‖e q‖ = 1 := by
    filter_upwards [MeanSpinNonzero.proof n (by omega) β R _ hN] with q hq
    exact hq.2
  have hprof := profile_pair_bounds a (Nat.pow_pos (NeZero.pos L) (n := k))
    (Nat.pow_pos (NeZero.pos L) (n := J-k)) (show s*d ≤ R by rw [hpow]; omega)
    hr hC hside b c (by rwa [hpow]) (by rwa [hpow])
  dsimp only at hprof
  rw [hpow] at hprof
  obtain ⟨hf,hg,hfb,hgb,hm⟩ := full_pair_moment (by omega) μ p hp e y he hym
    (fun q => meanDir_norm_le q _) (fun _ _ => hyn _) hunit w T lam (C^2) Cl Cd ε
    hlam (sq_nonneg _) hCl hCd hε hε₁ hscale hprof.1 hprof.2 hchord
  have hgext (η η' : Config (Site R R) n) (h : Set.EqOn η η' (Q : Set (Site R R))ᶜ) :
      g η = g η' := by
    have he' := right_dir_exterior a hR h
    change e η = e η' at he'
    unfold g
    rw [he']
  obtain ⟨E,hE,hEext,hEm,hEe⟩ := conditional_norm_error (by omega : 0 < n)
    β Q (by exact_mod_cast hp) f g hf hg hfb hgb hgext (by simpa using hm)
  refine ⟨E,hE,hEext,hEm,?_⟩
  filter_upwards [hEe,hunit] with η hη hu
  refine ⟨hη.1,?_⟩
  dsimp only
  rw [fine_trial_pairing (by omega : 0 < n) hk a (by omega) hdiv β t scalar ρ c₀ B b c η
    (mobTrialRotation (e η)) (rotation_skew _) hy hye]
  have hgη : g η = (‖Matrix.toEuclideanLin (mobTrialRotation (e η)) (e η)‖^2 : ℂ)*T := by
    unfold g
    rw [rotation_first_self (by omega) _ hu, Complex.ofReal_pow]
  rw [← hgη]
  have heq (q : Config Q n) : e (glue Q q η) = e η :=
    right_dir_exterior a hR (fun x hx => glue_of_notMem q η hx)
  rw [← mul_assoc, ← integral_const_mul]
  convert hη.2 using 1
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with q
  unfold f
  rw [heq, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  dsimp [w,lam,y,s,Q,S,θ]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

end

end SigmaModel.MobTrialPairing
