module

public import SigmaModel.Proofs.Mob.TrialGradient.Weighted
public import SigmaModel.Proofs.Mob.TrialGradient.DirectionData
public import SigmaModel.Proofs.Mob.TrialGradient.Conditional
public import SigmaModel.Proofs.Model.Literal.SquareGeometry

/-! Conditional trial gradient estimate, L5511 and L5533–L5539. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobTrialGradientProof

noncomputable section

theorem trial_profile_bounds {R s d : ℕ} (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s*d ≤ R) {r C ε : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (_hε : 0 ≤ ε)
    (hside : (s-1 : ℕ) / r ≤ ε)
    (c : Site R R → ℂ) (hc : MobProfileBound (square a (s*d)) r C (s*d : ℕ) c) :
    let w := fun o : MobOffset d => (s : ℝ)^2 *
      ‖mobProfileMean c (cellCorner (s := s) a o) s‖^2
    (∀ o, w o ≤ (Fintype.card (MobOffset d) : ℝ)⁻¹*C^2) ∧
      |(∑ o, w o) - ∑ x ∈ square a (s*d), ‖c x‖^2| ≤ (8*C^2)*ε := by
  dsimp only
  let S : ℝ := (s*d : ℕ)
  have hS : 0 < S := by dsimp [S]; positivity
  have hval (x : Site R R) (hx : x ∈ square a (s*d)) : ‖c x‖ ≤ C/S :=
    (le_div_iff₀ hS).2 (by rw [mul_comm]; exact hc.1 x hx)
  have hedge (x : Site R R) (hx : x ∈ square a (s*d)) (i : Fin 2)
      (hi : x + step R R i ∈ square a (s*d)) :
      ‖c (x + step R R i) - c x‖ ≤ C/(S*r) :=
    (le_div_iff₀ (mul_pos hS hr)).2 (by rw [mul_comm]; exact hc.2 x hx i hi)
  have hcount := profile_count_bounds a hs hd hR c
    (K := C/S) (M := C/(S*r)) (by positivity) (by positivity) hval hedge
  refine ⟨fun o => (hcount.1 o).trans_eq ?_, hcount.2.2.trans ?_⟩
  · simp only [S, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp
  · change S^2 * (8 * (C/S) * (s-1 : ℕ) * (C/(S*r))) ≤ _
    have he : S^2 * (8 * (C/S) * (s-1 : ℕ) * (C/(S*r))) =
        8*C^2*((s-1 : ℕ)/r) := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hside (by positivity)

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

theorem exterior_gradient {R n L J k : ℕ} [NeZero R] [NeZero L]
    (hn : 3 ≤ n) (hk : k ≤ J) (hR : 2*L^J ≤ R)
    (β r : ℝ) (p : ℝ≥0) (hp : 1 ≤ p)
    (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ) (scalar : ℝ)
    (ht : 0 < B k/β) (hθ : 0 < mobilityScale n β (B J))
    (C Cg Cd Clam ε : ℝ) (hC : 0 ≤ C) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hClam : 0 ≤ Clam) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hlam : |scalar^2 / ((B k/β)*mobilityScale n β (B J))-1| ≤ Clam*ε)
    (hside : (L^k-1 : ℕ)/r ≤ ε) (hr : 0 < r)
    (a : Site R R) (b c : Site R R → ℂ)
    (hc : MobProfileBound (square a (L^J)) r C (L^J : ℕ) c)
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k))
    (hgram : ∀ o : MobOffset (L^(J-k)),
      let a' := cellCorner (s := L^k) a o
      SpinLpLe (torusLaw β R R n) p (fun q =>
        mobGram (B k/β) (mobDirection (L := L) ρ c₀ B k) (mobCellSpins a' q) -
          mobProjection (mobRightDir a' (L^k) q)) (Cg*ε))
    (hchord : SpinLpLe (torusLaw β R R n) p (fun q =>
      average fun o : MobOffset (L^(J-k)) =>
        ‖mobRightDir (cellCorner (s := L^k) a o) (L^k) q-mobRightDir a (L^J) q‖) (Cd*ε)) :
    MobExteriorBound (n := n) β (square a (L^J)) (p : ℝ)
      (((1+Clam)*C^2*(Cg+2*Cd)+Clam*C^2+8*C^2)*ε)
      (MobTrialEstimate.gradient.At (L := L) ρ c₀ β r scalar B J k a b c) := by
  classical
  let s := L^k
  let d := L^(J-k)
  let S := L^J
  let Q := square a S
  let μ := torusLaw β R R n
  let : NeZero d := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let θ := mobilityScale n β (B J)
  let t := B k/β
  let lam := scalar^2/(t*θ)
  let i : Fin n := ⟨0, by omega⟩
  let y := mobDirection (n := n) (L := L) ρ c₀ B k
  let Ω := Config (Site R R) n
  let G (o : MobOffset d) (q : Ω) := mobGram t y (mobCellSpins (cellCorner (s := s) a o) q)
  let u (o : MobOffset d) (q : Ω) := mobRightDir (cellCorner (s := s) a o) s q
  let e (q : Ω) := mobRightDir a S q
  let w (o : MobOffset d) := (s : ℝ)^2 *
    ‖mobProfileMean c (cellCorner (s := s) a o) s‖^2
  let T := ∑ x ∈ Q, ‖c x‖^2
  let f (q : Ω) := lam * ∑ o, w o * G o q i i
  let g (q : Ω) := mobProjection (e q) i i * T
  have hequiv : s*d = S := by dsimp [s,d,S]; rw [← pow_add, Nat.add_sub_of_le hk]
  have hprof := trial_profile_bounds a (Nat.pow_pos (NeZero.pos L) (n := k))
    (Nat.pow_pos (NeZero.pos L) (n := J-k)) (by rw [hequiv]; exact le_trans (by omega) hR)
    hr hC hε hside c (by rwa [hequiv])
  dsimp only at hprof
  rw [hequiv] at hprof
  have hG (o : MobOffset d) : Continuous (G o) :=
    (continuous_mobGram t y hy).comp (continuous_pi fun x => continuous_apply _)
  have he : StronglyMeasurable e := (measurable_meanDir _).stronglyMeasurable
  have hnorm (q : Ω) : ‖e q‖ ≤ 1 := meanDir_norm_le _ _
  have hm := weighted_gram_moment (μ := μ) hp i G u e w (T := T) (lam := lam)
    (W := C^2) (Cg := Cg) (Cd := Cd) (Clam := Clam) (Cp := 8*C^2)
    (ε := ε) (by positivity) hε hε₁ hCg hCd hClam (by positivity)
    (by positivity) hlam (fun _ => by positivity) hprof.1 hprof.2
    (fun o => (hG o).stronglyMeasurable) he (fun _ _ => meanDir_norm_le _ _) hnorm
    hgram hchord
  have hf : Continuous f := continuous_const.mul (continuous_finsetSum _ fun o _ =>
    continuous_const.mul ((continuous_apply i).comp ((continuous_apply i).comp (hG o))))
  have hg : Measurable g := by
    simp_rw [g, projection_diag]
    have h : Measurable (fun q => (e q i)^2) :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp he.measurable).pow_const 2
    exact (measurable_const.sub h).mul measurable_const
  have hgBound : ∃ K, ∀ q, ‖g q‖ ≤ K := by
    refine ⟨|T|, fun q => ?_⟩
    have h := (PiLp.norm_apply_le (e q) i).trans (hnorm q)
    rw [Real.norm_eq_abs] at h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsq
    unfold g
    rw [projection_diag, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by nlinarith,
      by nlinarith [sq_nonneg (e q i)]⟩)
  have hgExt (η η' : Ω) (hη : Set.EqOn η η' (Q : Set (Site R R))ᶜ) : g η = g η' := by
    have he' : e η = e η' := right_dir_exterior a hR hη
    dsimp [g]
    rw [he']
  obtain ⟨E, hE, hEext, hEm, hEp⟩ := conditional_abs_error (n := n) (R := R) (by omega)
    β Q hp f g hf hg hgBound hgExt hm
  refine ⟨E, hE, hEext, hEm, ?_⟩
  have hN : (square (a+((S : ZMod R),0)) S).Nonempty := by
    exact ⟨CostTuples.squareCorner (a+((S : ZMod R),0)) 0 0,
      CostTuples.mem_square_coords.mpr ⟨0, Nat.pow_pos (NeZero.pos L), 0,
        Nat.pow_pos (NeZero.pos L), rfl⟩⟩
  filter_upwards [hEp, MeanSpinNonzero.proof n (by omega) β R _ hN] with η hη heη
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw (by omega) β Q η
  have hnormE : ‖e η‖ = 1 := heη.2
  refine ⟨hη.1, ?_⟩
  change |θ⁻¹ * ‖mobTrialGradient ν
    (mobTrialDirection (L := L) ρ c₀ B k d scalar a Q c)‖^2 -
    ‖Matrix.toEuclideanLin (mobTrialRotation (e η)) (e η)‖^2*T| ≤ E η
  rw [rotation_sq (by omega : 0 < n) (e η) hnormE,
    trial_gradient_energy (by omega : 0 < n) hk a (by omega) ρ c₀ B scalar t ht c η ν hy]
  rw [← integral_const_mul]
  change |(∫ q, θ⁻¹ * (scalar^2/t * ∑ o, w o * G o (glue Q q η) i i) ∂ν) -
    g η| ≤ E η
  have heq : (∫ q, θ⁻¹ * (scalar^2/t * ∑ o, w o * G o (glue Q q η) i i) ∂ν) =
      ∫ q, f (glue Q q η) ∂ν := by
    apply integral_congr_ae
    filter_upwards [] with q
    unfold f lam
    field_simp
  rw [heq]
  exact hη.2

end

end SigmaModel.MobTrialGradientProof
