module

public import SigmaModel.Proofs.Step.FormalBounds.PathNorm

/-!
# Uniform spatial summation at an origin (L1924, L1934, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {p : BoundParams}

/-- A uniform exponential mass bound on a set of indices with site bases. -/
@[expose] def UniformMass {H : BoundData p → Type} (s : SiteMap H) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (d : BoundData p) (x : d.X),
    Summable (fun h => Real.exp (-d.I.fine.dist x (s d h))) ∧
    (∑' h, Real.exp (-d.I.fine.dist x (s d h))) ≤ M

private theorem mass_injective {G : Type} [AddCommGroup G] (T : Periods G)
    {H : Type} (s : H → G) (hs : Function.Injective s) (x : G) :
    Summable (fun h => Real.exp (-T.dist x (s h))) ∧
      (∑' h, Real.exp (-T.dist x (s h))) ≤ DriftHighPrediction.latticeExpSum 1 := by
  obtain ⟨h, hh⟩ := DriftHighPrediction.dist_exp_mass T (by norm_num : (0 : ℝ) < 1) x
  have hg : Summable (fun y => Real.exp (-T.dist x y)) := by
    simpa only [neg_mul, one_mul] using h
  have hg' : Summable (fun h => Real.exp (-T.dist x (s h))) := hg.comp_injective hs
  refine ⟨hg', ?_⟩
  have hle := Summable.tsum_le_tsum_of_inj s hs (fun (y : G) _ => Real.exp_nonneg (-T.dist x y))
    (fun _ => le_rfl) hg' hg
  exact hle.trans (by simpa only [neg_mul, one_mul] using hh)

theorem uniform_mass_injective {H : BoundData p → Type} (s : SiteMap H)
    (hs : ∀ d, Function.Injective (s d)) : UniformMass s :=
  ⟨DriftHighPrediction.latticeExpSum 1, tsum_nonneg (fun _ => by positivity),
    fun d x => mass_injective d.I.fine (s d) (hs d) x⟩

theorem uniform_mass_fine : UniformMass (p := p) fineSite :=
  uniform_mass_injective _ (fun _ => Function.injective_id)

theorem uniform_mass_coarse : UniformMass (p := p) coarseBase := by
  apply uniform_mass_injective
  intro d Y Z h
  have hY := SquareNormal.blockOf_base d.lawful d.coarse Y
  have hZ := SquareNormal.blockOf_base d.lawful d.coarse Z
  exact hY.symm.trans ((congrArg (d.I.fine.blockOf d.I.grid d.I.coarse) h).trans hZ)

theorem uniform_mass_prod {H : BoundData p → Type} {s : SiteMap H} {J : Type} [Fintype J]
    (h : UniformMass s) :
    UniformMass (fun d (x : J × H d) => s d x.2) := by
  obtain ⟨M, hM, h⟩ := h
  refine ⟨Fintype.card J * M, by positivity, ?_⟩
  intro d x
  obtain ⟨hs, hb⟩ := h d x
  let f : J × H d → ℝ := fun z => Real.exp (-d.I.fine.dist x (s d z.2))
  have hsum : Summable f := (summable_prod_of_nonneg (fun z => Real.exp_nonneg _)).mpr
    ⟨fun _ => hs, Summable.of_finite⟩
  refine ⟨hsum, ?_⟩
  change (∑' z, f z) ≤ _
  rw [hsum.tsum_prod, tsum_fintype]
  simp only [f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

theorem uniform_mass_prod_right {H : BoundData p → Type} {s : SiteMap H} {J : Type} [Fintype J]
    (h : UniformMass s) :
    UniformMass (fun d (x : H d × J) => s d x.1) := by
  obtain ⟨M, hM, h⟩ := uniform_mass_prod (J := J) h
  refine ⟨M, hM, ?_⟩
  intro d x
  obtain ⟨hs, hb⟩ := h d x
  let e := Equiv.prodComm (H d) J
  exact ⟨e.summable_iff.mpr hs, (e.tsum_eq _).trans_le hb⟩

theorem uniform_mass_sum {H J : BoundData p → Type} {s : SiteMap H} {t : SiteMap J}
    (h : UniformMass s) (h' : UniformMass t) :
    UniformMass (fun d => Sum.elim (s d) (t d)) := by
  obtain ⟨M, hM, h⟩ := h
  obtain ⟨N, hN, h'⟩ := h'
  refine ⟨M + N, by positivity, ?_⟩
  intro d x
  obtain ⟨hs, hb⟩ := h d x
  obtain ⟨ht, hc⟩ := h' d x
  let f : H d ⊕ J d → ℝ := fun z => Real.exp (-d.I.fine.dist x (Sum.elim (s d) (t d) z))
  refine ⟨Summable.sum f hs ht, ?_⟩
  change (∑' z, f z) ≤ _
  rw [(HasSum.sum hs.hasSum ht.hasSum (f := f)).tsum_eq]
  exact add_le_add hb hc

theorem uniform_mass_fineRows : UniformMass (p := p) fineRowBase := by
  have h := uniform_mass_prod_right (p := p) (J := Fin 2) (s := fineSite) uniform_mass_fine
  have h' := uniform_mass_prod (J := Fin 2) h
  change UniformMass (H := fun d => Fin 2 × d.X × Fin 2) (fun d x => x.2.1)
  exact h'

theorem uniform_mass_coarseRows : UniformMass (p := p) coarseRowBase := by
  have h := uniform_mass_prod_right (p := p) (J := Fin 2) (s := coarseBase) uniform_mass_coarse
  have h' := uniform_mass_prod (J := Fin 2) h
  change UniformMass (H := fun d => Fin 2 × d.X' × Fin 2) (fun d x => coarseBase d x.2.1)
  exact h'

theorem uniform_mass_full : UniformMass (p := p) fullRowBase :=
  uniform_mass_sum uniform_mass_fineRows uniform_mass_coarse

theorem uniform_mass_normal : UniformMass (p := p) normalRowBase := by
  have he : normalRowBase (p := p) =
      (fun d => Sum.elim (coarseRowBase d) (coarseBase d)) := by
    funext d h
    cases h <;> rfl
  rw [he]
  exact uniform_mass_sum uniform_mass_coarseRows uniform_mass_coarse

/-- Origin weights have bounded total mass and a fixed radius of support. -/
@[expose] def UniformOriginWeight {H : BoundData p → Type} (s : SiteMap H)
    (w : ∀ d, d.X' → H d → ℝ) : Prop :=
  ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ ∀ d Y,
    Summable (fun h => |w d Y h|) ∧ (∑' h, |w d Y h|) ≤ M ∧
    ∀ h, w d Y h ≠ 0 → d.I.fine.dist (coarseBase d Y) (s d h) ≤ R

theorem origin_weight_of_support {H : BoundData p → Type} {s : SiteMap H}
    (h : UniformMass s) {w : ∀ d, d.X' → H d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ d Y h, |w d Y h| ≤ 1)
    (hs : ∀ d Y h, w d Y h ≠ 0 → d.I.fine.dist (coarseBase d Y) (s d h) ≤ R) :
    UniformOriginWeight s w := by
  obtain ⟨M, hM, h⟩ := h
  refine ⟨Real.exp R * M, R, by positivity, hR, ?_⟩
  intro d Y
  obtain ⟨hsm, hb⟩ := h d (coarseBase d Y)
  have hle (i : H d) : |w d Y i| ≤ Real.exp R *
      Real.exp (-d.I.fine.dist (coarseBase d Y) (s d i)) := by
    by_cases hi : w d Y i = 0
    · rw [hi, abs_zero]
      positivity
    · rw [← Real.exp_add]
      exact (hw d Y i).trans (Real.one_le_exp (by linarith [hs d Y i hi]))
  have hsm' := (hsm.mul_left (Real.exp R)).of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨hsm', ?_, hs d Y⟩
  refine (hsm'.tsum_le_tsum hle (hsm.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)

/-- A uniform truncated scalar bound at its assigned block origin. -/
@[expose] def UniformOrigin (F : ∀ d : BoundData p, d.X' → Formal d.X d.X') : Prop :=
  ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧ ∀ d a, 0 ≤ a → a ≤ q → ∀ Y,
    TruncatedNormLe (F d Y) (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) K

theorem uniform_gather {H : BoundData p → Type} {s : SiteMap H}
    {F : ∀ d, H d → Formal d.X d.X'} {w : ∀ d, d.X' → H d → ℝ}
    (hF : UniformScalar s F) (hW : UniformOriginWeight s w) :
    UniformOrigin (fun d Y => formalSum fun h => w d Y h • F d h) := by
  obtain ⟨K, D, q, hK, hD, hq, hF⟩ := hF
  obtain ⟨M, R, hM, hR, hW⟩ := hW
  let L := K * Real.exp (q * D * R)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L * M, q, by positivity, hq, ?_⟩
  intro d a ha haq Y
  obtain ⟨hs, hb, hn⟩ := hW d Y
  have hle (i : H d) : TruncatedNormLe (w d Y i • F d i)
      (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) (L * |w d Y i|) := by
    have ht := trunc_smul (hF d a ha haq Y i) (w d Y i)
    apply trunc_mono ht
    by_cases hi : w d Y i = 0
    · simp [hi]
    · dsimp [L]
      rw [mul_comm (K * _) _]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold locationFactor
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hK
      have h1 := mul_le_mul_of_nonneg_left (hn i hi) (mul_nonneg ha hD)
      have h2 := mul_le_mul_of_nonneg_right haq (mul_nonneg hD hR)
      change a * D * d.I.fine.dist (coarseBase d Y) (s d i) ≤ q * D * R
      nlinarith
  have hω := anchorWeight_one_le d.I.grid d.I.fine d.I.coarse ha Y
  apply trunc_mono (trunc_formalSum hω hle (hs.mul_left L))
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb hL

theorem uniform_origin_add {F H : ∀ d : BoundData p, d.X' → Formal d.X d.X'}
    (hF : UniformOrigin F) (hH : UniformOrigin H) :
    UniformOrigin (fun d Y => F d Y + H d Y) := by
  obtain ⟨K, r, hK, hr, hF⟩ := hF
  obtain ⟨L, q, hL, hq, hH⟩ := hH
  refine ⟨K + L, min r q, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har Y
  exact trunc_add (hF d a ha (har.trans (min_le_left _ _)) Y)
    (hH d a ha (har.trans (min_le_right _ _)) Y)

theorem uniform_origin_sub {F H : ∀ d : BoundData p, d.X' → Formal d.X d.X'}
    (hF : UniformOrigin F) (hH : UniformOrigin H) :
    UniformOrigin (fun d Y => F d Y - H d Y) := by
  obtain ⟨K, r, hK, hr, hF⟩ := hF
  obtain ⟨L, q, hL, hq, hH⟩ := hH
  refine ⟨K + L, min r q, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har Y
  exact trunc_sub (hF d a ha (har.trans (min_le_left _ _)) Y)
    (hH d a ha (har.trans (min_le_right _ _)) Y)

theorem uniform_origin_smul {F : ∀ d : BoundData p, d.X' → Formal d.X d.X'}
    (hF : UniformOrigin F) (k : ℝ) : UniformOrigin (fun d Y => k • F d Y) := by
  obtain ⟨K, r, hK, hr, hF⟩ := hF
  exact ⟨|k| * K, r, by positivity, hr, fun d a ha har Y => trunc_smul (hF d a ha har Y) k⟩

theorem uniform_origin_gpow {F : ∀ d : BoundData p, d.X' → Formal d.X d.X'}
    (hF : UniformOrigin F) (k : ℕ) : UniformOrigin (fun d Y => formalG ^ k * F d Y) := by
  obtain ⟨K, r, hK, hr, hF⟩ := hF
  refine ⟨8 * K, r, by positivity, hr, ?_⟩
  intro d a ha har Y
  have hω := anchorWeight_one_le d.I.grid d.I.fine d.I.coarse ha Y
  simpa only [one_mul] using trunc_mul
    (trunc_g_pow (fun l => zero_le_one.trans (hω l)) k) (hF d a ha har Y)

end SigmaModel.FormalBoundsEstimates
