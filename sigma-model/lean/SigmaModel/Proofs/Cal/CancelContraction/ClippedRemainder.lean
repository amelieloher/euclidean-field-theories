module

public import SigmaModel.Proofs.Cal.CancelContraction.Mask
public import SigmaModel.Proofs.Cal.CancelContraction.PatchDerivative
public import SigmaModel.Proofs.Cal.CancelRemainder.Proof
public import SigmaModel.Proofs.Cal.CancelAnalytic.Patch

/-!
# Clipped remainder in CalCancelContraction, P2:L4914–4919 and P2:L4934–4938
-/

public section

namespace SigmaModel.CalCancelContraction

open Bg Compact Cal Stiff Filter
open scoped Topology

noncomputable section

variable {s : Schedule} {hs : s.Valid} {l : ℕ}

@[expose] def internalBonds (hs : s.Valid) (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) :
    Finset (Bond (s.sideAt true i)) :=
  letI := s.levelNeZero hs true i
  Finset.univ.filter fun e => e.1 ∈ ball x m ∧ e.tip ∈ ball x m

@[expose] def clippedRemainder (hs : s.Valid) (S : SmoothTests s l) (χ : PassProfile 1 2)
    (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) (ε : ℝ) (q : Level s true i) :
    Tensor s.n l :=
  chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip q • S.remainder i x q

theorem cutoff_eq_clipped_add (S : SmoothTests s l) (χ : PassProfile 1 2)
    (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) (ε : ℝ) (q : Level s true i) :
    S.cutoff hs χ i x m ε q =
      S.coeff i x • harmonic l (q x : Amb s.n) + clippedRemainder hs S χ i x m ε q := rfl

private theorem normalizedExtension_smul {X E : Type*} [Zero E] [SMulZeroClass ℝ E] {n : ℕ}
    (ρ : Config X n → ℝ) (F : Config X n → E) :
    normalizedExtension (fun q => ρ q • F q) =
      fun v => normalizedExtension ρ v • normalizedExtension F v := by
  funext v
  unfold normalizedExtension
  split_ifs <;> simp

private theorem clipped_eventually_zero {S : SmoothTests s l} {χ : PassProfile 1 2}
    {i : Fin (s.J+1)} {x : s.LevelSite true i} {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {q : Level s true i} (hq : ¬ cancelGood i x m ε q) :
    letI := s.levelNeZero hs true i
    normalizedExtension (clippedRemainder hs S χ i x m ε) =ᶠ[𝓝 (ambientConfig q)] fun _ => 0 := by
  have := s.levelNeZero hs true i
  classical
  unfold cancelGood at hq
  push Not at hq
  obtain ⟨e, he₁, he₂, he⟩ := hq
  let p := ambientConfig q
  have hne (z : s.LevelSite true i) : p z ≠ 0 := norm_ne_zero_iff.1 (by simp [p, ambientConfig])
  have hhat (z : s.LevelSite true i) : ContinuousAt (fun v => hat (v z)) p := by
    change ContinuousAt (hat ∘ (fun v : s.LevelSite true i → Amb s.n => v z)) p
    have h : ContinuousAt (fun u : s.LevelSite true i → Amb s.n => u z) p :=
      (continuous_apply z).continuousAt
    have hh : ContinuousAt (hat : Amb s.n → Amb s.n) (p z) :=
      (CompactMinimumComparison.hat_smooth (hne z)).continuousAt
    exact hh.comp (f := fun u : s.LevelSite true i → Amb s.n => u z) h
  have hc := ((hhat e.1).sub (hhat e.tip)).norm
  have he' : 2 * ε < ‖hat (p e.1) - hat (p e.tip)‖ := by
    simp only [p, ambientConfig, hat, norm_eq_of_mem_sphere, inv_one, one_smul]
    exact (by linarith only [hε] : 2 * ε ≤ 3 * ε) |>.trans_lt he
  have hnear : ∀ᶠ v in 𝓝 p, ∀ z, v z ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun z => (continuous_apply z).continuousAt.eventually_ne (hne z)
  filter_upwards [hnear, hc.eventually (lt_mem_nhds he')] with v hv hv'
  have hmem : e ∈ internalBonds hs i x m := Finset.mem_filter.2 ⟨Finset.mem_univ _, he₁, he₂⟩
  rw [normalizedExtension, dite_eq_left hv, clippedRemainder]
  let q' : Level s true i := fun z => unitSpin (v z) (hv z)
  have hz : chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip q' = 0 :=
    chordMask_zero χ hε _ _ _ q' hmem hv'.le
  change chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip q' •
    S.remainder i x q' = 0
  rw [hz, zero_smul]

/-- Restrict a tangent velocity to the patch and use the weighted norm bound there. -/
private theorem derivative_remainder_patch {S : SmoothTests s l}
    {i : Fin (s.J+1)} {x : s.LevelSite true i} {m : ℕ} {ε a M : ℝ}
    {q : Level s true i} (hq : cancelGood i x m ε q) (_ha : 0 ≤ a) (hM : 0 ≤ M)
    (hder : S.derivativeLe hs i x m ε a)
    (hloc : ∀ q₁ q₂, Set.EqOn q₁ q₂ (ball x m) → S.remainder i x q₁ = S.remainder i x q₂)
    (hDiff : DifferentiableAt ℝ (normalizedExtension (S.remainder i x)) (ambientConfig q))
    (w : s.LevelSite true i → Amb s.n)
    (hw : ∀ z, inner ℝ (q z : Amb s.n) (w z) = 0)
    (hsize : ∀ z ∈ ball x m, ‖w z‖ ≤ M) :
    ‖fderiv ℝ (normalizedExtension (S.remainder i x)) (ambientConfig q) w‖ ≤ M * a := by
  have := s.levelNeZero hs true i
  classical
  let w' : s.LevelSite true i → Amb s.n := fun z => if z ∈ ball x m then w z else 0
  rw [tangent_derivative_restrict _ _ _ hloc hDiff w hw]
  suffices h' :
      ‖fderiv ℝ (normalizedExtension (S.remainder i x)) (ambientConfig q) w'‖ ≤ M * a by
    convert h' using 3
    funext z
    by_cases hz : z ∈ ball x m <;> simp [w', hz]
  have h₁ (z : s.LevelSite true i) : ‖w' z‖ ≤ M := by
    dsimp only [w']
    split
    · exact hsize _ (by assumption)
    · simpa using hM
  rcases hM.eq_or_lt with h | h
  · have he : w' = 0 := funext fun z => norm_le_zero_iff.1 ((h₁ z).trans_eq h.symm)
    rw [he, map_zero, norm_zero, ← h]
    simp
  have hbound := hder q hq (M⁻¹ • w') fun z => by
    constructor
    · rw [Pi.smul_apply, real_inner_smul_right]
      unfold w'
      split <;> simp [hw]
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h.le)]
      exact (inv_mul_le_one_of_le₀ (h₁ z) h.le).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h.le)] at hbound
  exact (inv_mul_le_iff₀ h).1 hbound

/-- The masked remainder is `C¹` near all configurations. Its derivative in a
tangent direction costs a polynomial in the patch size times the previous derivative bound. -/
theorem clippedRemainder_derivative (χ : PassProfile 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {s : Schedule} {hs : s.Valid} {l m : ℕ} {i₀ i₁ i : Fin (s.J+1)}
      {x : s.LevelSite true i} {mode : Option Bool} {ε a B : ℝ} {S : SmoothTests s l},
    i₀ < i → i ≤ i₁ → S.Regular hs mode i₀ i₁ m ε B →
    0 < ε → 0 ≤ a → 100*m*ε ≤ 1 → 4*m < s.sideAt true i →
    S.derivativeLe hs i x m ε a →
    letI := s.levelNeZero hs true i
    ∀ q : Level s true i,
      let F := normalizedExtension (clippedRemainder hs S χ i x m ε)
      ContDiffAt ℝ 1 F (ambientConfig q) ∧
      ‖clippedRemainder hs S χ i x m ε q‖ ≤ 12*m*ε*a ∧
      ∀ w : s.LevelSite true i → Amb s.n,
        (∀ z, inner ℝ (q z : Amb s.n) (w z) = 0) →
        ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball x m, ‖w z‖ ≤ M) →
        ‖fderiv ℝ F (ambientConfig q) w‖ ≤ (1 + 24*C*m*(internalBonds hs i x m).card) * a * M := by
  obtain ⟨C, hC, hm⟩ := chordMask_derivative χ
  refine ⟨C, hC, ?_⟩
  intro s hs l m i₀ i₁ i x mode ε a B S hi₀ hi₁ hreg hε ha hscale hside hder q F
  have := s.levelNeZero hs true i
  let p := ambientConfig q
  let ρ : Level s true i → ℝ := chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip
  let G := S.remainder i x
  have hF : F = fun v => normalizedExtension ρ v • normalizedExtension G v :=
    normalizedExtension_smul _ _
  obtain ⟨hρ, hρ'⟩ := hm hε (internalBonds hs i x m) Prod.fst Bond.tip q
  obtain ⟨hzero, hloc, U, hU, hgood, hG⟩ := CalCancelAnalytic.remainder_regular S hreg i hi₀ hi₁ x
  by_cases hq : cancelGood i x m ε q
  · have hd := hG.contDiffAt (hU.mem_nhds (hgood q hq))
    have hsmall₀ := CalCancelRemainder.proof s hs l S i x m ε a hε ha hscale hside hzero hloc
      ⟨U, hU, hgood, hG⟩ hder q hq
    have hsmall : ‖G q‖ ≤ 12*m*ε*a := hsmall₀
    have hv : ‖ρ q‖ ≤ 1 := by
      have h := chordMask_bounds χ ε (internalBonds hs i x m) Prod.fst Bond.tip q
      simpa [ρ, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    refine ⟨hF.symm ▸ (hρ.of_le (by simp)).smul hd, ?_, fun w hw M hM hwM => ?_⟩
    · change ‖ρ q • G q‖ ≤ _
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hsmall
    have hdG := derivative_remainder_patch hq ha hM hder hloc
      (hd.differentiableAt one_ne_zero) w hw hwM
    have h := (hρ.differentiableAt (by simp)).hasFDerivAt.smul
      (hd.differentiableAt one_ne_zero).hasFDerivAt
    rw [hF]
    change ‖fderiv ℝ (normalizedExtension ρ • normalizedExtension G) (ambientConfig q) w‖ ≤ _
    rw [h.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    change ‖normalizedExtension ρ (fun z => (q z : Amb s.n)) • _ +
      _ • normalizedExtension G (fun z => (q z : Amb s.n))‖ ≤ _
    rw [CompactMinimumComparison.normalizedExtension_coe,
      CompactMinimumComparison.normalizedExtension_coe]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hsum : (∑ e ∈ internalBonds hs i x m, ‖w e.1 - w e.tip‖) ≤
        (internalBonds hs i x m).card * (2*M) := by
      calc
        _ ≤ ∑ _ ∈ internalBonds hs i x m, 2*M := Finset.sum_le_sum fun e he => by
          obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 he).2
          simpa only [two_mul] using (norm_sub_le _ _).trans (add_le_add (hwM _ h₁) (hwM _ h₂))
        _ = _ := by simp [nsmul_eq_mul]
    have hm₀ := (hρ' w hw).trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ C/ε))
    calc
      _ ≤ M * a + ((C / ε) * ((internalBonds hs i x m).card * (2*M))) * (12*m*ε*a) :=
        add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hv).trans hdG)
          (mul_le_mul hm₀ hsmall (norm_nonneg _) (by positivity))
      _ = _ := by field_simp; ring
  · have he := clipped_eventually_zero (hs := hs) hε hq (S := S) (χ := χ)
    have hv := he.eq_of_nhds
    change F (ambientConfig q) = _ at hv
    have hf0 : fderiv ℝ F (ambientConfig q) = 0 := by
      have hc := hasFDerivAt_const (𝕜 := ℝ) (0 : Tensor s.n l) (ambientConfig q)
      exact (hc.congr_of_eventuallyEq he).fderiv
    change normalizedExtension (clippedRemainder hs S χ i x m ε)
        (fun z => (q z : Amb s.n)) = 0 at hv
    rw [CompactMinimumComparison.normalizedExtension_coe] at hv
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_, fun w _ M hM _ => ?_⟩
    · rw [hv, norm_zero]
      positivity
    · rw [hf0, zero_apply, norm_zero]
      positivity

end
end SigmaModel.CalCancelContraction
