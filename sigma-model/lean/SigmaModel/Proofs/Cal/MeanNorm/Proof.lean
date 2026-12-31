module

public import SigmaModel.Statements.Cal.ProductSteps
public import SigmaModel.Proofs.Cal.MeanNorm.Blocks
public import SigmaModel.Proofs.Cal.MeanNorm.NormNearOne
public import SigmaModel.Proofs.Cal.MeanNorm.Tower

/-!
# `CalMeanNorm`, P2:L5097–5103
The second moment of the block spin of the reference experiment relative to the strength. Only the
microscopic marginal of the run is used. The block spin is `B^ν` times the normalized mean of the
spin means of Paper 1, with `B` the strength of a tower of Paper 1 stopped at a strength fixed by
the rules; that mean has length one up to the noise, and `B` differs from the strength `b` of the
chain by a constant.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal CalMeanNorm

/-- The block spin of the run, read on the microscopic marginal, is `B^ν` times the normalized
mean of Paper 1. -/
private theorem block_moment {s : Schedule} {hs : s.Valid} (P : Measure (Run s true))
    (hP : letI : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
      P.map Run.q = torusLaw s.β (s.sideAt true 0) (s.sideAt true 0) s.n)
    (i : Fin (s.J + 1)) (x : s.LevelSite true i) {B : ℝ} (hB : 0 < B) (hβ : 0 < s.β) :
    letI : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
    euclidLp P 2 (fun v => v.X hs i x) = B ^ spinNu s.n 1 *
      (eLpNorm (fun q => ‖mobMean (mobAmplitude s.n s.β B)
        (square (t := s.sideAt true 0) (w := s.sideAt true 0)
          (((((s.L ^ i.val : ℕ) : ℤ) * (x.1.val : ℤ) : ℤ) : ZMod (s.sideAt true 0)),
            ((((s.L ^ i.val : ℕ) : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod (s.sideAt true 0)))
          (s.L ^ i.val)) q‖) 2
        (torusLaw s.β (s.sideAt true 0) (s.sideAt true 0) s.n)).toReal := by
  let _ : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
  let _ : NeZero (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) := s.levelNeZero hs true 0
  let _ := s.levelNeZero hs true i
  set Q := square (t := s.sideAt true 0) (w := s.sideAt true 0)
    (((((s.L ^ i.val : ℕ) : ℤ) * (x.1.val : ℤ) : ℤ) : ZMod (s.sideAt true 0)),
      ((((s.L ^ i.val : ℕ) : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod (s.sideAt true 0)))
    (s.L ^ i.val) with hQ
  set Z := mobAmplitude s.n s.β B with hZ
  have hZ0 : 0 < Z := by
    rw [hZ, mobAmplitude, spinAmplitude]
    exact rpow_pos_of_pos (div_pos hB hβ) _
  have hZB : s.β ^ spinNu s.n 1 * Z = B ^ spinNu s.n 1 := by
    rw [hZ, mobAmplitude, spinAmplitude, div_rpow hB.le hβ.le]
    exact mul_div_cancel₀ _ (rpow_pos_of_pos hβ _).ne'
  let F (q : Config (Site (s.sideAt true 0) (s.sideAt true 0)) s.n) : Amb s.n :=
    B ^ spinNu s.n 1 • mobMean Z Q q
  have hF : Measurable F := by
    change Measurable (fun q => B ^ spinNu s.n 1 • mobMean Z Q q)
    exact (MobMeanProof.measurable_mobMean Z Q).const_smul (B ^ spinNu s.n 1)
  have hX : (fun v : Run s true => v.X hs i x) = F ∘ Run.q := by
    funext v
    have hD : descendants s hs true 0 i {x} = Q := descendants_eq_square s hs i x
    change s.β ^ spinNu s.n 1 • (((descendants s hs true 0 i {x}).card : ℝ)⁻¹ •
        ∑ y ∈ descendants s hs true 0 i {x}, (v.q y : Amb s.n)) =
      B ^ spinNu s.n 1 • ((Z * Q.card)⁻¹ • ∑ y ∈ Q, (v.q y : Amb s.n))
    rw [hD, ← hZB, smul_smul, smul_smul]
    congr 1
    rw [mul_inv, mul_assoc, mul_inv_cancel_left₀ hZ0.ne']
    rfl
  have hq : Measurable (Run.q : Run s true → Level s true 0) := measurable_fst.comp measurable_fst
  have hmap : eLpNorm (F ∘ Run.q) 2 P =
      eLpNorm F 2 (torusLaw s.β (s.sideAt true 0) (s.sideAt true 0) s.n) :=
    (eLpNorm_map_measure (p := 2) (g := F) (f := Run.q) (μ := P) hF.aestronglyMeasurable
      hq.aemeasurable).symm.trans (congrArg (fun ν => eLpNorm F 2 ν) hP)
  have hsmul : eLpNorm F 2 (torusLaw s.β (s.sideAt true 0) (s.sideAt true 0) s.n) =
      ENNReal.ofReal (B ^ spinNu s.n 1) * eLpNorm (fun q => ‖mobMean Z Q q‖) 2
        (torusLaw s.β (s.sideAt true 0) (s.sideAt true 0) s.n) := by
    rw [eLpNorm_norm _ (MobMeanProof.measurable_mobMean _ _).aestronglyMeasurable,
      ← Real.enorm_of_nonneg (rpow_nonneg hB.le _)]
    change eLpNorm (B ^ spinNu s.n 1 • fun q => mobMean Z Q q) 2 _ = _
    exact eLpNorm_const_smul _ _ _ _
  rw [euclidLp, hX]
  change (eLpNorm (F ∘ Run.q) 2 P).toReal = _
  rw [hmap, hsmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (rpow_nonneg hB.le _)]

/-- The perturbation of a second moment by the ratio of the two strengths. -/
private theorem ratio_close {b B N ν E C g : ℝ} (hb : 1 ≤ b) (hB : 0 < B) (hE : |b - B| ≤ E)
    (h2E : 2 * E ≤ b) (hνE : 2 * |ν| * E ≤ b) (hC : 0 ≤ C) (hg : g = spinNoise b)
    (hN : |N - 1| ≤ C * g ^ 2) :
    |B ^ ν * N / b ^ ν - 1| ≤ (3 * C + 4 * |ν| * E + 1) * g := by
  have hb0 : 0 < b := by linarith
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have hroot : 1 ≤ sqrt b := Real.one_le_sqrt.mpr hb
  have hg0 : 0 ≤ g := hg ▸ inv_nonneg.mpr (sqrt_nonneg _)
  have hg1 : g ≤ 1 := hg ▸ inv_le_one_of_one_le₀ hroot
  have hbg : b⁻¹ ≤ g := by
    rw [hg, spinNoise]
    refine inv_anti₀ (by linarith) ?_
    rw [sqrt_le_left hb0.le]
    nlinarith
  have ht : |B / b - 1| ≤ E / b := by
    rw [div_sub_one hb0.ne', abs_div, abs_of_pos hb0, abs_sub_comm]
    exact div_le_div_of_nonneg_right hE hb0.le
  have hε : E / b ≤ 1 / 2 := by
    rw [div_le_iff₀ hb0]; linarith
  have hνε : 2 * |ν| * (E / b) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hb0]; exact hνE
  have hT := abs_rpow_sub_one_le ht hε hνε
  set T := (B / b) ^ ν with hTdef
  have hT0 : 0 ≤ T := rpow_nonneg (div_pos hB hb0).le _
  have hT3 : T ≤ 3 := by
    have h := (abs_le.mp hT).2
    linarith
  have he : B ^ ν * N / b ^ ν - 1 = T * (N - 1) + (T - 1) := by
    rw [hTdef, div_rpow hB.le hb0.le]
    ring
  have hN' : |N - 1| ≤ C * g := by
    refine hN.trans (mul_le_mul_of_nonneg_left ?_ hC)
    nlinarith
  have hT' : |T - 1| ≤ 4 * |ν| * E * g := by
    refine hT.trans ?_
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hbg (mul_nonneg (by positivity) hE0)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hT0]
  have h := mul_le_mul hT3 hN' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  linarith

/-- P2:L5097–5103: the second moment of the block spin relative to the strength. -/
theorem CalMeanNorm.proof : CalMeanNorm.Stmt := by
  intro k hk3 hbump _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨L₀, hL₀, hmean⟩ := mean_length k.n hk3 k.φ hbump
  refine ⟨L₀, by omega, fun L hL hdy core hcore hcoreL _ _ _ _ _ _ _ => ?_⟩
  refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr hvalid _ _ _ _ _ _ _ => ?_⟩⟩
  have hrn : r.n = k.n := by
    rw [show r.n = core.n from congrArg RuleCore.n hr]
    exact congrArg Prod.fst hcore
  have hrL : r.L = L := (congrArg RuleCore.L hr).trans hcoreL
  have hC₁ : 0 < r.C₁ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, h, -⟩ := hvalid
    exact h
  have : NeZero L := ⟨by omega⟩
  obtain ⟨H₀, B₀, Ee, Cm, hH₀, hB₀, hEe, hCm, hmean⟩ := hmean L hL hdy r.C₁ hC₁.le
  let ν := spinNu k.n 1
  let H₁ := max H₀ (max (2 * Ee) (2 * |ν| * Ee))
  refine ⟨H₁, B₀, 3 * Cm + 4 * |ν| * Ee + 1, hH₀.trans (le_max_left _ _), hB₀,
    by positivity, fun s hs D hH E hE i hroom x => ?_⟩
  have hsn : s.n = k.n := hE.1.1.trans hrn
  have hsL : s.L = L := hE.1.2.1.trans hrL
  have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
  have hlaw := hE.2.2.2.2.2.1.1
  have hi : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  have hHb : s.H ≤ D.b i.val := hclock.2.2.1 i.val hi
  have hstep := (hclock.2.2.2.2.1 i.val hi).1
  have hH1 : (1 : ℝ) ≤ s.H := hs.2.2.2.2.1
  have hHβ : s.H ≤ s.β := hs.2.2.2.2.2.1
  have hβ : 0 < s.β := by linarith
  have h1b : H₁ ≤ D.b i.val := hH.trans hHb
  simp only [H₁, max_le_iff] at h1b
  obtain ⟨hb₀, h2E, hνE⟩ := h1b
  have hb1 : 1 ≤ D.b i.val := hH₀.trans hb₀
  have hm : 1 ≤ referenceTerminal s.mesh s.R s.J s.L := by
    have h := hs.2.2.2.2.2.2.2.2.1 true s.J le_rfl
    rw [sideAt_true, Nat.sub_self, pow_zero, mul_one] at h
    omega
  have hlen : ((i.val + depth i : ℕ) : ℝ) * log L ≤
      logLength s.n s.β - logLength s.n s.H := by
    have hJ : i.val + depth i = s.J := by
      unfold depth; omega
    have hlogL : 0 < log (L : ℝ) := log_pos (by exact_mod_cast (show 1 < L by omega))
    have h8 := hs.2.2.2.2.2.2.2.1
    have hfloor : (s.J : ℝ) ≤ (logLength s.n s.β - logLength s.n s.H - s.D₀) / log s.L :=
      Nat.floor_le (div_nonneg h8 (log_natCast_nonneg _))
    rw [hsL] at hfloor
    rw [hJ]
    have h := (le_div_iff₀ hlogL).mp hfloor
    have h7 : 0 ≤ s.D₀ := hs.2.2.2.2.2.2.1
    linarith
  rw [hsn] at hlen hstep
  rw [hsL] at hstep
  obtain ⟨B, hB, hbB, hmom⟩ := hmean s.β s.H (D.b i.val) i.val (depth i)
    (referenceTerminal s.mesh s.R s.J s.L) ((le_max_left _ _).trans hH) hHβ hHb hm hlen hstep
    hroom
  let _ : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
  have hR : s.sideAt true 0 =
      s.L ^ i.val * (referenceTerminal s.mesh s.R s.J s.L * s.L ^ depth i) := by
    rw [sideAt_zero s hi, sideAt_true, mul_comm]
    rfl
  have hmom' := hmom (s.sideAt true 0) (hsL ▸ hR)
    (fun μ => ![(x.1.val : ℤ), (x.2.val : ℤ)] μ)
  rw [← hsn, ← hsL] at hmom'
  have : IsProbabilityMeasure (torusLaw s.β (s.sideAt true 0) (s.sideAt true 0) s.n) :=
    isProbabilityMeasure_torusLaw (by omega) _ _ _
  have hN := CalMeanNorm.abs_norm_sub_one_le one_le_two
    ((MobMeanProof.measurable_mobMean _ _).norm.aestronglyMeasurable)
    (mul_nonneg hCm.le (sq_nonneg _)) hmom'
  rw [block_moment E.P hlaw i x hB hβ, hsn]
  refine ratio_close hb1 hB hbB h2E hνE hCm.le rfl ?_
  rw [hsn] at hN
  exact hN

end SigmaModel
