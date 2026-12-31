module

public import SigmaModel.Statements.JoinCont.LinearCut
public import SigmaModel.Proofs.Geom.Energy.Anisotropic
public import SigmaModel.Proofs.Geom.Energy.Cutoff
public import SigmaModel.Proofs.Geom.Profile.Family
public import SigmaModel.Proofs.JoinCont.RoundLinear.Glue
public import Mathlib.MeasureTheory.Group.Integral

/-!
# `JoinContRoundLinear` (C4 (3), P2:L4146–4152, L4508–4510)

Each cut linear profile is moved along the matrix path of `JoinContLinearRounding`, which ends
at `k • O`; the cut profile of the chart `k • O` at scale `η` is the round profile of the frame
`O` at scale `η / k`. The uncut energy does not increase along the path and does not depend on
the scale, so by `InsertionCutoffEnergy` each disk costs at most `2 C₀ / Q²`.

`JoinContLinearRounding` is an open input, taken by name.
-/

public section

open MeasureTheory Set Metric
open scoped Topology

namespace SigmaModel

noncomputable section

namespace JoinContRoundLinear

/-- The chart `k • O` at scale `t` is the chart `O` at scale `t / k`. -/
theorem insertionProfile_smul_chart (ψ : ℝ → ℝ) (R t : ℝ) {k : ℝ} (hk : k ≠ 0)
    {A O : E2 ≃L[ℝ] E2} (h : ∀ u, A u = k • O u) (x : E2) :
    insertionProfile ψ R t A x = insertionProfile ψ R (t / k) O x := by
  have hd : ‖k • O x‖ ^ 2 + (t * ψ (‖x‖ / R)) ^ 2 =
      k ^ 2 * (‖O x‖ ^ 2 + (t / k * ψ (‖x‖ / R)) ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have hq (a b d : ℝ) (hab : a = k ^ 2 * b) : a / (k ^ 2 * d) = b / d := by
    rw [hab, mul_div_mul_left _ _ (pow_ne_zero 2 hk)]
  unfold insertionProfile
  dsimp only
  rw [h x, hd]
  congr 1
  ext j
  fin_cases j
  · refine hq _ _ _ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  · refine hq _ _ _ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  · refine hq _ _ _ ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp

/-- The energy of the uncut profile does not depend on its scale. -/
theorem insertionEnergy_uncut_scale (A : E2 ≃L[ℝ] E2) {t : ℝ} (ht : 0 < t) :
    insertionEnergy (insertionProfile (fun _ => 1) 1 t A) =
      insertionEnergy (insertionProfile (fun _ => 1) 1 1 A) := by
  rw [(InsertionAnisotropicEnergy.proof A t ht).2.2,
    (InsertionAnisotropicEnergy.proof A 1 one_pos).2.2]

/-- The energy of the glued field exceeds that of `v` by at most the sum of the changes of the
energies of the profiles. -/
theorem energy_glue_le {m : ℕ} {z : Fin m → E2} {q : Fin m → ℝ → E2 → Amb 3}
    {v : JoinContField} {a b R : ℝ} (h : Patch z q v a b) (hv : JoinContRegular R v)
    (hsub : ∀ i, closedBall (z i) b ⊆ joinContDisk R) (s c : ℝ)
    (hint : ∀ i, Integrable (insertionEnergyDensity (q i s)))
    (hint₀ : ∀ i, Integrable (insertionEnergyDensity (q i 0)))
    (hle : ∀ i, insertionEnergy (q i s) - insertionEnergy (q i 0) ≤ c) :
    joinContEnergy (glue z q v s) (joinContDisk R) ≤
      joinContEnergy v (joinContDisk R) + m * c := by
  have hbase : IntegrableOn (insertionEnergyDensity v) (joinContDisk R) := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      ((continuousOn_density (s := joinContRegion R) isOpen_ball hv.1).mono ?_)
    exact closedBall_subset_ball (by linarith)
  let g : Fin m → E2 → ℝ := fun i y =>
    insertionEnergyDensity (q i s) y - insertionEnergyDensity (q i 0) y
  have hg (i : Fin m) : Integrable (g i) := (hint i).sub (hint₀ i)
  have hgz (i : Fin m) : Integrable (fun x => g i (x - z i)) := (hg i).comp_sub_right (z i)
  have hone (i : Fin m) : ∫ x in joinContDisk R, g i (x - z i) =
      insertionEnergy (q i s) - insertionEnergy (q i 0) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_right_eq_self (g i),
      integral_sub (hint i) (hint₀ i), insertionEnergy, insertionEnergy]
    intro x hx
    have hxb : x ∉ closedBall (z i) b := fun hb => hx (hsub i hb)
    rw [mem_closedBall, dist_eq_norm, not_le] at hxb
    have hxa := h.lt.trans hxb
    simp only [g]
    rw [density_eq_zero_of_far (h.far i s) hxa, density_eq_zero_of_far (h.far i 0) hxa,
      sub_self]
  have hsum : IntegrableOn (fun x => ∑ i, g i (x - z i)) (joinContDisk R) :=
    integrable_finsetSum _ fun i _ => (hgz i).integrableOn
  have heq : joinContEnergy (glue z q v s) (joinContDisk R) =
      joinContEnergy v (joinContDisk R) +
        ∑ i, (insertionEnergy (q i s) - insertionEnergy (q i 0)) := by
    unfold joinContEnergy
    rw [integral_congr_ae (Filter.Eventually.of_forall (density_glue h s)),
      integral_add hbase hsum, integral_finsetSum _ fun i _ => (hgz i).integrableOn]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => hone i)
  rw [heq]
  gcongr
  calc ∑ i, (insertionEnergy (q i s) - insertionEnergy (q i 0)) ≤ ∑ _i : Fin m, c :=
        Finset.sum_le_sum fun i _ => hle i
    _ = m * c := by simp

end JoinContRoundLinear

open JoinContRoundLinear

/-- P2:L4146–4152: the cut linear profiles are deformed into round ones. -/
theorem JoinContRoundLinear.proof_of (h₁ : JoinContLinearRounding.Stmt) :
    JoinContRoundLinear.Stmt := by
  intro ψ hψ K hK
  obtain ⟨C₀, hC₀, hcut⟩ := InsertionCutoffEnergy.proof ψ hψ K hK
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro R r Q η hr hrR hKQ hη m z A hA v hv hfam
  obtain ⟨hsub, hdisj, hprof, hflat⟩ := hfam
  have hK0 : 0 < K := by linarith
  have hQ : 1 ≤ Q := hK.trans hKQ
  have hQ0 : 0 < Q := by linarith
  have hQη : 0 < Q * η := mul_pos hQ0 hη
  choose k O B hk1 _ hB0 hB1 hBs hBb using fun i =>
    (h₁ K hK (A i) (hA i).1 (hA i).2).2
  have hk (i : Fin m) : 0 < k i := lt_of_lt_of_le (by positivity) (hk1 i)
  obtain ⟨q, hq⟩ : ∃ q : Fin m → ℝ → E2 → Amb 3,
      ∀ i s, q i s = insertionProfile ψ (Q * η) η (B i s) := ⟨_, fun _ _ => rfl⟩
  have hfamq (i : Fin m) := InsertionProfileFamily.proof ψ hψ univ isOpen_univ
    (fun _ => Q * η) (fun _ => η) (B i) contDiffOn_const contDiffOn_const (hBs i).contDiffOn
    (fun _ _ => hQη)
  have hsm (i : Fin m) : ContDiff ℝ 2 (fun p : ℝ × E2 => q i p.1 p.2) := by
    have hset : {p : ℝ × E2 | p.1 ∈ (univ : Set ℝ) ∧ (0 < η ∨ p.2 ≠ 0)} = univ :=
      eq_univ_of_forall fun p => ⟨mem_univ _, Or.inl hη⟩
    have := (hfamq i).1
    rw [hset, contDiffOn_univ] at this
    simp only [hq]
    exact this.of_le (WithTop.coe_le_coe.2 le_top)
  have hpatch : Patch z q v (2 * (Q * η)) (3 * Q * η) := by
    refine ⟨by linarith, hdisj, fun i s y hy => ?_, fun i x hx => ?_⟩
    · rw [hq]
      exact ((hfamq i).2 s (mem_univ _) y).2 hy
    · rw [hq, hB0]
      exact hprof i x hx
  have hunit (s : ℝ) (i : Fin m) (y : E2) : ‖q i s y‖ = 1 := by
    rw [hq]
    exact ((hfamq i).2 s (mem_univ _) y).1 (Or.inl hη)
  have houtside (s : ℝ) {x : E2} (hx : x ∉ ball (0 : E2) r) : glue z q v s x = v x :=
    glue_of_notMem hpatch s fun i hi => hx (hsub i hi)
  -- the path is jointly `C²` and unit valued
  have hat (s : ℝ) (x : E2) (hx : x ∈ joinContRegion R) :
      ContDiffAt ℝ 2 (fun tx : ℝ × E2 => glue z q v tx.1 tx.2) (s, x) := by
    have hvat : ContDiffAt ℝ 2 v x := hv.1.contDiffAt (isOpen_ball.mem_nhds hx)
    refine (hvat.comp (s, x) contDiffAt_snd).add (ContDiffAt.sum fun i _ => ?_)
    have h1 : ContDiff ℝ 2 (fun tx : ℝ × E2 => q i tx.1 (tx.2 - z i)) :=
      (hsm i).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    have h2 : ContDiff ℝ 2 (fun tx : ℝ × E2 => q i 0 (tx.2 - z i)) :=
      (hsm i).comp (contDiff_const.prodMk (contDiff_snd.sub contDiff_const))
    exact (h1.sub h2).contDiffAt
  have hnorm (s : ℝ) (x : E2) (hx : x ∈ joinContRegion R) : ‖glue z q v s x‖ = 1 := by
    by_cases hc : ∃ i, x ∈ closedBall (z i) (3 * Q * η)
    · obtain ⟨i, hi⟩ := hc
      rw [glue_of_mem hpatch s hi]
      exact hunit s i _
    · rw [glue_of_notMem hpatch s (not_exists.1 hc)]
      exact hv.2 x hx
  -- the energy bound
  have henergy (s : ℝ) : joinContEnergy (glue z q v s) (joinContDisk R) ≤
      joinContEnergy v (joinContDisk R) + 2 * C₀ * m / Q ^ 2 := by
    have hcutq (s : ℝ) (i : Fin m) : Integrable (insertionEnergyDensity (q i s)) ∧
        |insertionEnergy (q i s) -
          insertionEnergy (insertionProfile (fun _ => 1) 1 η (B i s))| ≤ C₀ / Q ^ 2 := by
      have := hcut (B i s) (hBb i s).1 (hBb i s).2.1 Q η hQ hη
      rw [hq]
      exact ⟨this.1, this.2.2⟩
    have hdisk (i : Fin m) : closedBall (z i) (3 * Q * η) ⊆ joinContDisk R :=
      (hsub i).trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le))
    have hle (i : Fin m) :
        insertionEnergy (q i s) - insertionEnergy (q i 0) ≤ 2 * C₀ / Q ^ 2 := by
      have h1 := (abs_le.1 (hcutq s i).2).2
      have h2 := (abs_le.1 (hcutq 0 i).2).1
      have h3 := (hBb i s).2.2.2
      rw [insertionEnergy_uncut_scale _ hη] at h1 h2
      rw [hB0] at h2
      have h4 : 2 * C₀ / Q ^ 2 = C₀ / Q ^ 2 + C₀ / Q ^ 2 := by ring
      linarith
    refine (energy_glue_le hpatch hv hdisk s _ (fun i => (hcutq s i).1)
      (fun i => (hcutq 0 i).1) hle).trans_eq ?_
    ring
  have hhom : JoinContHomotopy R (ball 0 r)
      (joinContEnergy v (joinContDisk R) + 2 * C₀ * m / Q ^ 2)
      (glue z q v 0) (glue z q v 1) (glue z q v) := by
    refine homotopy_of_contDiffAt (ρ := r) (fun s _ x hx => hat s x hx)
      (fun s _ x hx => hnorm s x hx) (by linarith) (fun s _ t _ x hx => ?_)
      (fun s _ x hx => ?_) (fun s _ => henergy s)
    · have hx' : x ∉ ball (0 : E2) r := by
        rw [mem_ball_zero_iff, not_lt]
        exact hx.le
      rw [houtside s hx', houtside t hx']
    · rw [houtside s hx, houtside 0 hx]
  rw [glue_zero] at hhom
  -- the endpoint is a family of round profiles
  have hD (i : Fin m) : Q * k i * (η / k i) = Q * η := by
    have := (hk i).ne'
    field_simp
  have hrad (i : Fin m) : 3 * (Q * k i) * (η / k i) = 3 * Q * η := by
    rw [mul_assoc, hD, mul_assoc]
  refine ⟨glue z q v 1, fun i => η / k i, fun i => Q * k i, O, glue z q v, hD,
    ⟨fun i => ?_, fun i j hij => ?_, fun i x hx => ?_, fun x hx hfar => ?_⟩, hhom⟩
  · have hle : Q / K ≤ Q * k i := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hk1 i) hQ0.le
    have hone : 1 ≤ Q / K := (one_le_div hK0).2 hKQ
    refine ⟨div_pos hη (hk i), hone.trans hle, hle, ?_⟩
    rw [hrad]
    exact hsub i
  · rw [hrad, hrad]
    exact hdisj i j hij
  · rw [hrad] at hx
    rw [glue_of_mem hpatch 1 hx, hq, hD]
    exact insertionProfile_smul_chart ψ _ _ (hk i).ne'
      (fun u => by simpa using DFunLike.congr_fun (hB1 i) u) _
  · simp only [hrad] at hfar
    rw [glue_of_notMem hpatch 1 hfar]
    exact hflat x hx hfar

end

end SigmaModel
