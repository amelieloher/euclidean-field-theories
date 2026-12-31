module

public import SigmaModel.Statements.Step.Printed
public import SigmaModel.Statements.Step.RestoreAssembly
import SigmaModel.Proofs.Exp.CoverChanges.Proof
import SigmaModel.Proofs.Step.BulkTests.Proof
import SigmaModel.Proofs.Step.Induction.Closed.Restore

/-! `RestorePrinted.Stmt` (l.step.restore, L2002). The cover norm is the one given by
`CoverChanges`, whose constant depends on the exponent only. -/

public section

open scoped Matrix

namespace SigmaModel

/-- The assembly of `Statements/Step/RestoreAssembly.lean`, keeping the constant of
`CoverChanges` in the cover norm. -/
theorem restoreDisk_printed (h1 : ExpLogDisk.Stmt) (h2 : CoverChanges.Stmt) (h3 : RawError.Stmt)
    (h4 : RestoreBounds.Stmt) (h5 : RestoreStructure.Stmt) (h6 : RestoreExponent.Stmt)
    (h7 : ChangeBounds.Stmt) (htests : RawBulkTests.Stmt) (hS : LargeStep.Stmt) :
    RestorePrinted.At true := by
  intro n Cl s hn hCl hs
  have hn2 : 2 ≤ n := by omega
  obtain ⟨s₁, Cc, hs₁, hCc, cover⟩ := h2 s hs
  obtain ⟨Cs, hCs, raw⟩ := h3 n Cl s hn hCl hs
  obtain ⟨C₁, hC₁, bounds⟩ := h4 n Cl s hn hCl hs
  have hs₁0 : 0 ≤ s₁ := hs.trans hs₁
  -- the part of p.exp.log which is used
  have exp : ForBulk (disk := true) n Cl fun {𝕜} _ {G G'} _ _ _ _ r _ _ _ _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' s₁ (X.eps ^ (1 / 4 : ℝ)) ∧
      X.coverOut.IsRegular X.T' X.M' X.u' s₁ (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) ∧
      ∀ [Fintype G] [Fintype G'] (vol : 𝕜) (V : Config G' n),
        X.g.observe X.T X.T' X.b
            (X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K) V =
          X.T'.densityForm X.S (X.lvl + 1) X.sym X.b X.u' 0 (X.volOut n vol) X.smoothOut
            X.coverOut V :=
    Uniformly.mono hn2 (ForDiskSteps.forBulk hn2 (h1 n Cl s₁ hn hCl hs₁0))
      fun _ _ _ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO =>
        let H := h 𝕜 G G' D X r δ κ w hO
        ⟨H.1, H.2.2.2.1, H.2.2.2.2⟩
  have mraw : BulkMono (disk := true) n fun {𝕜} _ {_ _} _ _ m K r δ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let N := (X₀.restoration D h).nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
        ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe X.T' r X₀.M' X₀.u' s
          (Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m) :=
    fun _ _ _ _ _ _ _ _ X₀ _ _ _ _ m m' K K' hX hm hK hK' _ h e v hf => (h e v hf).mono
      (add_le_add le_rfl (hX.error_le hm (zero_le_one.trans hK) hK' (pow_nonneg hX.eps_pos.le _)))
  have mchange : BulkMono (disk := true) n fun {_} _ {_ G'} _ _ m K _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let A := (X₀.restoration D h).changeOn X.T' X.smoothOut
        (∀ P, Measurable (A P)) ∧ (∀ P, DependsOn (A P) (P : Set G')) ∧
          (∀ P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, A P (rotConfig g V) = A P V) ∧
          (∀ P V, A P V ≠ 0 → P.Nonempty ∧ X.T'.Connected P ∧
            ∃ f ∈ X.T'.bondsIn P, X₀.u' < ‖X.T'.diff V f‖) ∧
          ∃ d : Finset G' → ℝ, (∀ P V, ‖A P V‖ ≤ d P) ∧
            SiteLe X.T' X₀.M' s₁ id d (K * X₀.eps ^ (1 / 4 : ℝ) * X₀.big ^ m) := by
    intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hK' _ h e v hf
    obtain ⟨a1, a2, a3, a4, d, a5, a6⟩ := h e v hf
    exact ⟨a1, a2, a3, a4, d, a5, fun y Y hY => (a6 y Y hY).trans
      (hX.error_le hm (zero_le_one.trans hK) hK' (Real.rpow_nonneg hX.eps_pos.le _))⟩
  have mbounds : BulkMono (disk := true) n fun {𝕜} _ {_ _} _ _ _ K r _ _ _ X₀ D X =>
      |X₀.increment n| ≤ K ∧ ∀ (e v : Amb n) (h : IsFrame e v) (R₀ : ℝ), 0 ≤ R₀ → R₀ ≤ 1 →
        let R := X₀.restoration D h
        let N := R.nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
        ((R.raw - N).gather Periods.plane X₀.M').NormLe Periods.plane r X₀.M' X₀.u' s R₀ →
        (X₀.u' ^ 2 * ‖R.shift - ((X₀.increment n : ℝ) : 𝕜)‖ ≤ C₁ * R₀) ∧
        (R.RawTestsSummable → ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
          ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe
            X.T' r X₀.M' X₀.u' s R₀ →
              (R.smoothOn X.T' X.smoothOut).NormLe X.T' r X₀.M' X₀.u' s (C₁ * R₀)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK' _ h => ⟨h.1.trans hK', h.2⟩
  have m5 := (h6 n Cl hn hCl).and hn2 (h7 n Cl s₁ hn hCl hs₁0)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange
  have m4 := (h5 n Cl hn hCl).and hn2 m5
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange)
  have m3 := bounds.and hn2 m4 mbounds
    (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange))
  have m2 := raw.and hn2 m3 mraw
    (mbounds.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange)))
  have all := exp.and hn2 m2 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (mraw.and (mbounds.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange))))
  refine ⟨C₁ * Cs, Cc, by positivity, zero_lt_one.trans_le hCc, all.step hS hn
    (fun m => 4 * (m + 2)) id
        (fun _ K => (Cc * K) ^ 4 + 32 * C₁ * (Cs + K) + 8 * K)
    (fun _ K => C₁ * K + K + Cc) ?_ ?_⟩
  · intro _ K hK
    nlinarith [mul_nonneg (zero_le_one.trans hC₁) (zero_le_one.trans hK)]
  intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m K hK hL hO hX hP
  refine ⟨hX.2.2.1.1.trans (by
    nlinarith [mul_nonneg (zero_le_one.trans hC₁) (zero_le_one.trans hK)]), ?_⟩
  intro e v hf
  obtain rfl := hO.data
  have hN := hL.normal
  have he := hN.eps_pos
  have hB : 0 ≤ X.big := zero_le_one.trans hN.big
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hCK : 1 ≤ Cc * K := one_le_mul_of_one_le_of_one_le hCc hK
  have hM' : 1 ≤ X.M' := by exact_mod_cast (le_max_left _ _).trans hL.range.2
  have hu' : 0 < X.u' := hL.ratioU.1.trans_le hL.ratioU.2.1
  have hMB : (X.M' : ℝ) ≤ X.big := by
    have h1 : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hL.ratioM.1
    unfold StepData.big; linarith [hL.one_le_p]
  -- the error `R₁`
  set R₁ := Cs / (X.g.side : ℝ) ^ 2 * δ + K * X.eps ^ 6 * X.big ^ m with hR₁
  have hδ := hO.regular.small
  have hR0 : 0 ≤ R₁ := by have := hδ.1; positivity
  have hRmajor : R₁ ≤ (Cs + K) * X.big ^ (4 * (m + 2)) * X.eps := by
    have h1 : Cs / (X.g.side : ℝ) ^ 2 * δ ≤ Cs * X.eps := by
      refine mul_le_mul ?_ (hδ.2.trans hN.inv_sq_le) hδ.1 hCs.le
      rcases Nat.eq_zero_or_pos X.g.side with h0 | h0
      · simp [h0, hCs.le]
      · exact div_le_self hCs.le (one_le_pow₀ (by exact_mod_cast h0))
    have hp : X.big ^ m ≤ X.big ^ (4 * (m + 2)) := pow_le_pow_right₀ hN.big (by omega)
    have h2 : K * X.eps ^ 6 * X.big ^ m ≤ K * X.big ^ (4 * (m + 2)) * X.eps := by
      calc K * X.eps ^ 6 * X.big ^ m ≤ K * X.eps * X.big ^ (4 * (m + 2)) := by
            gcongr
            exact pow_le_of_le_one he.le hN.eps_le_one (by norm_num)
        _ = _ := by ring
    have h3 : Cs * X.eps ≤ Cs * X.big ^ (4 * (m + 2)) * X.eps := by
      gcongr
      exact le_mul_of_one_le_right hCs.le (one_le_pow₀ hN.big)
    linarith
  have hRsmall : 32 * C₁ * R₁ ≤ 1 := by
    calc
      _ ≤ (32 * C₁ * (Cs + K)) * X.big ^ (4 * (m + 2)) * X.eps := by
        rw [show 32 * C₁ * (Cs + K) * X.big ^ (4 * (m + 2)) * X.eps =
            (32 * C₁) * ((Cs + K) * X.big ^ (4 * (m + 2)) * X.eps) by ring]
        exact mul_le_mul_of_nonneg_left hRmajor (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((show 32 * C₁ * (Cs + K) ≤
          (Cc * K) ^ 4 + 32 * C₁ * (Cs + K) + 8 * K by
            have ha : 0 ≤ (Cc * K) ^ 4 := by positivity
            linarith).trans (le_max_right _ _)) (by positivity)) he.le).trans hL.small
  have hR1 : R₁ ≤ 1 := by
    have hc : 1 ≤ 32 * C₁ := by linarith
    exact (le_mul_of_one_le_left hR0 hc).trans hRsmall
  have hle : C₁ * R₁ ≤ C₁ * Cs / (X.g.side : ℝ) ^ 2 * δ +
      (C₁ * K + K + Cc) * X.eps ^ 6 * X.big ^ m := by
    have : 0 ≤ (K + Cc) * X.eps ^ 6 * X.big ^ m := by positivity
    rw [hR₁]
    calc _ = C₁ * Cs / (X.g.side : ℝ) ^ 2 * δ + C₁ * K * X.eps ^ 6 * X.big ^ m := by ring
      _ ≤ _ := by linarith
  -- the changes and the cover
  have hq : Cc * K * X.eps ^ (1 / 4 : ℝ) * X.big ^ (m + 2) ≤ 1 := by
    refine StepData.IsLarge.quarter hCK ?_ hL
    exact le_trans (le_add_of_nonneg_right (by positivity))
      ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _))
  have hr : 0 ≤ X.eps ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  have hε : Cc * (X.M' : ℝ) ^ 2 * (K * X.eps ^ (1 / 4 : ℝ) * X.big ^ m) ≤ 1 := by
    refine le_trans ?_ hq
    calc _ ≤ Cc * X.big ^ 2 * (K * X.eps ^ (1 / 4 : ℝ) * X.big ^ m) := by gcongr
      _ = _ := by ring
  have hκ : Cc * (X.M' : ℝ) ^ 2 * (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) ≤ 1 := by
    refine le_trans ?_ hε
    have h1 : Real.exp (-√X.p) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have h2 : 1 ≤ K * X.big ^ m := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hN.big)
    calc _ ≤ Cc * (X.M' : ℝ) ^ 2 * (X.eps ^ (1 / 4 : ℝ) * (K * X.big ^ m)) := by
          gcongr
          exact h1.trans h2
      _ = _ := by ring
  obtain ⟨⟨_, e1, e2⟩, r1, b1, st1, x1, c1⟩ := hX
  obtain ⟨⟨eraw, e1', -⟩, r1', b1', st1', -, c1'⟩ := hP
  have r0 := r1' e v hf
  dsimp only [StepData.onPlane, StepData.onTorus] at r0
  rw [Periods.foldTerms_plane] at r0
  obtain ⟨B2, smooth⟩ := b1.2 e v hf R₁ hR0 hR1 r0
  have r0' := r1' e v hf
  have hb := hL.le_strength (A := 8 * K) (by positivity)
    ((le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _))
  have hinc : ‖((X.increment n : ℝ) : 𝕜)‖ ≤ K := by simpa using b1.1
  obtain ⟨tests, hbguard⟩ := bulkExtraction htests (X.restoration D hf)
    (by rcases hO.admits.order with h | h <;> omega) hu' hs₁0 eraw
    (zero_le_one.trans hN.strength) hb hL.strength_mul_threshold_sq hRsmall hinc B2
  have B1 := smooth tests hbguard (r1 e v hf)
  have B1' := (b1'.2 e v hf R₁ hR0 hR1 r0).2 tests hbguard r0'
  obtain ⟨S1, S2, S3, S4⟩ := st1 e v hf
  obtain ⟨S1', -, -, -⟩ := st1' e v hf
  obtain ⟨J1, J2⟩ := joinChanges cover X.T' hu' hM' e1 hκ hε (c1 e v hf)
  obtain ⟨J1', -⟩ := joinChanges cover Periods.plane hu' hM' e1' hκ hε (c1' e v hf)
  refine ⟨BulkPart.isRegular_iff.2 ⟨(TermFamily.isRegular_iff _).2 ⟨hM', S1', B1'.mono hle⟩,
    J1'.mono (mul_assoc _ _ _).symm.le, S2, S3⟩,
    B2.trans hle, (TermFamily.isRegular_iff _).2 ⟨hM', S1, B1.mono hle⟩,
    J1.mono (mul_assoc _ _ _).symm.le, S4, tests, hbguard, ?_⟩
  intro _ _ V
  have key : ∀ (t vol : 𝕜) (a : PolyCoef) (F' : TermFamily 𝕜 n G'),
      X.T'.strengthForm X.S (X.lvl + 1) X.sym t X.u' a vol F' X.coverOut V *
        NormedSpace.exp (∑ P, (X.restoration D hf).changeOn X.T' X.smoothOut P V) =
      X.T'.strengthForm X.S (X.lvl + 1) X.sym t X.u' a vol F'
        ((X.restoration D hf).coverOn X.T' X.smoothOut X.coverOut) V := fun t vol a F' => by
    unfold Periods.strengthForm
    rw [mul_assoc, ← J2 V]
    rfl
  rw [e2, ← Periods.strengthForm_ofReal, x1 e v hf tests hbguard, key]
  rfl

/-- l.step.restore with the constant of the cover norm independent of `L`. -/
theorem RestorePrinted.proof : RestorePrinted.Stmt := by
  have disk : RestorePrinted.At true := restoreDisk_printed ExpLogDisk.proof CoverChanges.proof
    RawError.proof RestoreBounds.proof RestoreStructure.proof RestoreExponent.proof
    ChangeBounds.proof RawBulkTests.proof LargeStep.proof
  intro d
  cases d
  · intro n Cl s hn hCl hs
    obtain ⟨Cs, C, hCs, hC, h⟩ := disk n Cl s hn hCl hs
    exact ⟨Cs, C, hCs, hC, h.forOrdinary (by omega)⟩
  · exact disk

end SigmaModel
