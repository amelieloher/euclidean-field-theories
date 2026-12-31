module

public import SigmaModel.Proofs.Count.TransferCover.StepFrames
public import SigmaModel.Proofs.Count.TransferCover.RawAffine
public import SigmaModel.Proofs.Count.TransferCover.RegularNorm
public import SigmaModel.Statements.Step.RestoreAssembly

/-! The part of restoration used by cover continuity (L7017–L7028).
The raw affine bound suffices for the strength guard. The cover bound uses the
mask majorants and the existing join estimate. -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

private theorem cover_uniform (hLog : ExpLogDisk.Stmt) (hC : ChangeBounds.Stmt)
    (hJoin : CoverChanges.Stmt) (hS : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ K r _ _ _ X D Z =>
      0 < X.u' ∧ 1 ≤ 4 * X.b * X.u' ^ 2 ∧ X.eps ^ (1 / 4 : ℝ) ≤ 1 / 16 ∧
      (X.onPlane D).smoothOut.IsRegular Periods.plane r X.M' X.u' 32
        (X.eps ^ (1 / 4 : ℝ)) ∧
      ∀ e v (h : IsFrame e v),
        ((X.restoration D h).coverOn Z.T' Z.smoothOut Z.coverOut).IsRegular
          Z.T' X.M' X.u' 64 (K * X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨s₁, Cc, hs₁, hCc, cover⟩ := hJoin 64 (by norm_num)
  have hs₁0 : 0 ≤ s₁ := by linarith
  have exp : ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ r _ _ _ _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' s₁ (X.eps ^ (1 / 4 : ℝ)) ∧
      X.coverOut.IsRegular X.T' X.M' X.u' s₁
        (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) :=
    Uniformly.mono hn2 (ForDiskSteps.forBulk hn2 (hLog n Cl s₁ hn hCl hs₁0))
      fun _ _ _ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO =>
        let H := h 𝕜 G G' D X r δ κ w hO
        ⟨H.1, H.2.2.2.1⟩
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
  have all := exp.and hn2 (hC n Cl s₁ hn hCl hs₁0)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange
  refine all.step hS hn (fun m => 4 * (m + 2)) id
    (fun _ K => (Cc * K) ^ 4 + 16 ^ 4) (fun _ K => Cc * K) ?_ ?_
  · intro _ K hK
    exact le_mul_of_one_le_left (by positivity) hCc
  intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m K hK hL hO hX hP
  obtain rfl := hO.data
  have hN := hL.normal
  have he := hN.eps_pos
  have hK0 : 0 ≤ K := by linarith
  have he0 : 0 ≤ X.eps ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  have hB0 : 0 ≤ X.big := zero_le_one.trans hN.big
  have : Nonempty (Sph n) :=
    ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩⟩
  have hCK : 1 ≤ Cc * K := one_le_mul_of_one_le_of_one_le hCc hK
  have hM' : 1 ≤ X.M' := by exact_mod_cast (le_max_left _ _).trans hL.range.2
  have hu' : 0 < X.u' := hL.ratioU.1.trans_le hL.ratioU.2.1
  have hMB : (X.M' : ℝ) ≤ X.big := by
    have h1 : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hL.ratioM.1
    unfold StepData.big
    linarith [hL.one_le_p]
  have hq : Cc * K * X.eps ^ (1 / 4 : ℝ) * X.big ^ (m + 2) ≤ 1 :=
    StepData.IsLarge.quarter hCK
      ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)) hL
  have hq16 : (16 : ℝ) * X.eps ^ (1 / 4 : ℝ) * X.big ^ (m + 2) ≤ 1 :=
    StepData.IsLarge.quarter (by norm_num)
      ((le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)) hL
  have hguard : X.eps ^ (1 / 4 : ℝ) ≤ 1 / 16 := by
    have hh := (le_mul_of_one_le_right (by positivity : 0 ≤ 16 * X.eps ^ (1 / 4 : ℝ))
      (one_le_pow₀ hN.big (n := m + 2))).trans hq16
    linarith
  have hε : Cc * (X.M' : ℝ) ^ 2 * (K * X.eps ^ (1 / 4 : ℝ) * X.big ^ m) ≤ 1 := by
    refine le_trans ?_ hq
    calc _ ≤ Cc * X.big ^ 2 * (K * X.eps ^ (1 / 4 : ℝ) * X.big ^ m) := by
          gcongr
         _ = _ := by ring
  have hκ : Cc * (X.M' : ℝ) ^ 2 * (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) ≤ 1 := by
    refine le_trans ?_ hε
    have h1 : Real.exp (-√X.p) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have h2 : 1 ≤ K * X.big ^ m := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hN.big)
    calc _ ≤ Cc * (X.M' : ℝ) ^ 2 * (X.eps ^ (1 / 4 : ℝ) * (K * X.big ^ m)) := by
          gcongr
          exact h1.trans h2
         _ = _ := by ring
  refine ⟨hu', hL.strength_mul_threshold_sq, hguard, hP.1.1.mono_exp hu' (by linarith),
    fun e v hf => ?_⟩
  have hh := (joinChanges cover X.T' hu' hM' hX.1.2 hκ hε (hX.2 e v hf)).1
  apply hh.mono
  rw [mul_assoc (Cc * K)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hK) (by positivity)

private theorem strength_guard {n : ℕ} (X : StepData) (D : BulkPart ℂ n)
    {e v : Amb n} (h : IsFrame e v) (hu : 0 < X.u') (hscale : 1 ≤ 4 * X.b * X.u' ^ 2)
    (hsmall : X.eps ^ (1 / 4 : ℝ) ≤ 1 / 16)
    (hraw : (X.onPlane D).smoothOut.IsRegular Periods.plane 8 X.M' X.u' 32
      (X.eps ^ (1 / 4 : ℝ))) :
    ‖(X.restoration D h).strength - (X.b : ℂ)‖ ≤ X.b / 4 := by
  let R := X.restoration D h
  have hs (P E) (A : Fin 1 → Lattice → Skew n) :=
    (hraw.smooth 0 P E (fun _ => tilt h 0) (by
      intro e he
      simpa [Periods.diff] using (show 0 < 4 * X.u' from mul_pos (by norm_num) hu))
      1 A).of_le (show (2 : WithTop ℕ∞) ≤ 8 by norm_num)
  have hN : 0 ≤ X.eps ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by
    unfold StepData.eps
    positivity) _
  obtain ⟨hsumm, hb⟩ := raw_affine_sum_le (r := 7) h (X.onPlane D).smoothOut 0 0
    (by norm_num) hu (by norm_num) hN hs (regular_smoothNorm_le hraw (by norm_num) le_rfl)
  have hshift : ‖R.shift‖ ≤ X.eps ^ (1 / 4 : ℝ) / X.u' ^ 2 :=
    (norm_tsum_le_tsum_norm hsumm).trans hb
  have hbound : X.eps ^ (1 / 4 : ℝ) / X.u' ^ 2 ≤ X.b / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hu)).2
    linarith
  unfold Restoration.strength
  change ‖(X.b : ℂ) + R.shift - (X.b : ℂ)‖ ≤ _
  rw [add_comm, add_sub_cancel_right]
  exact hshift.trans hbound

theorem restored_cover_frame (hLog : ExpLogDisk.Stmt) (hC : ChangeBounds.Stmt)
    (hJoin : CoverChanges.Stmt) (hS : LargeStep.Stmt) : BulkFrame restoredConclusion := by
  apply frame_of_bulk
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, h⟩ := cover_uniform hLog hC hJoin hS n Cl hn hCl
  refine ⟨m, L₀, P₀, fun L hL σ C => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, fun H hH j hj X hX G G' _ _ D Z δ κ w hz e v hf => ?_⟩
  obtain ⟨hu, hs, hg, hr, hc⟩ := h H hH j hj X hX ℂ G G' D Z 8 δ κ w hz
  exact ⟨strength_guard X D hf hu hs hg hr, hc e v hf⟩

end SigmaModel.CountTransferCover

