module

public import SigmaModel.Proofs.Stiff.RegularFieldControl.Fine
public import SigmaModel.Proofs.Stiff.RegularFieldControl.Block
public import SigmaModel.Proofs.Stiff.RegularFieldControl.Noise

/-!
# RegularFieldControl

P2:L2440–2444, L2465–2471. The step energy and the block noise cost give
joint size bounds through order eight and agreement through order seven.
-/

public section

namespace SigmaModel

open Compact Hist Stiff CompactHistoryInput RegularFieldControl

theorem RegularFieldControl.proof : RegularFieldControl.Stmt := by
  intro d _ c B a _ hB ha L hL h8 M _
  obtain ⟨profile⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨F, hF, hfine⟩ := fine_jet_bounds (d + 1) ha hB.le M
  obtain ⟨N, hN, hnoise⟩ := noise_jet_bound profile (d + 1)
  let C := 1 + 3 * F * Real.exp 2 + N
  let τ₀ : ℝ := 1 / (8 * L)
  have hL' : (10 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, τ₀, hC, by dsimp only [τ₀]; positivity, ?_, ?_⟩
  · exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  intro g hgL hg D hφ hτ hτle hK M' p hM' hreg
  have h10 : 10 ≤ g.L := hgL ▸ hL
  have h8g : 8 ≤ g.L * a := hgL ▸ h8
  have hτsmall : (2 * g.L : ℝ) * D.tests.τ < 1 / 2 := by
    rw [hgL]
    have hh : D.tests.τ * (8 * L) ≤ 1 := (le_div_iff₀ (by positivity)).mp hτle
    linarith
  have hmean (q : Config g.X (d + 1)) (hq : q ∈ chart D.tests.τ) (Y : g.Y) :
      1 / 2 < ‖g.mean D.φ q Y‖ :=
    mean_norm_gt_half hg h10 hφ hτ.le hτsmall q hq Y
  have hne (q : Config g.X (d + 1)) (hq : q ∈ chart D.tests.τ) (Y : g.Y) :
      g.mean D.φ q Y ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans (hmean q hq Y))
  refine ⟨smooth_noise_energy profile hreg.1 hne, ?_⟩
  intro r hr m hm1 hm8 I v hv
  simp only [neg_one_mul]
  have hR := hfine g.fine D.incoming.K hK.2.2.2 hM' hreg r.1 hr.1 m hm1 hm8
  have hsize (J : Fin m → g.X) := (hR J v hv).1
  have hNsize := hnoise g hg h10 D.φ hφ r (hmean r.1 hr.1) D.tests.τ
    I v hm1 (hm8.trans (by decide)) hv
  have href := (refPart_block_bounds hg h8g hF.le (Y := 0) le_rfl I v hsize hsize
    (fun _ _ _ _ => by simp)).1
  rw [jointJet_noise_energy profile hreg.1 hne r hr.1 I v]
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add href hNsize).trans ?_)
    change F * Real.exp 2 * Real.exp (-(diameter (blockLabel g ∘ I) : ℝ)) +
      N * Real.exp (-(diameter (blockLabel g ∘ I) : ℝ)) ≤ _
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp only [C]
    linarith [mul_nonneg hF.le (Real.exp_nonneg 2)]
  · intro hm7 r' hr' i l hagree
    have hR' := hfine g.fine D.incoming.K hK.2.2.2 hM' hreg r'.1 hr'.1 m hm1 hm8
    have hblock :=
      noise_jet_agrees (τ := D.tests.τ) profile (hne r.1 hr.1) (hne r'.1 hr'.1) I v i
        (fun k hk => hagree k (by rw [hk]; simp [siteDist]))
    have hd := (refPart_block_bounds hg h8g hF.le (show 0 ≤ F * (1 + M') by positivity)
      I v hsize (fun J => (hR' J v hv).1)
      (fun J j s h => (hR J v hv).2 hm7 r'.1 hr'.1 j s h)).2 i l hagree
    rw [jointJet_noise_energy profile hreg.1 hne r' hr'.1 I v, hblock,
      add_sub_add_right_eq_sub]
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    calc
      (2 * F + F * (1 + M')) * Real.exp 2 ≤ (3 * F * (1 + M')) * Real.exp 2 := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        nlinarith [mul_nonneg hF.le hM'.le]
      _ = (3 * F * Real.exp 2) * (1 + M') := by ring
      _ ≤ C * (1 + M') := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [C]
        linarith

end SigmaModel
