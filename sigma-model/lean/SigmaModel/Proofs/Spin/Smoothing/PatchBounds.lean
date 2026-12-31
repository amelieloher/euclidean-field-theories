module

public import SigmaModel.Proofs.Spin.Smoothing.RoughJets
public import SigmaModel.Proofs.Spin.Smoothing.RoughLocality
public import SigmaModel.Proofs.Loc.Near.Ambient

/-!
# Rotation traces of the controlled patch derivatives

Use the ambient jets on each short graph to obtain the rotation-word bounds
at L3269 and the rotation-invariant rough patch used at L3275.
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg LocDerivative

theorem rotation_jet_bound (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
        (f : (ι → Amb n) → ℝ) (q : Config ι n) (A B : ℝ),
        0 ≤ A → 1 ≤ B → ContDiffAt ℝ r f (ambientConfig q) →
        JetBound r f (ambientConfig q) A B →
        ∀ w : LocWord ι n, w.IsUnit → w.length ≤ r →
          ‖rotWord w f (ambientConfig q)‖ ≤ C * A * B ^ w.length := by
  choose c hc h using fun k : ℕ => RotWordAmbient.proof (k + 1) (Nat.succ_pos k)
  let C := 1 + ∑ k ∈ Finset.range (r + 1), c k
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (hc k).le)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ n f q A B hA hB hf hj w hw hlen
  by_cases hz : w.length = 0
  · have hnil := List.length_eq_zero_iff.mp hz
    subst w
    have hh := hj 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hh
    simpa [rotWord] using hh.trans (le_mul_of_one_le_left hA hC)
  · let k := w.length - 1
    have hk : k + 1 = w.length := by omega
    have hco : c k ≤ C := (Finset.single_le_sum (fun j _ => (hc j).le)
      (Finset.mem_range.mpr (by dsimp [k]; omega))).trans (le_add_of_nonneg_left zero_le_one)
    have hbound (j : ℕ) (_ : 1 ≤ j) (hjk : j ≤ k + 1) :
        ‖iteratedFDeriv ℝ j f (ambientConfig q)‖ ≤ A * B ^ w.length :=
      (hj j (by omega)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hA)
    have hh := h k n f q (A * B ^ w.length)
      (hf.of_le (by exact_mod_cast (hk.le.trans hlen))) hbound w hk.symm (fun a ha => (hw a ha).2)
    exact (hh.trans (mul_le_mul_of_nonneg_right hco (by positivity))).trans_eq (by ring)

theorem rough_patch_bounds (n : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 1 ≤ D ∧
      ∀ {Y : BulkPart ℝ n} {M : ℕ} {u δ σ : ℝ},
        0 < u → u ≤ 1 → 0 ≤ δ → Y.smooth.IsRegular Periods.plane 8 M u 64 δ →
        let S := spinActionPatch σ 0
        ∀ e : Sph n, ∃ F : (S → Amb n) → ℝ, ContDiff ℝ 6 F ∧
          (∀ q, F (ambientConfig q) = spinActionRough Y M u σ 0 (extend_patch e q)) ∧
          (∀ q : Config S n, ∀ g, F (ambientConfig (rotConfig g q)) = F (ambientConfig q)) ∧
          ∀ (w : LocWord S n) (q : Config S n), w.IsUnit → w.length ≤ 6 →
            ‖rotWord w F (ambientConfig q)‖ ≤ C * δ * ((1 + 4 * D * S.card) / u) ^ w.length := by
  classical
  obtain ⟨C, D, hC, hD, hlocal⟩ := local_rough_jet n
  obtain ⟨K, hK, hrot⟩ := rotation_jet_bound 6
  refine ⟨K * C, D, by positivity, hD, ?_⟩
  intro Y M u δ σ hu hu₁ hδ hY S e
  let f (q : Config S n) := spinActionRough Y M u σ 0 (extend_patch e q)
  obtain ⟨F, hF, htrace⟩ := global_patch_extension (fun _ => e) f fun q => by
    obtain ⟨a, ha, hca, _⟩ := hlocal hu hu₁ hδ hY e q
    exact ⟨a, ha, hca⟩
  refine ⟨F, hF, htrace, ?_, ?_⟩
  · intro q g
    rw [htrace, htrace]
    have he : spinActionRough Y M u σ 0 (extend_patch e (rotConfig g q)) =
        spinActionRough Y M u σ 0 (rotConfig g (extend_patch e q)) :=
      rough_dependsOn hY 0 (by
        intro x hx
        change x ∈ S at hx
        simp only [extend_patch, rotConfig, dite_eq_left hx])
    dsimp only [f]
    rw [he, rough_invariant hY]
  · intro w q hw hl
    obtain ⟨a, ha, hca, hja⟩ := hlocal hu hu₁ hδ hY e q
    have he : rotWord w F (ambientConfig q) = rotWord w a (ambientConfig q) := by
      have h₁ := LocNear.ambient_word_jet w hw q f F htrace
        ((hF.of_le (by exact_mod_cast hl)).contDiffAt)
      have h₂ := LocNear.ambient_word_jet w hw q f a ha (hca.of_le (by exact_mod_cast hl))
      convert h₁.symm.trans h₂ using 2
    rw [he]
    have hbase : 1 ≤ (1 + 4 * D * S.card) / u := by
      apply (le_div_iff₀ hu).mpr
      simpa only [one_mul] using hu₁.trans (le_add_of_nonneg_right (by positivity))
    exact (hrot a q (C * δ) _ (by positivity) hbase hca hja w hw hl).trans_eq (by ring)

end SigmaModel.SpinSmoothing
