module

public import SigmaModel.Proofs.Compact.Minimum.ReadoutRoot

/-!
# From scalar root derivatives to normalized spin jets, P2:L1015, L1053.
-/

public section

open scoped ENat Topology

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {b τ r E : ℝ} {I : Incoming g n}

theorem normalized_readout_smooth (F : FamilyData g φ b τ I r E)
    (P : ParameterSetup g φ τ r I)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root (parameterDomain g τ))
    (x : g.X) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (normalizedExtension (fun V => (F.Sstar V x : Amb n))) (ambientChart (chart (8 * τ))) := by
  intro v hv
  let p (v : g.Y → Amb n) := flattenArray (fun Y => hat (v Y))
  obtain ⟨hne, hV⟩ := hv
  have hp : p v ∈ parameterDomain g τ :=
    parameter_encode_mem g τ (fun Y => unitSpin (v Y) (hne Y)) hV
  have hps : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p v := by
    have hh : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun v : g.Y → Amb n => fun Y => hat (v Y)) v := by
      apply contDiffAt_pi.mpr
      intro Y
      exact ContDiffAt.comp (g := hat) v (hat_contDiffAt (hne Y))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb n) Y).contDiff.contDiffAt
    exact (flattenArray (X := g.Y) (n := n)).contDiff.contDiffAt.comp v hh
  have hread := (readout_smooth F P hs x (p v) hp).comp v hps
  apply ContDiffAt.contDiffWithinAt
  apply hread.congr_of_eventuallyEq
  filter_upwards [(isOpen_ambientChart (isOpen_chart (8 * τ))).mem_nhds
    (show v ∈ ambientChart (chart (8 * τ)) from ⟨hne, hV⟩)] with w hw
  obtain ⟨hwn, hW⟩ := hw
  let W : Config g.Y n := fun Y => unitSpin (w Y) (hwn Y)
  have hpW : p w ∈ parameterDomain g τ := parameter_encode_mem g τ W hW
  rw [normalizedExtension_apply _ _ hwn, Function.comp_apply, FamilyData.readout,
    F.graph_root (p w) hpW]
  have he := parameter_encode_spin g τ W hW
  rw [show parameterSpin g τ (p w) hpW = W from he]

theorem scalar_to_spin_jet (F : FamilyData g φ b τ I r E)
    (P : ParameterSetup g φ τ r I)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root (parameterDomain g τ))
    {D η : ℝ} (hD : 0 ≤ D)
    (hscalar : ∀ (V : Config g.Y n), V ∈ chart (8 * τ) → ∀ k : ℕ, 0 < k → k ≤ 3 →
      ∀ J : Fin k → g.Y × Fin n, ∀ x,
      ‖iteratedFDeriv ℝ k (F.readout x) (flattenArray (fun Y => (V Y : Amb n)))
        (fun j => Pi.single (J j) 1)‖ ≤ D *
          Real.exp (-η * diameter (Fin.cons (g.index x) (fun j => (J j).1))))
    (hn : 1 ≤ n) :
    g.CentreJetBound (8 * τ) (D * (n : ℝ) ^ 3) η F.Sstar 3 := by
  intro V hV x k hk hk3 J v hv
  let p := flattenArray (fun Y => (V Y : Amb n))
  have hp : p ∈ parameterDomain g τ := parameter_encode_mem g τ V hV
  have hs' := (readout_smooth F P hs x p hp).of_le
    (by simp : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hEq : normalizedExtension (fun V => (F.Sstar V x : Amb n)) =ᶠ[
      𝓝 (fun Y => (V Y : Amb n))] F.readout x ∘ flattenArray := by
    filter_upwards [flattenArray.continuous.continuousAt.eventually
      ((parameterDomain_open g τ).mem_nhds hp)] with w hw
    exact F.normalized_read w hw x
  unfold jet
  rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_comp_linear_at (flattenArray (X := g.Y) (n := n)) (F.readout x)
      (fun Y => (V Y : Amb n)) k hs' (fun j => Pi.single (J j) (v j))]
  let M := iteratedFDeriv ℝ k (F.readout x) p
  change ‖M (fun j => flattenArray (Pi.single (J j) (v j)))‖ ≤ _
  simp_rw [flatten_single_sum, ContinuousMultilinearMap.map_sum]
  apply (norm_sum_le _ _).trans
  let A := D * Real.exp (-η * diameter (Fin.cons (g.index x) J))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h (f : Fin k → Fin n) :
      ‖M (fun i => v i (f i) • Pi.single (J i, f i) 1)‖ ≤ A := by
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    have hp : ∏ i : Fin k, |v i (f i)| ≤ 1 := by
      calc
        _ ≤ ∏ _ : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
            ((PiLp.norm_apply_le (v i) (f i)).trans (hv i))
        _ = _ := by simp
    apply (mul_le_of_le_one_left (norm_nonneg _) hp).trans
    exact hscalar V hV k hk hk3 (fun i => (J i, f i)) x
  calc
    _ ≤ ∑ _ : Fin k → Fin n, A := Finset.sum_le_sum fun f _ => h f
    _ = (n : ℝ) ^ k * A := by simp
    _ ≤ (n : ℝ) ^ 3 * A :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hn) hk3) hA
    _ = _ := by dsimp [A]; ring

end

end SigmaModel.CompactMinimumTools
