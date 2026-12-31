module

public import SigmaModel.Proofs.Step.WindowRetained.UniformEnergyPower
public import SigmaModel.Proofs.Step.WindowRetained.AffinePath
public import SigmaModel.Proofs.Step.WindowRetained.SamplePathJets

/-! Common polynomial bounds for the parent readout, unmarked mean, and tangent
noise coordinates, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B : Finset G')

/-- The finite regional kernel and cardinality bounds used in the polynomial
tail estimates. -/
structure FinitePathScale (T : ℝ) : Prop where
  large : 65540 ≤ T
  kernel : QuadraticKernelBound X B T
  fine_card : ((X.edges B).card : ℝ) ≤ T
  coarse_card : ((X.T'.bondsIn B).card : ℝ) ≤ T
  free_card : ((X.free B ∅).card : ℝ) ≤ T
  row_card : ((X.rows B ∅).card : ℝ) ≤ T
  row : ∀ i x, |X.rowK i x| ≤ T
  covariance : ∀ x ∈ X.free B ∅, ∀ y ∈ X.free B ∅, |X.covK B ∅ x y| ≤ T
  eps : 0 ≤ X.eps ∧ X.eps ≤ 1
  dim : 2 + (n : ℝ) ≤ T

variable (V : D → Config G' n) (a : D)
  (Z : X.free B ∅ × Fin n → ℝ) (T : ℝ)

/-- The common jets of the affine source, mean, and graph coordinates. -/
structure FieldPathBudget : Prop where
  parent : ∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) x : Amb n)) a T
  affine : ∀ i, LiftFlatScore.JetAt 8
    (fun t => X.phys B (X.parent (V t)) (V t) i) a (T ^ 25)
  mean : ∀ x : G, LiftFlatScore.JetAt 8
    (fun t => X.mu ⟨B,∅,V t,X.parent (V t)⟩ x) a (T ^ 35)
  coord : ∀ x : X.free B ∅, LiftFlatScore.JetAt 8
    (fun t => sampleCoord X B (V t) Z x) a (T ^ 74)

/-- The affine source and conditional Gaussian coordinates have polynomial
parameter jets even on the complement of the calm event. -/
theorem field_power : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (X : StepOn 𝕜 n G G') (B : Finset G') {Ag : ℕ → ℝ}
      (_hg : X.g.IsRegular Ag) (_hc : X.T.IsCoarse X.g X.T')
      (V : D → Config G' n) (a : D) (Z : X.free B ∅ × Fin n → ℝ) (T : ℝ),
      FinitePathScale X B T → C ≤ T → ‖Z‖ ≤ T →
      (∀ y ∈ B, LiftFlatScore.JetAt 8 (fun t => (V t y : Amb n)) a T) →
      FieldPathBudget X B V a Z T := by
  obtain ⟨C,hC,henergy⟩ := uniform_energy_power
  refine ⟨C,hC,?_⟩
  intro 𝕜 G G' D _ _ _ _ _ n X B Ag hg hc V a Z T hs hCT hZ hV
  have hT₀ : 0 ≤ T := by linarith [hs.large]
  have hT : 1 ≤ T := by linarith [hs.large]
  have hp (x : G) (hx : x ∈ X.sites B) :
      LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) x : Amb n)) a T :=
    hV _ ((Tools.step_mem_sites_iff X hg.lawful hc B x).mp hx)
  have H := henergy X B hg hc V (fun t => X.parent (V t)) a T 1
    (by linarith [hs.large]) hCT hs.fine_card hs.coarse_card hs.kernel
    (fun y hy => by simpa using hV y hy) (fun x hx => by simpa using hp x hx)
    (fun x _ => by simp; norm_num)
  have hf (i : RowOf G ⊕ G') : LiftFlatScore.JetAt 8
      (fun t => X.phys B (X.parent (V t)) (V t) i) a (T ^ 25) := by
    have hh := physical_path_jet X B V (fun t => X.parent (V t)) a T
      (T ^ (17 * 1 + 7)) (by positivity) H i
    apply hh.mono
    change 2 * T ^ 24 ≤ T ^ 25
    rw [show T ^ 25 = T ^ 24 * T from pow_succ T 24,mul_comm (T ^ 24)]
    exact mul_le_mul_of_nonneg_right (by linarith [hs.large]) (by positivity)
  have hμ (x : G) : LiftFlatScore.JetAt 8
      (fun t => X.mu ⟨B,∅,V t,X.parent (V t)⟩ x) a (T ^ 35) := by
    have hh := unmarked_mean_path X B V (fun t => X.parent (V t)) a T T
      (T ^ 25) hT₀ hT₀ (by positivity)
      (fun y hy => hp y (Finset.mem_filter.mp hy).1) (fun i _ => hf i)
      (fun i _ y _ => hs.row i y) hs.covariance x
    apply hh.mono
    have hU : 1 + (2 : ℝ) ^ 16 * T ^ 2 ≤ T ^ 3 := by
      have hsq : 1 ≤ T ^ 2 := one_le_pow₀ hT
      rw [pow_succ]
      nlinarith only [hsq,mul_le_mul_of_nonneg_left
        (show (2 : ℝ) ^ 16 + 1 ≤ T by linarith [hs.large]) (sq_nonneg T)]
    calc
      _ ≤ T * T * T ^ 2 * T ^ 25 * (T ^ 3) ^ 2 := by
        gcongr <;> first | exact hs.free_card | exact hs.row_card
      _ = _ := by ring
  refine ⟨hp,hf,hμ,?_⟩
  intro x
  have hT35 : 1 ≤ T ^ 35 := one_le_pow₀ hT
  have hpp := (hp x (Finset.mem_filter.mp x.2).1).mono (le_self_pow₀ hT (by decide : (35:ℕ) ≠ 0))
  have hh := sampleCoord_path_jet X B V a Z x (T ^ 35) hT35 hs.eps.1 hs.eps.2 hpp (hμ x)
  apply hh.mono
  calc
    _ ≤ T * T * (T ^ 35) ^ 2 * T ^ 2 := by
      gcongr
      · linarith [hs.large]
      · linarith [hs.dim]
      · nlinarith only [hZ, hT, mul_le_mul_of_nonneg_left (show 2 ≤ T by linarith [hs.large]) hT₀]
    _ = _ := by ring

end SigmaModel.WindowRetained
