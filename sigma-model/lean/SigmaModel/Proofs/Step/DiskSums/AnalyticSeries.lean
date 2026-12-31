module

public import SigmaModel.Proofs.Step.DiskSums.SeriesJets
public import SigmaModel.Proofs.Step.DiskSums.ValueMajorants

/-! Holomorphic coefficient changes in rotation series, L7012–L7019 and L7030. -/

public section

namespace SigmaModel.DiskSums

/-- The convergence and holomorphy conclusions for a family of rotation series. -/
structure DiskSeries {ι : Type} (U W : Set ℂ) (j : ℕ)
    (f : ℂ → ι → (Fin j → ℝ) → ℂ) : Prop where
  series : ∀ z ∈ U, RotationSeries j (f z)
  holo : ∀ i, DifferentiableOn ℂ (fun z => mixed j (f z i)) U
  major : DiskMajorized W (fun i z => mixed j (f z i))

namespace DiskSeries

variable {ι : Type} {U W : Set ℂ} {j : ℕ}
    {f g : ℂ → ι → (Fin j → ℝ) → ℂ}

theorem add (hW : W ⊆ U) (hf : DiskSeries U W j f) (hg : DiskSeries U W j g) :
    DiskSeries U W j (fun z i t => f z i t + g z i t) := by
  have he (i : ι) (z : ℂ) (hz : z ∈ U) :
      mixed j (fun t => f z i t + g z i t) = mixed j (f z i) + mixed j (g z i) :=
    mixed_add ((hf.series z hz).term_smooth i) ((hg.series z hz).term_smooth i)
  refine ⟨fun z hz => (hf.series z hz).add (hg.series z hz), ?_, ?_⟩
  · intro i
    exact ((hf.holo i).add (hg.holo i)).congr fun z hz => he i z hz
  · obtain ⟨N, hn, hN⟩ := hf.major.add hg.major
    refine ⟨N, hn, fun i z hz => ?_⟩
    change ‖mixed j (fun t => f z i t + g z i t)‖ ≤ N i
    rw [he i z (hW hz)]
    exact hN i z hz

theorem mul (hW : W ⊆ U) (hf : DiskSeries U W j f) (c : ℂ → ℂ)
    (hc : DifferentiableOn ℂ c U) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z ∈ W, ‖c z‖ ≤ B) :
    DiskSeries U W j (fun z i t => c z * f z i t) := by
  have he (i : ι) (z : ℂ) (hz : z ∈ U) :
      mixed j (fun t => c z * f z i t) = c z * mixed j (f z i) :=
    mixed_mul (c z) ((hf.series z hz).term_smooth i)
  refine ⟨fun z hz => (hf.series z hz).mul (c z), ?_, ?_⟩
  · intro i
    exact (hc.mul (hf.holo i)).congr fun z hz => he i z hz
  · obtain ⟨N, hn, hN⟩ := hf.major
    refine ⟨fun i => B * N i, hn.mul_left B, fun i z hz => ?_⟩
    change ‖mixed j (fun t => c z * f z i t)‖ ≤ B * N i
    rw [he i z (hW hz), norm_mul]
    exact mul_le_mul (hb z hz) (hN i z hz) (norm_nonneg _) hB

/-- An input-independent series retains its summable derivative on every disk. -/
theorem fixed (f : ι → (Fin j → ℝ) → ℂ) (hf : RotationSeries j f) :
    DiskSeries U W j (fun _ => f) :=
  ⟨fun _ _ => hf, fun _ => differentiableOn_const _,
    ⟨fun i => ‖mixed j (f i)‖, hf.derivative_sum.summable.norm, fun _ _ _ => le_rfl⟩⟩

/-- A series of scalar coefficient functions multiplying one fixed smooth spin function. -/
theorem weighted (c : ι → ℂ → ℂ)
    (hc : ∀ i, DifferentiableOn ℂ (c i) U)
    (hs : ∀ z ∈ U, Summable (fun i => c i z))
    (hm : DiskMajorized W c)
    (g : (Fin j → ℝ) → ℂ) (hg : ContDiffAt ℝ j g 0) :
    DiskSeries U W j (fun z i t => c i z * g t) := by
  have he (i : ι) (z : ℂ) :
      mixed j (fun t => c i z * g t) = c i z * mixed j g := mixed_mul _ hg
  refine ⟨fun z hz => RotationSeries.weighted (fun i => c i z) (hs z hz) g hg,
    fun i => ((hc i).mul (differentiableOn_const _)).congr fun z _ => he i z, ?_⟩
  obtain ⟨N, hn, hN⟩ := hm.const_mul (mixed j g)
  refine ⟨N, hn, fun i z hz => ?_⟩
  change ‖mixed j (fun t => c i z * g t)‖ ≤ N i
  rw [he, mul_comm]
  exact hN i z hz

/-- A holomorphic scalar is bounded on a compact intermediate disk. -/
theorem mul_compact (hW : W ⊆ U) (hf : DiskSeries U W j f) (c : ℂ → ℂ)
    (hc : DifferentiableOn ℂ c U) {C : Set ℂ} (hC : IsCompact C)
    (hWC : W ⊆ C) (hCU : C ⊆ U) :
    DiskSeries U W j (fun z i t => c z * f z i t) := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hc.continuousOn.mono hCU)
  exact hf.mul hW c hc (le_max_right B 0) fun z hz =>
    (hB z (hWC hz)).trans (le_max_left B 0)

/-- Transfer of the convergence and differentiability conclusions along an identity. -/
theorem congr (hf : DiskSeries U W j f) (he : ∀ z ∈ U, g z = f z) (hW : W ⊆ U) :
    DiskSeries U W j g := by
  refine ⟨fun z hz => by rw [he z hz]; exact hf.series z hz, ?_, ?_⟩
  · intro i
    exact (hf.holo i).congr fun z hz => by rw [he z hz]
  · obtain ⟨N, hn, hN⟩ := hf.major
    refine ⟨N, hn, fun i z hz => ?_⟩
    change ‖mixed j (g z i)‖ ≤ N i
    rw [he z (hW hz)]
    exact hN i z hz

end DiskSeries

end SigmaModel.DiskSums
