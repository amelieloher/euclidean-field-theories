module

public import SigmaModel.Proofs.Drift.ScalarWick.Closure
import SigmaModel.Proofs.Drift.MapFolding.UniformDiagramFamily

/-!
# Area limits for scalar Wick sums, L2238–2241.
The free anchor contributes the area. The remaining sums have exponential errors.
-/

public section

open Finset
namespace SigmaModel.DriftScalarWick
open DriftMapFold

/-- Uniform area asymptotics with the area factor still in the error. -/
@[expose] def AreaLimit (c H : ℝ) (f : (s : ℕ) → [NeZero s] → ℝ) : Prop :=
  ∃ b : ℝ, ∀ (s : ℕ) [NeZero s],
    |f s - (s : ℝ)^2 * b| ≤ (s : ℝ)^2 * H * Real.exp (-c * s)

theorem AreaLimit.enlarge {c H K : ℝ} {f : (s : ℕ) → [NeZero s] → ℝ}
    (h : AreaLimit c H f) (hHK : H ≤ K) : AreaLimit c K f := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun s _ => (hb s).trans (by gcongr)⟩

theorem AreaLimit.add {c H K : ℝ} {f g : (s : ℕ) → [NeZero s] → ℝ}
    (hf : AreaLimit c H f) (hg : AreaLimit c K g) :
    AreaLimit c (H + K) (fun s _ => f s + g s) := by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨a, ha⟩ := hg
  refine ⟨b + a, fun s _ => ?_⟩
  rw [show f s + g s - (s : ℝ)^2 * (b + a) =
    (f s - (s : ℝ)^2 * b) + (g s - (s : ℝ)^2 * a) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (hb s) (ha s)).trans_eq ?_)
  ring

theorem AreaLimit.smul {c H : ℝ} {f : (s : ℕ) → [NeZero s] → ℝ}
    (hf : AreaLimit c H f) (a : ℝ) :
    AreaLimit c (|a| * H) (fun s _ => a * f s) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨a * b, fun s _ => ?_⟩
  rw [show a * f s - (s : ℝ)^2 * (a * b) = a * (f s - (s : ℝ)^2 * b) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hb s) (abs_nonneg a)).trans_eq (by ring)

theorem AreaLimit.sum {ι : Type} [Fintype ι] {c : ℝ} {H : ι → ℝ}
    {f : ι → (s : ℕ) → [NeZero s] → ℝ} (h : ∀ i, AreaLimit c (H i) (f i)) :
    AreaLimit c (∑ i, H i) (fun s _ => ∑ i, f i s) := by
  classical
  choose b hb using h
  refine ⟨∑ i, b i, fun s _ => ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hb i s).trans_eq ?_)
  rw [Finset.mul_sum, Finset.sum_mul]

open Classical in
theorem scalar_diagram_products {A J : Type} [Fintype J] {c M B : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (D : A → DiagramOffsets J (Fin 0) Lattice) (join : Option J)
        (_hj : ∀ a j, join = some j → (D a).crosses j = true)
        (b : A → ℝ) (C : A → J → Lattice → ℝ)
        (_hC : ∀ a j z, |C a j z| ≤ M * Real.exp (-(8*c+c) * euclNorm z)),
        let W a := |b a| * Real.exp (8*c*((∑ j, euclNorm ((D a).noise j)) +
          ∑ i, euclNorm ((D a).outer i)))
        Summable W → (∑' a, W a) ≤ B →
        AreaLimit c H (fun s _ => ∑' a, (D a).torusDiagramSum (Periods.square s s) join 0
          (fun z => b a * ((∏ j, C a j (z.1 j)) * ∏ _i : Fin 0, (0 : ℝ)))) := by
  classical
  let G (z : (J → Lattice) × (Fin 0 → Lattice)) :=
    (∏ j, M * Real.exp (-c * euclNorm (z.1 j))) *
      ∏ i, M * Real.exp (-c * euclNorm (z.2 i))
  let H := B * ∑' z, G z
  have hG₀ (z) : 0 ≤ G z := by
    exact mul_nonneg (prod_nonneg fun _ _ => mul_nonneg hM (Real.exp_pos _).le)
      (prod_nonneg fun _ _ => mul_nonneg hM (Real.exp_pos _).le)
  refine ⟨H, mul_nonneg hB (tsum_nonneg hG₀), ?_⟩
  intro D join hj b C hC W hW hWB
  let R : A → Fin 0 → Lattice → ℝ := 0
  obtain ⟨hG, _, hbound⟩ := diagram_product_majorant D b C R hc.le hc hM hC
    (fun _ i => Fin.elim0 i)
  have hW₀ (a) : 0 ≤ W a := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have h := scalar_family_winding D join hj
    (fun a z => b a * ((∏ j, C a j (z.1 j)) * ∏ i, R a i (z.2 i)))
    W G hW hW₀ hG hG₀ hc.le hbound
  exact AreaLimit.enlarge h (mul_le_mul_of_nonneg_right hWB (tsum_nonneg hG₀))

end SigmaModel.DriftScalarWick
