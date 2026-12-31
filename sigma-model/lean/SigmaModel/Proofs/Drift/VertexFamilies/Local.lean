module

public import SigmaModel.Proofs.Drift.VertexFamilies.Pushforward
public import SigmaModel.Proofs.Drift.MapFolding.BlockChartSlots
import SigmaModel.Proofs.Drift.MapFolding.TensorSlots
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Energy.Geometry

/-!
# Local chart and area vertices for DriftVertexFamilies.Stmt

L2252–2263. The single-block chart coefficients depend only on the grid.
The area terms have quadratic and quartic ordered slots.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftVertices

theorem chart_family {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (d m : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : (Fin m → DriftVertexSlot d) → ℝ,
      WeightedBound c C b ∧
        ∀ {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
          [DecidableEq X] (P : Periods X) (Q : Periods Y) (u : X → Amb d) (v : Y → Amb d),
          familySum g P Q b u v = driftChartTerm m (driftAverageMatrix g P Q) u v := by
  classical
  have hw : (∑ k : g.block, g.weight k) ≠ 0 := by
    rw [ObsEnergy.grid_weight_sum hg]
    exact one_ne_zero
  obtain ⟨a, ha⟩ :=
    DriftMapFold.chart_block_slots_uniform (d := d) (m := m) (fun k : g.block => g.weight k) hw
  let p (I : Fin m → (g.block ⊕ Unit) × Fin d) : Fin m → DriftVertexSlot d :=
    fun i => (I i).1.elim (fun k => .inl (k.val, (I i).2))
      (fun _ => .inr (0, (I i).2))
  refine ⟨∑ I, |a I| * vertexWeight c (p I),
    Finset.sum_nonneg (fun I _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
    pushCoefficients p a, finite_family c hc p a, ?_⟩
  intro X Y _ _ _ _ _ P Q u v
  rw [family_push g P Q p a (hasSum_fintype _).summable]
  simp_rw [tsum_fintype]
  have hQ : driftAverageMatrix g P Q =
      fun y x => ∑ k : g.block, if P.siteOf g Q y k = x then g.weight k else 0 := by
    funext y x
    rw [driftAverageMatrix, Finset.sum_subtype _ (fun _ => Iff.rfl)]
  rw [hQ, ha (fun y k => P.siteOf g Q y k) u v]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun I _ => congrArg (a I * ·) ?_
  unfold slotProduct p
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : (I i).1 <;> simp [Periods.siteOf]

theorem area_two_family {g : StepGrid} (hg : g.IsLawful) (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : (Fin 2 → DriftVertexSlot d) → ℝ,
      WeightedBound c C b ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
        (P : Periods X) (Q : Periods Y), P.IsCoarse g Q →
        ∀ (u : X → Amb d) (v : Y → Amb d),
          familySum g P Q b u v = -(∑ x, ‖u x‖ ^ 2) / 2 := by
  classical
  let p (I : g.block × Fin d) : Fin 2 → DriftVertexSlot d :=
    fun _ => .inl (I.1.val, I.2)
  let a : g.block × Fin d → ℝ := fun _ => -(1 / 2)
  refine ⟨∑ I, |a I| * vertexWeight c (p I),
    Finset.sum_nonneg (fun I _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
    pushCoefficients p a, finite_family c hc p a, ?_⟩
  intro X Y _ _ _ _ P Q hPQ u v
  rw [family_push g P Q p a (hasSum_fintype _).summable]
  simp_rw [tsum_fintype]
  rw [DriftMapFold.area_quadratic_eq_slot_sum, ← (ObsEnergy.blockSiteEquiv hg hPQ).sum_comp,
    Fintype.sum_prod_type]
  have hsite (y : Y) (k : g.block) : ObsEnergy.blockSiteEquiv hg hPQ (y, k) =
      P.proj (g.mat *ᵥ Q.lift y + k.val) := by
    rw [ObsEnergy.blockSiteEquiv_apply]
    rfl
  simp only [Fintype.sum_prod_type, a, p, slotProduct, Sum.elim_inl, Fin.prod_univ_two,
    hsite, ← Finset.mul_sum]
  ring

theorem area_four_family {g : StepGrid} (hg : g.IsLawful) (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : (Fin 4 → DriftVertexSlot d) → ℝ,
      WeightedBound c C b ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
        (P : Periods X) (Q : Periods Y), P.IsCoarse g Q →
        ∀ (u : X → Amb d) (v : Y → Amb d),
          familySum g P Q b u v = -(∑ x, ‖u x‖ ^ 4) / 4 := by
  classical
  let p (I : g.block × Fin d × Fin d) : Fin 4 → DriftVertexSlot d :=
    fun j => .inl (I.1.val, if j.val < 2 then I.2.1 else I.2.2)
  let a : g.block × Fin d × Fin d → ℝ := fun _ => -(1 / 4)
  refine ⟨∑ I, |a I| * vertexWeight c (p I),
    Finset.sum_nonneg (fun I _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
    pushCoefficients p a, finite_family c hc p a, ?_⟩
  intro X Y _ _ _ _ P Q hPQ u v
  rw [family_push g P Q p a (hasSum_fintype _).summable]
  simp_rw [tsum_fintype]
  rw [DriftMapFold.area_quartic_eq_slot_sum, ← (ObsEnergy.blockSiteEquiv hg hPQ).sum_comp,
    Fintype.sum_prod_type]
  have hsite (y : Y) (k : g.block) : ObsEnergy.blockSiteEquiv hg hPQ (y, k) =
      P.proj (g.mat *ᵥ Q.lift y + k.val) := by
    rw [ObsEnergy.blockSiteEquiv_apply]
    rfl
  have h₀ : (0 : Fin 4).val < 2 := by decide
  have h₁ : (1 : Fin 4).val < 2 := by decide
  have h₂ : ¬ (2 : Fin 4).val < 2 := by decide
  have h₃ : ¬ (3 : Fin 4).val < 2 := by decide
  simp only [Fintype.sum_prod_type, a, p, slotProduct, Sum.elim_inl, Fin.prod_univ_four,
    h₀, h₁, h₂, h₃, ite_true, ite_false, hsite, mul_assoc, ← Finset.mul_sum]
  ring

end SigmaModel.DriftVertices

