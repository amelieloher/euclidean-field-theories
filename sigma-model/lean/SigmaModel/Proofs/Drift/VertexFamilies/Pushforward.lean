module

public import SigmaModel.Statements.Drift.FiniteParts2
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Slot families for DriftVertexFamilies.Stmt

L2238–2241 and L2252–2263. Group the coefficients with identical ordered
slot labels, preserving absolute convergence and evaluation.
-/

@[expose] public section

namespace SigmaModel.DriftVertices

noncomputable def vertexWeight {d m : ℕ} (c : ℝ)
    (J : Fin m → DriftVertexSlot d) : ℝ :=
  Real.exp (c * ∑ i, euclNorm (driftVertexOffset (J i)))

def WeightedBound {d m : ℕ} (c C : ℝ)
    (b : (Fin m → DriftVertexSlot d) → ℝ) : Prop :=
  Summable (fun J => |b J| * vertexWeight c J) ∧
    (∑' J, |b J| * vertexWeight c J) ≤ C

noncomputable def pushCoefficients {α β : Type} (p : α → β) (a : α → ℝ) (J : β) : ℝ :=
  ∑' i : p ⁻¹' {J}, a i

theorem push_weighted {α β : Type} (p : α → β) (a : α → ℝ) (w : β → ℝ)
    (hw : ∀ J, 1 ≤ w J) (hs : Summable fun i => |a i| * w (p i)) :
    Summable (fun J => |pushCoefficients p a J| * w J) ∧
      (∑' J, |pushCoefficients p a J| * w J) ≤ ∑' i, |a i| * w (p i) := by
  have ha : Summable (fun i => |a i|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i =>
      le_mul_of_one_le_right (abs_nonneg _) (hw (p i)))
  let g (J : β) := ∑' i : p ⁻¹' {J}, |a i| * w (p i)
  have hg : HasSum g (∑' i, |a i| * w (p i)) := hs.hasSum.tsum_fiberwise p
  have hb (J : β) : |pushCoefficients p a J| * w J ≤ g J := by
    have hf : Summable (fun i : p ⁻¹' {J} => ‖a i‖) := by
      rw [show (fun i : p ⁻¹' {J} => ‖a i‖) =
          (fun i => |a i|) ∘ Subtype.val by funext i; exact Real.norm_eq_abs _]
      exact ha.subtype (· ∈ p ⁻¹' {J})
    have he (i : p ⁻¹' {J}) : p i = J := i.property
    simp only [g, he, tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [pushCoefficients, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf)
      (zero_le_one.trans (hw J))
  have h := hg.summable.of_nonneg_of_le
    (fun J => mul_nonneg (abs_nonneg _) (zero_le_one.trans (hw J))) hb
  exact ⟨h, (h.tsum_le_tsum hb hg.summable).trans_eq hg.tsum_eq⟩

theorem push_eval {α β : Type} (p : α → β) (a : α → ℝ) (H : β → ℝ)
    (ha : Summable fun i => |a i|) {M : ℝ} (hH : ∀ J, |H J| ≤ M) :
    (∑' J, pushCoefficients p a J * H J) = ∑' i, a i * H (p i) := by
  have hs : Summable (fun i => a i * H (p i)) :=
    (ha.mul_right M).of_norm_bounded fun i => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hH _) (abs_nonneg _)
  rw [← (hs.hasSum.tsum_fiberwise p).tsum_eq]
  apply tsum_congr
  intro J
  have he (i : p ⁻¹' {J}) : p i = J := i.property
  simp only [pushCoefficients, he, tsum_mul_right]

theorem weight_one_le {d m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (J : Fin m → DriftVertexSlot d) : 1 ≤ vertexWeight c J :=
  Real.one_le_exp (mul_nonneg hc (Finset.sum_nonneg fun _ _ =>
    Real.sqrt_nonneg _))

theorem abs_summable_of_weighted {d m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {b : (Fin m → DriftVertexSlot d) → ℝ}
    (hb : Summable fun J => |b J| * vertexWeight c J) :
    Summable (fun J => |b J|) :=
  hb.of_nonneg_of_le (fun _ => abs_nonneg _) (fun J =>
    le_mul_of_one_le_right (abs_nonneg _) (weight_one_le hc J))

theorem weighted_add {d m : ℕ} {c C D : ℝ}
    {b a : (Fin m → DriftVertexSlot d) → ℝ}
    (hb : WeightedBound c C b) (ha : WeightedBound c D a) :
    WeightedBound c (C + D) (fun J => b J + a J) := by
  have h (J : Fin m → DriftVertexSlot d) :
      |b J + a J| * vertexWeight c J ≤
        |b J| * vertexWeight c J + |a J| * vertexWeight c J := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  have hs := (hb.1.add ha.1).of_nonneg_of_le
    (fun J => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) h
  refine ⟨hs, (hs.tsum_le_tsum h (hb.1.add ha.1)).trans ?_⟩
  rw [hb.1.tsum_add ha.1]
  exact add_le_add hb.2 ha.2

open scoped Matrix
noncomputable def slotProduct {d m : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y) (y : Y)
    (J : Fin m → DriftVertexSlot d) (u : X → Amb d) (v : Y → Amb d) : ℝ :=
  ∏ i, (J i).elim
    (fun x => u (P.proj (g.mat *ᵥ Q.lift y + x.1)) x.2)
    (fun z => v (y + Q.proj z.1) z.2)

theorem slotProduct_bounded {d m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (y : Y) (u : X → Amb d) (v : Y → Amb d) :
    ∃ M : ℝ, ∀ J : Fin m → DriftVertexSlot d, |slotProduct g P Q y J u v| ≤ M := by
  let H (I : Fin m → (X ⊕ Y) × Fin d) := ∏ i, Sum.elim u v (I i).1 (I i).2
  refine ⟨∑ I, |H I|, fun J => ?_⟩
  let I (i : Fin m) : (X ⊕ Y) × Fin d := (J i).elim
    (fun x => (.inl (P.proj (g.mat *ᵥ Q.lift y + x.1)), x.2))
    (fun z => (.inr (y + Q.proj z.1), z.2))
  have he : slotProduct g P Q y J u v = H I := by
    unfold slotProduct H
    apply Finset.prod_congr rfl
    intro i _
    cases h : J i <;> simp [I, h]
  rw [he]
  exact Finset.single_le_sum (fun K _ => abs_nonneg (H K)) (Finset.mem_univ I)

noncomputable def familySum {d m : ℕ} {X Y : Type} [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b : (Fin m → DriftVertexSlot d) → ℝ) (u : X → Amb d) (v : Y → Amb d) : ℝ :=
  ∑ y, ∑' J, b J * slotProduct g P Q y J u v

theorem family_push {d m : ℕ} {α X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (p : α → Fin m → DriftVertexSlot d) (a : α → ℝ)
    (ha : Summable fun i => |a i|) (u : X → Amb d) (v : Y → Amb d) :
    familySum g P Q (pushCoefficients p a) u v =
      ∑ y, ∑' i, a i * slotProduct g P Q y (p i) u v := by
  unfold familySum
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨M, hM⟩ := slotProduct_bounded (m := m) g P Q y u v
  exact push_eval p a (fun J => slotProduct g P Q y J u v) ha hM

theorem family_add {d m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b a : (Fin m → DriftVertexSlot d) → ℝ) (hb : Summable fun J => |b J|)
    (ha : Summable fun J => |a J|) (u : X → Amb d) (v : Y → Amb d) :
    familySum g P Q (fun J => b J + a J) u v =
      familySum g P Q b u v + familySum g P Q a u v := by
  unfold familySum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨M, hM⟩ := slotProduct_bounded (m := m) g P Q y u v
  have hs (f : (Fin m → DriftVertexSlot d) → ℝ) (hf : Summable fun J => |f J|) :
      Summable fun J => f J * slotProduct g P Q y J u v :=
    (hf.mul_right M).of_norm_bounded fun J => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM J) (abs_nonneg _)
  simp_rw [add_mul]
  exact (hs b hb).tsum_add (hs a ha)

theorem finite_family {d m : ℕ} {α : Type} [Fintype α] (c : ℝ) (hc : 0 ≤ c)
    (p : α → Fin m → DriftVertexSlot d) (a : α → ℝ) :
    WeightedBound c (∑ i, |a i| * vertexWeight c (p i)) (pushCoefficients p a) := by
  simpa only [WeightedBound, tsum_fintype] using
    push_weighted p a (vertexWeight c) (weight_one_le hc) (hasSum_fintype _).summable

end SigmaModel.DriftVertices
