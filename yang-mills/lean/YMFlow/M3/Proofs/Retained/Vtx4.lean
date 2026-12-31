module

public import YMFlow.M3.Proofs.Retained.Vtx3

/-!
# x.retained, stage B5: the second derivatives of `𝒟` in a gauge direction, the traces

C1, H0, H1 and the vanishing trace of the structure constants, contracted.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type}

namespace Loc

variable {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} (h : Loc v f int) {φ : Gp → T3} (hφ : Vd v.wG φ)

include h

theorem D2_col {x : F → T3} (hx : Vd v.wF x) (k : F) (ψ : Gp) : Vd v.wF fun j => Dt v x j k ψ := by
  have e : (fun j => Dt v x j k ψ) = mv (fun j i => v.D2 i j k ψ) x := funext fun j => tsum_congr fun i => mul_comm _ _
  rw [e]
  exact mv_vd h.ok.hF h.ok.hF ((h.ok.DD2_dd k ψ).tp.ll h.ok.hF h.ok.hF) hx

/-- **C1 contracted in the field slot.** -/
theorem oneC {x : F → T3} (hx : Vd v.wF x) (η ψ : Gp) (k : F) :
    ∑ j ∈ v.supp η, (v.D1 j k ψ * Ex v x j η + Dt v x j k ψ * v.D j η) =
      ∑ j ∈ v.supp ψ, (v.D1 j k η * Ex v x j ψ + Dt v x j k η * v.D j ψ) + ∑' ω, Ex v x k ω * v.CC η ω ψ := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have key : ∀ η ψ, (∀ j, Sm fun i => x i * (v.D1 i j η * v.D1 j k ψ + v.D j η * v.D2 i j k ψ)) ∧
      ∀ j, ∑' i, x i * (v.D1 i j η * v.D1 j k ψ + v.D j η * v.D2 i j k ψ) = v.D1 j k ψ * Ex v x j η + Dt v x j k ψ * v.D j η := by
    intro η ψ
    have s1 : ∀ j, Sm fun i => x i * (v.D1 i j η * v.D1 j k ψ) := fun j =>
      sm_eq ((cx_sm hF hx h.okb.E_ud j η).mul_left (v.D1 j k ψ)) fun i => by ring
    have s2 : ∀ j, Sm fun i => x i * (v.D j η * v.D2 i j k ψ) := fun j =>
      sm_eq ((cx_sm hF hx (h.D_ud1 j) k ψ).mul_left (v.D j η)) fun i => by ring
    refine ⟨fun j => sm_eq ((s1 j).add (s2 j)) fun i => by ring, fun j => ?_⟩
    have e : ∑' i, x i * (v.D1 i j η * v.D1 j k ψ + v.D j η * v.D2 i j k ψ) =
        ∑' i, x i * (v.D1 i j η * v.D1 j k ψ) + ∑' i, x i * (v.D j η * v.D2 i j k ψ) := by
      rw [← (s1 j).summable.tsum_add (s2 j).summable]; exact tsum_congr fun i => mul_add _ _ _
    rw [e]
    unfold Ex Dt cx
    rw [← (cx_sm hF hx h.okb.E_ud j η).summable.tsum_mul_left, ← (cx_sm hF hx (h.D_ud1 j) k ψ).summable.tsum_mul_right]
    exact congrArg₂ (· + ·) (tsum_congr fun i => by ring) (tsum_congr fun i => by ring)
  have hC : GG v.wG v.wG (v.CC η) := (h.ok.C_dd η).gg hG hG
  have t : ∑' i, x i * ∑' ω, v.D1 i k ω * v.CC η ω ψ = ∑' ω, Ex v x k ω * v.CC η ω ψ :=
    (congrFun (congrFun (cx_mm hF hF hG hG hx h.okb.E_ud hC) k) ψ).symm
  have st : Sm fun i => x i * ∑' ω, v.D1 i k ω * v.CC η ω ψ := by
    refine sm_eq (cx_sm_left hF hG hF hx (UD.tp h.okb.E_ud) (hC.col hG ψ) k).iter fun i => ?_
    rw [← (sm_vd_vg hG ((h.ok.E_dd i).row hF k) (hC.col hG ψ)).summable.tsum_mul_left]
    exact tsum_congr fun ω => congrArg _ (mul_comm _ _)
  rw [← t, ← Finset.sum_congr rfl fun j _ => (key η ψ).2 j, ← Finset.sum_congr rfl fun j _ => (key ψ η).2 j,
    ← Summable.tsum_finsetSum fun j _ => ((key η ψ).1 j).summable, ← Summable.tsum_finsetSum fun j _ => ((key ψ η).1 j).summable,
    ← (summable_sum fun j _ => ((key ψ η).1 j).summable).tsum_add st.summable]
  refine tsum_congr fun i => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, h.ok.C1 η ψ i k, mul_add]

include hφ

/-- **`𝒟_{x·}` in a gauge direction.** -/
theorem gE2 {x : F → T3} (hx : Vd v.wF x) (k : F) (ψ : Gp) :
    E2x v x (mv v.D φ) k ψ + Ex v (mv (Ex v x) φ) k ψ =
      mm (Bf v φ) (Ex v x) k ψ + mm (Bt v x φ) v.D k ψ + mm (Ex v x) (Cf v φ) k ψ := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have hEx := (h.E_dd hx).ll hF hG
  have hc : Vd v.wF fun j => v.D1 j k ψ := (h.ok.H_dd k).col hG ψ
  have q1 := ex hF hG hc.vg hEx hφ
  have q2 := ex hF hG (h.D2_col hx k ψ).vg h.ok.D_ll hφ
  have z : ∀ η j, j ∉ v.supp η → Ex v x j η = 0 := fun η j hj => by
    unfold Ex cx; exact (tsum_congr fun i => by rw [h.ok.D1_supp η i j hj, mul_zero]).trans tsum_zero
  have l : ∀ η, φ η * ∑' j, v.D1 j k ψ * Ex v x j η + φ η * ∑' j, Dt v x j k ψ * v.D j η =
      ∑ j ∈ v.supp ψ, (φ η * (v.D1 j k η * Ex v x j ψ) + φ η * (Dt v x j k η * v.D j ψ)) + φ η * ∑' ω, Ex v x k ω * v.CC η ω ψ := fun η => by
    rw [h.tsum_supp (ψ := η) fun j hj => by rw [z η j hj, mul_zero],
      h.tsum_supp (ψ := η) fun j hj => by rw [h.ok.D_supp η j hj, mul_zero], ← mul_add, ← Finset.sum_add_distrib, h.oneC hx η ψ k, mul_add,
      Finset.mul_sum]
    simp only [mul_add]
  have s1 : ∀ j, Sm fun η => φ η * (v.D1 j k η * Ex v x j ψ) := fun j =>
    sm_eq ((cx_sm hG hφ h.okb.B_ud k j).mul_left (Ex v x j ψ)) fun η => by
      rw [show v.B η k j = v.D1 j k η from rfl]; ring
  have s2 : ∀ j, Sm fun η => φ η * (Dt v x j k η * v.D j ψ) := fun j =>
    sm_eq ((sm_vd_vg hG hφ ((h.Dt_dd hx j).row hF k).vg).mul_left (v.D j ψ)) fun η => by ring
  have hCu := h.C_ud
  have s3 : Sm fun η => φ η * ∑' ω, Ex v x k ω * v.CC η ω ψ := by
    refine sm_eq (cx_sm_left hG hG hG hφ hCu ((hEx.gg hF hG).row hF k) ψ).iter fun η => ?_
    rw [← (sm_vg_vd hG ((hEx.gg hF hG).row hF k) ((h.ok.C_dd η).col hG ψ)).summable.tsum_mul_left]
  have e := tsum_congr (L := SummationFilter.unconditional Gp) l
  rw [q1.1.summable.tsum_add q2.1.summable, q1.2, q2.2,
    (summable_sum fun j _ => ((s1 j).add (s2 j)).summable).tsum_add s3.summable,
    Summable.tsum_finsetSum fun j _ => ((s1 j).add (s2 j)).summable] at e
  have r3 : ∑' η, φ η * ∑' ω, Ex v x k ω * v.CC η ω ψ = mm (Ex v x) (Cf v φ) k ψ :=
    (congrFun (congrFun (mm_cx hG hG hG hF hφ hCu (hEx.gg hF hG)) k) ψ).symm
  have r12 : ∀ j, ∑' η, (φ η * (v.D1 j k η * Ex v x j ψ) + φ η * (Dt v x j k η * v.D j ψ)) =
      Bf v φ k j * Ex v x j ψ + Bt v x φ k j * v.D j ψ := fun j => by
    rw [(s1 j).summable.tsum_add (s2 j).summable, h.Bt_eq hφ hx]
    unfold Bf cx
    rw [← (cx_sm hG hφ h.okb.B_ud k j).summable.tsum_mul_right,
      ← (sm_vd_vg hG hφ ((h.Dt_dd hx j).row hF k).vg).summable.tsum_mul_right]
    exact congrArg₂ (· + ·) (tsum_congr fun η => (mul_assoc _ _ _).symm) (tsum_congr fun η => (mul_assoc _ _ _).symm)
  have l1 : E2x v x (mv v.D φ) k ψ = ∑' j, Dt v x j k ψ * mv v.D φ j := by
    rw [h.E2x_eq hx (h.Dφ_vd hφ)]; exact tsum_congr fun j => mul_comm _ _
  have l2 : Ex v (mv (Ex v x) φ) k ψ = ∑' j, v.D1 j k ψ * mv (Ex v x) φ j := tsum_congr fun j => mul_comm _ _
  have m1 : mm (Bf v φ) (Ex v x) k ψ = ∑ j ∈ v.supp ψ, Bf v φ k j * Ex v x j ψ :=
    h.ok.mm_supp _ (Ex v x) (fun ψ j hj => z ψ j hj) k ψ
  have m2 : mm (Bt v x φ) v.D k ψ = ∑ j ∈ v.supp ψ, Bt v x φ k j * v.D j ψ := h.ok.mm_supp _ v.D h.ok.D_supp k ψ
  rw [l1, l2, m1, m2, ← r3, add_comm (∑' j, Dt v x j k ψ * mv v.D φ j), e, ← Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => r12 j)

/-- **The trace of `Σ φ_ψ B_ψ` vanishes.** -/
theorem gT1 : tr (Bf v φ) = 0 := by
  unfold Bf
  rw [(tr_cx h.ok.hG h.ok.hF hφ h.okb.B_ud).2]
  refine (tsum_congr fun ψ => ?_).trans tsum_zero
  rw [VD.tr_B h.ok ψ, ← h.ok.H0 ψ, Finset.sum_eq_zero fun k _ => by rw [h.W1_zero, zero_mul], mul_zero]

/-- **The trace of the second-order term.** -/
theorem gT2 {x : F → T3} (hx : Vd v.wF x) : tr (Bt v x φ) = pr (mv v.W2 x) (mv v.D φ) := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have hW := h.okb.W2_gg
  have t := tr_cx (hF.prod hG) hF (ox_vd hF hx hφ) h.Bi_ud
  have hv : Vg v.wF (mv v.W2 x) := by
    obtain ⟨K, C, hC, h1⟩ := hW
    obtain ⟨C', hC', h2⟩ := hx (K + 6)
    refine ⟨K, C * C' * IsWt.Z v.wF, mul_nonneg (mul_nonneg hC hC') hF.Z_nonneg, fun a => ?_⟩
    have ha := (hF.pow_pos a K).le
    refine ((hF.sm_of (C := C * C' * v.wF a ^ K) fun b => ?_).2).trans (le_of_eq (by ring))
    have p6 := (hF.pow_pos b 6).le
    calc n3 (v.W2 a b * x b) * v.wF b ^ 6 ≤ n3 (v.W2 a b) * n3 (x b) * v.wF b ^ 6 := mul_le_mul_of_nonneg_right (n3_mul_le _ _) p6
      _ ≤ C * (v.wF a ^ K * v.wF b ^ K) * n3 (x b) * v.wF b ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a b) (n3_nonneg _)) p6
      _ = C * v.wF a ^ K * (n3 (x b) * v.wF b ^ (K + 6)) := by ring
      _ ≤ C * v.wF a ^ K * C' := mul_le_mul_of_nonneg_left (h2 b) (mul_nonneg hC ha)
      _ = C * C' * v.wF a ^ K := by ring
  have q := ex hF hG hv h.ok.D_ll hφ
  unfold Bt
  have t1 : ∑' p : F × Gp, ox x φ p * tr (v.Bi p.1 p.2) = ∑' ψ, ∑' i, ox x φ (i, ψ) * tr (v.Bi i ψ) :=
    (t.1.tsum_prod (f := fun p : F × Gp => ox x φ p * tr (v.Bi p.1 p.2))).trans
      (t.1.tsum_comm (f := fun p : F × Gp => ox x φ p * tr (v.Bi p.1 p.2)))
  rw [t.2, t1]
  refine (tsum_congr fun ψ => ?_).trans q.2
  have sW : ∀ k, Sm fun i => x i * v.W2 i k := fun k => sm_vd_vg hF hx (hW.col hF k)
  have e1 : ∀ i, ox x φ (i, ψ) * tr (v.Bi i ψ) = φ ψ * ∑ k ∈ v.supp ψ, x i * (v.W2 i k * v.D k ψ) := fun i => by
    rw [VD.tr_Bi h.ok i ψ, ← h.ok.H1 ψ i, ← Finset.mul_sum]
    have : ∀ k ∈ v.supp ψ, v.W2 i k * v.D k ψ + v.W1 k * v.D1 i k ψ = v.W2 i k * v.D k ψ := fun k _ => by
      rw [h.W1_zero, zero_mul, add_zero]
    rw [Finset.sum_congr rfl this]; unfold ox; ring
  have s : ∀ k, Sm fun i => x i * (v.W2 i k * v.D k ψ) := fun k => sm_eq ((sW k).mul_left (v.D k ψ)) fun i => by ring
  rw [tsum_congr e1, (summable_sum fun k _ => (s k).summable).tsum_mul_left,
    Summable.tsum_finsetSum fun k _ => (s k).summable, h.tsum_supp (ψ := ψ) fun k hk => by rw [h.ok.D_supp ψ k hk, mul_zero]]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  unfold mv
  rw [← (sm_eq (sW k) fun i => by rw [h.ok.W2_symm k i, mul_comm] : Sm fun i => v.W2 k i * x i).summable.tsum_mul_right]
  exact tsum_congr fun i => by rw [h.ok.W2_symm k i]; ring

/-- The structure constants contracted with an internal vector are internal. -/
theorem Cf_int (hi : ∀ ψ, ¬ int ψ → φ ψ = 0) {ω ψ : Gp} (hn : ¬ int ω ∨ ¬ int ψ) : Cf v φ ω ψ = 0 := by
  have := hφ
  unfold Cf cx
  refine (tsum_congr fun η => ?_).trans tsum_zero
  by_cases hη : int η
  · rw [h.C_int η ω ψ hη hn, mul_zero]
  · rw [hi η hη, zero_mul]

/-- **The trace of `[φ,·]` vanishes.** -/
theorem gT0 : tr (Cf v φ) = 0 := by
  unfold Cf
  rw [(tr_cx h.ok.hG h.ok.hG hφ h.C_ud).2]
  refine (tsum_congr fun ψ => ?_).trans tsum_zero
  rw [show tr (v.CC ψ) = 0 from h.ok.trC ψ, mul_zero]

end Loc

end YMFlow.M3.Proofs.Retained
