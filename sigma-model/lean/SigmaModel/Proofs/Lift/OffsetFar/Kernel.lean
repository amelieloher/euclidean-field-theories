module

public import SigmaModel.Proofs.Lift.OffsetFar.Component
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-! LiftOffsetFar. Common coefficient bounds for the finitely many jet orders used at L4106. -/

public section

namespace SigmaModel.LiftOffsetFar

open Classical LiftGrowth

noncomputable section

theorem uniform_smooth (hSmooth : LiftOneSmooth.Stmt)
    (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C Q : ℝ) (hc : 0 < c) (hcC : c ≤ C) (hQ : 1 ≤ Q)
    (r J : ℕ) (Cjet : ℕ → ℝ) :
    ∃ E : ℕ, ∃ K b₀ : ℝ, 1 ≤ K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
      D.strength ≤ Q * D.nextStrength → D.nextStrength ≤ Q * D.strength →
      ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
        LiftSmoothKernel (D.kernel X i) ∧
        ∀ (w : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n), w.length ≤ r → w.IsUnit →
          ∀ x a (q : Config (X.Grp i ⊕ X.Grp (i + 1)) n),
            |locWordDeriv w (fun v => D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x a) q| ≤
              K * D.strength ^ E := by
  choose E he using hSmooth n hn L hL φ A F σpoly Bpoly d c C Q hc hcC hQ
  choose K b₀ hK hb₀ h using fun j => he j J Cjet
  let S := Finset.range (r + 1)
  let E' := ∑ j ∈ S, E j
  let K' := 1 + ∑ j ∈ S, K j
  let b₀' := ∑ j ∈ S, b₀ j
  have hS : 0 ∈ S := by simp [S]
  have hb₀' : Real.exp 1 < b₀' := (hb₀ 0).trans_le
    (Finset.single_le_sum (fun j _ => (Real.exp_pos 1).le.trans (hb₀ j).le) hS)
  have hK' : 1 ≤ K' := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hK j).le)
  refine ⟨E', K', b₀', hK', hb₀', ?_⟩
  intro D hD horder hlocal hC hspec hq₁ hq₂ X i hperiod
  have hb₀le j (hj : j ∈ S) : b₀ j ≤ D.strength :=
    (Finset.single_le_sum (fun j _ => (Real.exp_pos 1).le.trans (hb₀ j).le) hj).trans hD
  have hb : 1 ≤ D.strength := by linarith [Real.add_one_le_exp 1, hb₀', hD]
  refine ⟨(h 0 D (hb₀le 0 hS) horder hlocal hC hspec hq₁ hq₂ X i hperiod).1, ?_⟩
  intro w hw hu x a q
  have hm : w.length ∈ S := by simp [S]; omega
  have hh := (h w.length D (hb₀le _ hm) horder hlocal hC hspec hq₁ hq₂ X i hperiod).2
    w rfl hu x a q
  refine hh.trans ?_
  exact mul_le_mul
    ((Finset.single_le_sum (fun j _ => (hK j).le) hm).trans (by dsimp [K']; linarith))
    (pow_le_pow_right₀ hb (Finset.single_le_sum (fun j _ => Nat.zero_le (E j)) hm))
    (by positivity) (by linarith)

/-- The range and common coefficient estimates give the data of the local expansion. -/
theorem component_data {n J L r : ℕ} [NeZero L]
    (hn : 3 ≤ n) (X : TorusChain) (i : Fin J)
    (D : LiftStepData n L) (P : ℝ) (hP : 1 ≤ P) (k : ℕ)
    (hgrid : D.grid.IsLawful) (hperiod : LiftPatchPeriod D X i)
    (hcard : ∀ a : LiftLabel (X.Grp (i.val + 1)) n,
      (columnSupport X D.grid i (Real.log D.strength) a).card + 1 ≤ k)
    (hrange : ∀ x a,
      (Real.log D.strength ^ 18 < X.liftParentDist D.grid i x.1 a.1 →
        ∀ q V, D.kernel X i q V x a = 0) ∧
      ∀ q q' V V',
        Set.EqOn q q' {y | (X.per i).dist x.1 y ≤ Real.log D.strength ^ 18} →
        Set.EqOn V V' {Z | X.liftParentDist D.grid i x.1 Z ≤ Real.log D.strength ^ 18} →
        D.kernel X i q V x a = D.kernel X i q' V' x a)
    (hjet : LiftSmoothKernel (D.kernel X i) ∧
      ∀ (w : LocWord (X.Grp i ⊕ X.Grp (i.val + 1)) n), w.length ≤ r → w.IsUnit →
        ∀ x a (q : Config (X.Grp i ⊕ X.Grp (i.val + 1)) n),
          |locWordDeriv w (fun v => D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x a) q| ≤ P) :
    ComponentData X i D.grid (D.kernel X i) (Real.log D.strength) P r k :=
  ⟨by omega, hgrid, hperiod.1, hjet.1, fun x a => (hrange x a).1,
    fun x a => (hrange x a).2, hcard, hP, fun x a w hw hu q => hjet.2 w hw hu x a q⟩

end
end SigmaModel.LiftOffsetFar
