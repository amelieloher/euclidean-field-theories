module

public import SigmaModel.Proofs.Mob.Radial.TorusRead
public import SigmaModel.Proofs.Mob.Nested.Mean
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Tools.History.Norms

/-! From the lifted history estimate to the microscopic torus norm, L5261. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg MobMeanProof
open scoped ENNReal NNReal

theorem lifted_torus_lp {n L i k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {β : ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {t w : ℕ → ℕ}
    [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    (hn : 3 ≤ n) (hL : 0 < L) (hik : i ≤ k)
    (ht : L^k ≤ t 0) (hw : L^k ≤ w 0)
    (hcomp : (rectChain t w).IsCompatible g k)
    (hreg : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (Z α C : ℝ) (hZ : 0 < Z) (Ψ : Amb n → Amb n) (hΨ : Measurable Ψ)
    (h : let X := rectChain t w
      SpinLpLe (X.locHistoryLaw g b β k) p
        ((fun q : X.LocHistory k n => spinCellMean (L^(k-i)) 0 none (fun z =>
          Ψ (spinMeanVector 0 (L^i) Z X z none (q ⟨0,by omega⟩)))) -
          α • (fun q : X.LocHistory k n => spinMeanVector 0 (L^k) Z X 0 none (q ⟨0,by omega⟩))) C) :
    ∀ a : Site (t 0) (w 0),
      eLpNorm (fun q : Config (Site (t 0) (w 0)) n =>
        mobAverage a (L^i) (L^(k-i)) (fun z =>
          Ψ (mobMean Z (square z (L^i)) q)-α • mobMean Z (square z (L^i)) q))
        (p:ℝ≥0∞) (torusLaw β (t 0) (w 0) n) ≤ ENNReal.ofReal C := by
  let X := rectChain t w
  let f (a : Site (t 0) (w 0)) (q : Config (Site (t 0) (w 0)) n) :=
    mobAverage a (L^i) (L^(k-i)) (fun z =>
      Ψ (mobMean Z (square z (L^i)) q)-α • mobMean Z (square z (L^i)) q)
  have ht' := (pow_le_pow_right' hL hik).trans ht
  have hw' := (pow_le_pow_right' hL hik).trans hw
  have hme (z : Site (t 0) (w 0)) :
      Measurable (fun q : Config (Site (t 0) (w 0)) n => mobMean Z (square z (L^i)) q) :=
    measurable_mobMean _ _
  have hf : StronglyMeasurable (f 0) := by
    apply Measurable.stronglyMeasurable
    let F (u : MobOffset (L^(k-i))) (q : Config (Site (t 0) (w 0)) n) :=
      Ψ (mobMean Z (square (0 + (((L^i*u.1.val:ℕ):ZMod (t 0)),
        ((L^i*u.2.val:ℕ):ZMod (w 0)))) (L^i)) q) -
        α • mobMean Z (square (0 + (((L^i*u.1.val:ℕ):ZMod (t 0)),
          ((L^i*u.2.val:ℕ):ZMod (w 0)))) (L^i)) q
    change Measurable ((((L^(k-i):ℕ):ℝ)^2)⁻¹ • (fun q => ∑ u, F u q))
    have hF u : Measurable (F u) := by
      unfold F
      exact (hΨ.comp (hme _)).sub ((hme _).const_smul α)
    exact (Finset.measurable_sum _ fun u _ => hF u).const_smul _
  have heq (q : X.LocHistory k n) :
      spinCellMean (L^(k-i)) 0 none (fun z =>
        Ψ (spinMeanVector 0 (L^i) Z X z none (q ⟨0,by omega⟩))) -
        α • spinMeanVector 0 (L^k) Z X 0 none (q ⟨0,by omega⟩) = f 0 (q ⟨0,by omega⟩) := by
    have he := average_radial_read (d := L^(k-i)) ht' hw' Z Ψ (q ⟨0,by omega⟩)
    have he' := cell_vector_read (Periods.square (t 0) (w 0)) rfl (q ⟨0,by omega⟩)
      0 Z ht hw
    have hs : L^i*L^(k-i) = L^k := by rw [← pow_add,Nat.add_sub_of_le hik]
    have hnested := MobMeanNested.proof n (t 0) (w 0) (L^i) (L^(k-i))
      (pow_pos hL _) (pow_pos hL _)
      (Or.inr (by rwa [hs])) (Or.inr (by rwa [hs]))
      0 Z Z hZ hZ (q ⟨0,by omega⟩)
    rw [div_self hZ.ne',one_smul,hs] at hnested
    change spinCellMean (L^(k-i)) 0 none (fun z =>
      Ψ (Z⁻¹ • spinCellMean (L^i) z none (fun x =>
        (q ⟨0,by omega⟩ ((Periods.square (t 0) (w 0)).proj x) : Amb n)))) -
      α • (Z⁻¹ • spinCellMean (L^k) 0 none (fun x =>
        (q ⟨0,by omega⟩ ((Periods.square (t 0) (w 0)).proj x) : Amb n))) = _
    rw [he,he']
    simp only [smul_zero,map_zero]
    rw [← hnested]
    unfold f mobAverage
    rw [smul_comm α,← smul_sub,Finset.smul_sum,← Finset.sum_sub_distrib]
  have hbase := locMarginal_zero_rect (t := t) (w := w) (by omega : 0 < n) g b β
  have hmap := Tools.history_level_eLpNorm (β := β) hn hcomp hreg
    (⟨0,by omega⟩ : Fin (k+1)) (p:ℝ≥0∞) (f 0) hf.aestronglyMeasurable
  change eLpNorm (fun q : X.LocHistory k n => f 0 (q ⟨0,by omega⟩)) _ _ =
    eLpNorm (f 0) _ (X.locMarginal g b β 0) at hmap
  rw [hbase] at hmap
  have hnorm := h.2
  change eLpNorm (fun q : X.LocHistory k n =>
    spinCellMean (L^(k-i)) 0 none (fun z =>
      Ψ (spinMeanVector 0 (L^i) Z X z none (q ⟨0,by omega⟩))) -
      α • spinMeanVector 0 (L^k) Z X 0 none (q ⟨0,by omega⟩)) _ _ ≤ _ at hnorm
  simp_rw [heq] at hnorm
  have hzero : eLpNorm (f 0) (p:ℝ≥0∞) (torusLaw β (t 0) (w 0) n) ≤ ENNReal.ofReal C :=
    hmap.ge.trans hnorm
  intro a
  exact (radial_translate (by omega) ht' hw' β Z α Ψ hΨ (p:ℝ≥0∞) a).le.trans hzero

end SigmaModel.MobRadialBounds
