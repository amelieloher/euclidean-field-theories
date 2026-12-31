module

public import SigmaModel.Proofs.Lift.ResampleCoupled.ForwardFiber

/-! A reference history with a retained conditioning coordinate (L3813, L3844). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

/-- The type of all levels above the microscopic one. -/
abbrev Future (j : ℕ) := ∀ k : Fin j, Config (X.Grp (k.val + 1)) n

/-- Assemble a history while retaining the conditioning coordinate of the bottom pair. -/
@[expose] def assemble {U : Type*} (j : ℕ)
    (z : (U × Config (X.Grp 0) n) × Future (n := n) X j) :
    U × X.LocHistory j n := (z.1.1, Fin.cases z.1.2 z.2)

theorem measurable_assemble {U : Type*} [MeasurableSpace U] (j : ℕ) :
    Measurable (assemble (n := n) (U := U) X j) := by
  apply measurable_fst.fst.prodMk
  apply Measurable.of_eval
  intro k
  refine Fin.cases ?_ (fun a => ?_) k
  · exact measurable_fst.snd
  · exact (measurable_pi_apply a).comp measurable_snd

/-- The second history grown from the second bottom coordinate, with the first coordinate
retained. -/
@[expose] noncomputable def reference {U : Type*} [MeasurableSpace U] (j : ℕ)
    (ρ : Measure (U × Config (X.Grp 0) n))
    (κ : Kernel (Config (X.Grp 0) n) (Future (n := n) X j)) :
    Measure (U × X.LocHistory j n) :=
  (ρ ⊗ₘ κ.comap Prod.snd measurable_snd).map (assemble X j)

theorem lintegral_reference {U : Type*} [MeasurableSpace U] (j : ℕ)
    (ρ : Measure (U × Config (X.Grp 0) n)) [IsFiniteMeasure ρ]
    (κ : Kernel (Config (X.Grp 0) n) (Future (n := n) X j)) [IsMarkovKernel κ]
    (hκ : ∀ q, κ q = X.liftFutureLaw g b q)
    (F : U × X.LocHistory j n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂reference X j ρ κ =
      ∫⁻ z, ∫⁻ V, F (z.1, Fin.cases z.2 V) ∂X.liftFutureLaw (J := j) g b z.2 ∂ρ := by
  rw [reference, lintegral_map hF (measurable_assemble X j)]
  have hm : Measurable (fun z : (U × Config (X.Grp 0) n) × Future (n := n) X j =>
      F (assemble X j z)) := hF.comp (measurable_assemble X j)
  rw [Measure.lintegral_compProd hm]
  simp only [Kernel.comap_apply, hκ, assemble]

/-- Fubini for a real integrable test of the reference history. -/
theorem integral_reference {U : Type*} [MeasurableSpace U] (j : ℕ)
    (ρ : Measure (U × Config (X.Grp 0) n)) [IsFiniteMeasure ρ]
    (κ : Kernel (Config (X.Grp 0) n) (Future (n := n) X j)) [IsMarkovKernel κ]
    (hκ : ∀ q, κ q = X.liftFutureLaw g b q)
    (F : U × X.LocHistory j n → ℝ) (hF : Integrable F (reference X j ρ κ)) :
    ∫ z, F z ∂reference X j ρ κ =
      ∫ z, ∫ V, F (z.1, Fin.cases z.2 V) ∂X.liftFutureLaw (J := j) g b z.2 ∂ρ := by
  have hm : AEMeasurable (assemble (n := n) (U := U) X j)
      (ρ ⊗ₘ κ.comap Prod.snd measurable_snd) := (measurable_assemble X j).aemeasurable
  rw [reference] at hF ⊢
  have hi := (integrable_map_measure hF.aestronglyMeasurable hm).mp hF
  rw [integral_map hm hF.aestronglyMeasurable]
  have hi' : Integrable (fun z => F (assemble X j z))
      (ρ ⊗ₘ κ.comap Prod.snd measurable_snd) := hi
  rw [Measure.integral_compProd hi']
  simp only [Kernel.comap_apply, hκ, assemble]

/-- Appending one forward step gives the same reference law as sampling the entire new future. -/
theorem reference_succ [IsProbabilityMeasure (sphUnif n)] {U : Type*} [MeasurableSpace U]
    (A : ℕ → ℝ) (hn : 2 ≤ n) (j : ℕ)
    (hr : ∀ k < j + 1, (g k).IsRegular A ∧ 0 < b k)
    (ρ : Measure (U × Config (X.Grp 0) n)) [IsFiniteMeasure ρ]
    (κ : Kernel (Config (X.Grp 0) n) (Future (n := n) X j)) [IsMarkovKernel κ]
    (κ' : Kernel (Config (X.Grp 0) n) (Future (n := n) X (j + 1))) [IsMarkovKernel κ']
    (hκ : ∀ q, κ q = X.liftFutureLaw g b q)
    (hκ' : ∀ q, κ' q = X.liftFutureLaw g b q) :
    jointAppend X g b j (reference X j ρ κ) = reference X (j + 1) ρ κ' := by
  let : IsMarkovKernel (forwardStep (n := n) X g b j) :=
    forwardStep_markov X g b A hn j (hr j (by omega))
  let : IsFiniteMeasure (reference X j ρ κ) := by unfold reference; infer_instance
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  let T (z : (U × X.LocHistory j n) × Config (X.Grp (j + 1)) n) :
      U × X.LocHistory (j + 1) n := (z.1.1, Fin.snoc z.1.2 z.2)
  have hT : Measurable T :=
    measurable_fst.fst.prodMk ((LocHistoryProof.measurable_snoc X).comp
      (measurable_fst.snd.prodMk measurable_snd))
  rw [jointAppend]
  change (∫⁻ z, F z ∂Measure.map T _) = _
  rw [lintegral_map hF hT]
  have hm : Measurable (fun z => F (T z)) := hF.comp hT
  rw [Measure.lintegral_compProd hm, lintegral_reference X g b _ ρ κ' hκ' F hF]
  let η : Kernel (U × X.LocHistory j n) (Config (X.Grp (j + 1)) n) :=
    (forwardStep X g b j).comap (fun p : U × X.LocHistory j n => p.2 (Fin.last j))
      ((measurable_pi_apply _).comp measurable_snd)
  let H (p : U × X.LocHistory j n) := ∫⁻ W, F (T (p,W)) ∂η p
  have hH : Measurable H := hm.lintegral_kernel_prod_right'
  change (∫⁻ p, H p ∂reference X j ρ κ) = _
  rw [lintegral_reference X g b j ρ κ hκ H hH]
  refine lintegral_congr fun z => ?_
  have hF' : Measurable (fun h : X.LocHistory (j + 1) n => F (z.1,h)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hs := lintegral_future_succ X g b A hn j hr z.2 _ hF'
  simpa only [H, η, Kernel.comap_apply, T] using hs.symm

/-- The restriction of a history to an earlier prefix. -/
@[expose] def restrictHistory {j J : ℕ} (h : j ≤ J) (q : X.LocHistory J n) : X.LocHistory j n :=
  fun k => q (Fin.castLE (Nat.succ_le_succ h) k)

theorem measurable_prefix {j J : ℕ} (h : j ≤ J) : Measurable (restrictHistory (n := n) X h) :=
  Measurable.of_eval fun k => measurable_pi_apply (Fin.castLE (Nat.succ_le_succ h) k)

theorem prefix_snoc {j : ℕ} (p : X.LocHistory j n) (V : Config (X.Grp (j + 1)) n) :
    restrictHistory X (Nat.le_succ j) (Fin.snoc p V) = p := by
  funext k
  exact Fin.snoc_castSucc (α := fun k : Fin (j + 2) => Config (X.Grp k) n) V p k

/-- A reference law drops its last observation by Markov normalization. -/
theorem reference_drop [IsProbabilityMeasure (sphUnif n)] {U : Type*} [MeasurableSpace U]
    (A : ℕ → ℝ) (hn : 2 ≤ n) (j : ℕ)
    (hr : ∀ k < j + 1, (g k).IsRegular A ∧ 0 < b k)
    (ρ : Measure (U × Config (X.Grp 0) n)) [IsFiniteMeasure ρ]
    (κ : Kernel (Config (X.Grp 0) n) (Future (n := n) X j)) [IsMarkovKernel κ]
    (κ' : Kernel (Config (X.Grp 0) n) (Future (n := n) X (j + 1))) [IsMarkovKernel κ']
    (hκ : ∀ q, κ q = X.liftFutureLaw g b q)
    (hκ' : ∀ q, κ' q = X.liftFutureLaw g b q) :
    (reference X (j + 1) ρ κ').map (fun z => (z.1, restrictHistory X (Nat.le_succ j) z.2)) =
      reference X j ρ κ := by
  let : IsMarkovKernel (forwardStep (n := n) X g b j) :=
    forwardStep_markov X g b A hn j (hr j (by omega))
  let : IsFiniteMeasure (reference X j ρ κ) := by unfold reference; infer_instance
  rw [← reference_succ X g b A hn j hr ρ κ κ' hκ hκ']
  unfold jointAppend
  have hm : Measurable (fun z : U × X.LocHistory (j + 1) n =>
      (z.1, restrictHistory X (Nat.le_succ j) z.2)) :=
    measurable_fst.prodMk ((measurable_prefix X _).comp measurable_snd)
  have hsn : Measurable (fun z : (U × X.LocHistory j n) × Config (X.Grp (j + 1)) n =>
      (z.1.1, Fin.snoc (α := fun k : Fin (j + 2) => Config (X.Grp k) n) z.1.2 z.2)) :=
    measurable_fst.fst.prodMk ((LocHistoryProof.measurable_snoc X).comp
      (measurable_fst.snd.prodMk measurable_snd))
  rw [Measure.map_map hm hsn]
  have he : (fun z : (U × X.LocHistory j n) × Config (X.Grp (j + 1)) n =>
      (z.1.1, restrictHistory X (Nat.le_succ j) (Fin.snoc z.1.2 z.2))) = Prod.fst := by
    funext z
    exact Prod.ext rfl (prefix_snoc X z.1.2 z.2)
  change Measure.map (fun z : (U × X.LocHistory j n) × Config (X.Grp (j + 1)) n =>
    (z.1.1, restrictHistory X (Nat.le_succ j) (Fin.snoc z.1.2 z.2))) _ = _
  rw [he, map_fst_compProd]

end SigmaModel.ResampleCoupled

