module

public import SigmaModel.Proofs.Point.Patch.ProductRestriction
public import SigmaModel.Proofs.Lift.ResampleCoupled.ForwardFiber
public import SigmaModel.Proofs.Lift.ResampleCoupled.BlockProduct
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Lift.ResampleInitial.Forward

/-! Forward laws on embedded sets of descendant blocks (L7615). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.PointPatch

open ResampleCoupled

variable {n : ℕ}

private theorem blockLaw_probability {G : StepGrid} {A : ℕ → ℝ} {c : ℝ}
    (hn : 2 ≤ n) (hG : G.IsRegular A) (hc : 0 < c) (q : Config G.block n) :
    IsProbabilityMeasure (liftBlockLaw G c q) := by
  classical
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let s : Lattice → Sph n := fun k => if hk : k ∈ G.block then q ⟨k,hk⟩
    else Classical.choice (show Nonempty (Sph n) from ⟨q ⟨0, by
      have h := hG.lawful.origin
      exact (ObsGrid.mem_block_iff_index hG.lawful _).mpr h⟩⟩)
  have he (v : Sph n) : G.blockKernel c
      (fun k => if hk : k ∈ G.block then (q ⟨k,hk⟩ : Amb n) else 0) v =
      G.blockKernel c (fun k => (s k : Amb n)) v := by
    apply LocDerivative.blockKernel_congr
    intro k hk
    simp [s, hk]
  have hp := (BlockKernel.proof n G A c hn hG hc).2 s
  have hi : Integrable (fun v : Sph n => G.blockKernel c (fun k => (s k : Amb n)) v)
      (sphUnif n) := by
    by_contra h
    rw [integral_undef h] at hp
    exact zero_ne_one hp.2
  constructor
  unfold liftBlockLaw
  simp_rw [he]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun v => (hp.1 v).le), hp.2, ENNReal.ofReal_one]


variable (X Y : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

/-- A family of embeddings of complete blocks through the specified observation depth. -/
structure BlockEmbedding (j : ℕ) where
  site : ∀ i, Y.Grp i ↪ X.Grp i
  child : ∀ i < j, ∀ (z : Y.Grp (i + 1)) (k : (g i).block),
    site i ((Y.per i).siteOf (g i) (Y.per (i + 1)) z k) =
      (X.per i).siteOf (g i) (X.per (i + 1)) (site (i + 1) z) k

private theorem step_restriction [IsProbabilityMeasure (sphUnif n)]
    {j : ℕ} (E : BlockEmbedding X Y g j) {i : ℕ} (hi : i < j)
    (A : ℕ → ℝ) (hn : 2 ≤ n) (hr : (g i).IsRegular A ∧ 0 < b i)
    (q : Config (X.Grp i) n) :
    MeasurePreserving (fun V : Config (X.Grp (i + 1)) n => fun z => V (E.site _ z))
      (forwardStep X g b i q) (forwardStep Y g b i (fun z => q (E.site _ z))) := by
  rw [forwardStep_apply X g b A hn i hr, forwardStep_apply Y g b A hn i hr,
    ← productBlockLaw X i g b A hn hr.1 hr.2, ← productBlockLaw Y i g b A hn hr.1 hr.2]
  let μ (z : X.Grp (i + 1)) := liftBlockLaw (g i) (b i) (readBlock X (g i) i q z)
  let (z : X.Grp (i + 1)) : IsProbabilityMeasure (μ z) :=
    blockLaw_probability hn hr.1 hr.2 _
  have h := product_restriction (E.site (i + 1)) μ
  have he (z : Y.Grp (i + 1)) :
      readBlock X (g i) i q (E.site _ z) =
        readBlock Y (g i) i (fun z => q (E.site _ z)) z := by
    funext k
    change q _ = q (E.site i _)
    rw [E.child i hi z k]
  simpa only [μ, he] using h

/-- Restricting the terminal configuration of a forward history commutes with observation
along embedded complete blocks. -/
theorem terminal_lintegral_restriction [IsProbabilityMeasure (sphUnif n)]
    {j : ℕ} (E : BlockEmbedding X Y g j) (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < j, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) (m : ℕ) (hm : m ≤ j)
    (f : Config (Y.Grp m) n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ V, f (fun z => (Fin.cases q V : X.LocHistory m n) (Fin.last m) (E.site m z))
        ∂X.liftFutureLaw (J := m) g b q) =
      ∫⁻ V, f ((Fin.cases (fun z => q (E.site 0 z)) V : Y.LocHistory m n) (Fin.last m))
        ∂Y.liftFutureLaw (J := m) g b (fun z => q (E.site 0 z)) := by
  induction m with
  | zero =>
    let : IsProbabilityMeasure (X.liftFutureLaw (J := 0) g b q) :=
      Tools.liftFutureLaw_probability X g b A hn (by omega) q
    let : IsProbabilityMeasure (Y.liftFutureLaw (J := 0) g b (fun z => q (E.site 0 z))) :=
      Tools.liftFutureLaw_probability Y g b A hn (by omega) _
    simp
  | succ m ih =>
    let r (V : Config (X.Grp (m + 1)) n) : Config (Y.Grp (m + 1)) n :=
      fun z => V (E.site _ z)
    let F (h : X.LocHistory (m + 1) n) := f (r (h (Fin.last (m + 1))))
    let F' (h : Y.LocHistory (m + 1) n) := f (h (Fin.last (m + 1)))
    have hF : Measurable F := hf.comp
      ((Measurable.of_eval fun z => measurable_pi_apply (E.site _ z)).comp
        (measurable_pi_apply _))
    have hF' : Measurable F' := hf.comp (measurable_pi_apply _)
    have hr' : ∀ k < m + 1, (g k).IsRegular A ∧ 0 < b k := fun k hk => hr k (by omega)
    change (∫⁻ V, F (Fin.cases q V) ∂X.liftFutureLaw g b q) =
      ∫⁻ V, F' (Fin.cases (fun z => q (E.site 0 z)) V) ∂Y.liftFutureLaw g b _
    have hleft := lintegral_future_succ X g b A hn m hr' q F hF
    have hright := lintegral_future_succ Y g b A hn m hr'
      (fun z : Y.Grp 0 => q (E.site 0 z)) F' hF'
    refine hleft.trans (Eq.trans ?_ hright.symm)
    simp only [F, F', Fin.snoc_last]
    let K (v : Config (Y.Grp m) n) := ∫⁻ w, f w ∂forwardStep Y g b m v
    have hK : Measurable K := hf.lintegral_kernel
    have hstep (v : Config (X.Grp m) n) :
        (∫⁻ w, f (r w) ∂forwardStep X g b m v) = K (fun z => v (E.site m z)) :=
      (step_restriction X Y g b E (by omega) A hn (hr' m (by omega)) v).lintegral_comp hf
    simp_rw [hstep]
    exact ih (by omega) K hK


/-- Real terminal averages agree along embedded blocks. -/
theorem terminal_hat_restriction [IsProbabilityMeasure (sphUnif n)]
    {j : ℕ} (E : BlockEmbedding X Y g j) (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < j, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) (f : Config (Y.Grp j) n → ℝ)
    (hf : Measurable f) :
    X.liftHat (J := j) g b
      (fun h => f (fun z => h (Fin.last j) (E.site j z))) q =
    Y.liftHat (J := j) g b
      (fun h => f (h (Fin.last j))) (fun z => q (E.site 0 z)) := by
  let q' : Config (Y.Grp 0) n := fun z => q (E.site 0 z)
  let u (V : ∀ k : Fin j, Config (X.Grp (k.val + 1)) n) : Config (Y.Grp j) n :=
    fun z => (Fin.cases q V : X.LocHistory j n) (Fin.last j) (E.site j z)
  let v (V : ∀ k : Fin j, Config (Y.Grp (k.val + 1)) n) : Config (Y.Grp j) n :=
    (Fin.cases q' V : Y.LocHistory j n) (Fin.last j)
  have hu : Measurable u := (Measurable.of_eval fun z => measurable_pi_apply (E.site j z)).comp
    ((measurable_pi_apply (Fin.last j)).comp
      ((LiftInitial.measurable_cases X).comp (measurable_const.prodMk measurable_id)))
  have hv : Measurable v := (measurable_pi_apply (Fin.last j)).comp
      ((LiftInitial.measurable_cases Y).comp (measurable_const.prodMk measurable_id))
  have he : (X.liftFutureLaw (J := j) g b q).map u =
      (Y.liftFutureLaw (J := j) g b q').map v := by
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF hu, lintegral_map hF hv]
    exact terminal_lintegral_restriction X Y g b E A hn hr q j le_rfl F hF
  change (∫ V, f (u V) ∂X.liftFutureLaw (J := j) g b q) =
    ∫ V, f (v V) ∂Y.liftFutureLaw (J := j) g b q'
  rw [← integral_map hu.aemeasurable hf.aestronglyMeasurable,
      ← integral_map hv.aemeasurable hf.aestronglyMeasurable, he]

end SigmaModel.PointPatch
