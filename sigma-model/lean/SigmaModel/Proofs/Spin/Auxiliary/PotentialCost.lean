module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Proofs.Lift.FlatCost.CostKernel
import SigmaModel.Proofs.Lift.FlatScore.BlockMean
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import SigmaModel.Proofs.Lift.FlatCost.CostIdentity
import SigmaModel.Proofs.Spin.Auxiliary.ChartJets

/-!
# Block cost for `SpinAuxPotentialBound.Stmt`
L3297–L3301 and L3322–L3326. The common-pole chart is a specialization of the
one-block graph expansion.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinAuxPotential

open LiftFlat LiftFlatScore

noncomputable section

/-- Place the block spins and its output in a common-pole slice. -/
def costSlice {I : Type} {n : ℕ} (t : ℝ) (e : Sph n) (u : I → Amb n) (v : Amb n) :
    Slice (Option I) n :=
  (t, e, fun i => i.elim v (fun _ => 0), fun i => i.elim 0 u)

theorem costSlice_mem {I : Type} [Fintype I] {n : ℕ} {t : ℝ} (e : Sph n)
    (u : I → Amb n) (v : Amb n) (ht : |t| ≤ 1 / 4096) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) : costSlice t e u v ∈ sliceBox (Option I) n := by
  refine ⟨?_, e.property, ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, costSlice] using ht
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    cases i
    · exact hv
    · simp [costSlice]
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    cases i with
    | none => simp [costSlice]
    | some j => exact hu j

theorem costSlice_read {I : Type} {n : ℕ} (t : ℝ) (e : Sph n)
    (u : I → Amb n) (v : Amb n) (hu : ∀ i, inner ℝ (e : Amb n) (u i) = 0)
    (hv : inner ℝ (e : Amb n) v = 0) :
    sliceOutput (costSlice t e u v) none = v ∧
      ∀ i, sliceInput (costSlice t e u v) (some i) = u i := by
  constructor
  · simp [sliceOutput, costSlice, Bg.spinProj, hv]
  · intro i
    simp [sliceInput, sliceOutput, tangentRead, costSlice, Bg.spinProj, hu i]

/-- The normalized error after subtracting the observation quadratic. -/
def blockError {n : ℕ} (g : StepGrid) (p : Slice (Option g.block) n) : ℝ :=
  (blockData g p).quartic + p.1 * (blockData g p).remainder

theorem blockError_jet {n : ℕ} {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ sliceBox (Option g.block) n, JetAt 4 (blockError g) p C := by
  apply JetAt.compact (sliceBox_compact _ _)
  intro p hp
  let S := Slice (Option g.block) n
  let v := fun p : S => sliceOutput p none
  let u := fun (k : g.block) (p : S) => sliceInput p (some k)
  let m := fun p : S => ∑ k : g.block, g.weight k • u k p
  let a := fun p : S => ∑ k : g.block, g.weight k * ‖u k p‖ ^ 2
  have hv : ContDiffAt ℝ 4 v p := contDiffAt_sliceOutput p none 4
  have hu (k : g.block) : ContDiffAt ℝ 4 (u k) p := contDiffAt_sliceInput hp (some k) 4
  have hm : ContDiffAt ℝ 4 m p := ContDiffAt.sum fun k _ => (hu k).const_smul _
  have ha : ContDiffAt ℝ 4 a p := ContDiffAt.sum fun k _ => contDiffAt_const.mul (by
    simpa only [← real_inner_self_eq_norm_sq] using (hu k).inner ℝ (hu k))
  have hm₂ : ContDiffAt ℝ 4 (fun p => ‖m p‖ ^ 2 / 2) p := by
    simpa only [← real_inner_self_eq_norm_sq] using (hm.inner ℝ hm).div_const 2
  have hv₂ : ContDiffAt ℝ 4 (fun p => ‖v p‖ ^ 2 / 2) p := by
    simpa only [← real_inner_self_eq_norm_sq] using (hv.inner ℝ hv).div_const 2
  have hN : ContDiffAt ℝ 4 (fun p => (blockData g p).normal₀) p := by
    change ContDiffAt ℝ 4 (fun p => -‖v p‖ ^ 2 / 2 + ‖m p‖ ^ 2 / 2) p
    simpa only [neg_div] using hv₂.neg.add hm₂
  have hq : ContDiffAt ℝ 4 (fun p => (blockData g p).quartic) p :=
    (((ha.div_const 2).sub hm₂).neg.mul ((hv.sub hm).inner ℝ hm)).add
      ((hN.pow 2).div_const 2)
  exact hq.add (contDiffAt_fst.mul ((blockData_jet hg hp).of_le (by norm_num)))

/-- The common-pole observation cost splits into a constant, its Gaussian
quadratic, and a smooth error multiplied by the fourth power of the scale. -/
theorem block_cost {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (e V : Sph n) (q : Lattice → Sph n)
    (u : g.block → Amb n) (v : Amb n) {b τ : ℝ}
    (hb : 0 < b) (hτ : 0 ≤ τ) (ht : τ ^ 2 ≤ 1 / 4096)
    (hu : ∀ k, ‖u k‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu' : ∀ k, inner ℝ (e : Amb n) (u k) = 0) (hv' : inner ℝ (e : Amb n) v = 0)
    (hq : ∀ k : g.block, (q k : Amb n) =
      graphHeight (τ ^ 2) (u k) • (e : Amb n) + τ • u k)
    (hV : (V : Amb n) = graphHeight (τ ^ 2) v • (e : Amb n) + τ • v) :
    -Real.log (g.blockKernel b (fun k => (q k : Amb n)) V) =
      -Real.log (LocDerivative.noiseScale b e) - b +
        (b * τ ^ 2) * (‖v - ∑ k : g.block, g.weight k • u k‖ ^ 2 / 2) +
        (b * τ ^ 4) * blockError g (costSlice (τ ^ 2) e u v) := by
  let p := costSlice (τ ^ 2) e u v
  have ht' : |τ ^ 2| ≤ 1 / 4096 := by simpa only [abs_of_nonneg (sq_nonneg τ)] using ht
  have hp := costSlice_mem e u v ht' hu hv
  have hread : sliceOutput p none = v ∧ ∀ k, sliceInput p (some k) = u k :=
    costSlice_read (τ ^ 2) e u v hu' hv'
  obtain ⟨hO, hI⟩ := hread
  have htP : p.1 = τ ^ 2 := rfl
  have h := cost_block_expansion hn hg e V (fun k => (q k : Amb n)) hb hτ p hp htP rfl
    (fun k => by rw [htP, hI]; exact hq k) (fun _ _ => by simp)
    (by rw [htP, hO]; exact hV)
  have hm : (blockData g p).m = ∑ k : g.block, g.weight k • u k := by
    unfold blockData
    simp only [hI]
  rw [h, hm, show (blockData g p).u = v from hO, blockError]
  change _ + (b * τ ^ 2) * (_ + τ ^ 2 * (blockData g p).quartic +
    (τ ^ 2) ^ 2 * (blockData g p).remainder) =
      _ + (b * τ ^ 2) * _ + (b * τ ^ 4) *
        ((blockData g p).quartic + τ ^ 2 * (blockData g p).remainder)
  ring

/-- Pull back the bounded cost error by the clipped site coordinates. -/
theorem blockError_comp_jet {n : ℕ} {g : StepGrid} {Agrid : ℕ → ℝ} (hg : g.IsRegular Agrid) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : E) (e : Sph n) (u : E → g.block → Amb n) (v : E → Amb n) {t A : ℝ},
      |t| ≤ 1 / 4096 → 1 ≤ A → (∀ i, ‖u p i‖ ≤ 1) → ‖v p‖ ≤ 1 →
      (∀ i, JetAt 4 (fun x => u x i) p A) → JetAt 4 v p A →
      JetAt 4 (fun x => blockError g (costSlice t e (u x) (v x))) p (24 * C * A ^ 4) := by
  obtain ⟨C, hC, h⟩ := blockError_jet (n := n) hg
  refine ⟨C, hC, ?_⟩
  intro E _ _ p e u v t A ht hA hu hv hU hV
  have hA₀ := zero_le_one.trans hA
  have hzero : JetAt 4 (fun _ : E => (0 : Amb n)) p A :=
    (JetAt.const 4 0 p).mono (by simpa using hA₀)
  have hO : JetAt 4 (fun x (i : Option g.block) => i.elim (v x) (fun _ => 0)) p A := by
    apply jet_pi hA₀
    intro i
    cases i
    · exact hV
    · exact hzero
  have hI : JetAt 4 (fun x (i : Option g.block) => i.elim 0 (u x)) p A := by
    apply jet_pi hA₀
    intro i
    cases i with
    | none => exact hzero
    | some j => exact hU j
  have he : JetAt 4 (fun _ : E => (e : Amb n)) p A :=
    (JetAt.const 4 _ p).mono (by simpa using hA)
  have htA : ‖t‖ ≤ A := ht.trans ((by norm_num : (1 / 4096 : ℝ) ≤ 1).trans hA)
  have hT := (JetAt.const 4 t p).mono htA
  have hp := costSlice_mem e (u p) (v p) ht hu hv
  have hj : JetAt 4 (fun x => costSlice t e (u x) (v x)) p A := by
    simpa only [max_self, costSlice] using hT.pair (he.pair (hO.pair hI))
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simpa only [Function.comp_def, max_eq_right hA, hfac] using hj.comp (h _ hp)

/-- The normalized observation remainder attached to one auxiliary block. -/
def transitionBlockError {n : ℕ} (X : TorusChain) (g : StepGrid) (e : Sph n)
    (t : ℝ) (u : X.Grp 0 → Amb n) (v : X.Grp 1 → Amb n) (y : X.Grp 1) : ℝ :=
  blockError g (costSlice t e (fun k : g.block => u ((X.per 0).siteOf g (X.per 1) y k)) (v y))

/-- Sum the one-block observation expansion and identify the folded mean. -/
theorem transition_cost {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (X : TorusChain) (e : Sph n)
    (q : Config (X.Grp 0) n) (V : Config (X.Grp 1) n)
    (u : X.Grp 0 → Amb n) (v : X.Grp 1 → Amb n) {b τ : ℝ}
    (hb : 0 < b) (hτ : 0 ≤ τ) (ht : τ ^ 2 ≤ 1 / 4096)
    (hu : ∀ k, ‖u k‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1)
    (hu' : ∀ k, inner ℝ (e : Amb n) (u k) = 0)
    (hv' : ∀ y, inner ℝ (e : Amb n) (v y) = 0)
    (hq : ∀ k, (q k : Amb n) = graphHeight (τ ^ 2) (u k) • (e : Amb n) + τ • u k)
    (hV : ∀ y, (V y : Amb n) = graphHeight (τ ^ 2) (v y) • (e : Amb n) + τ • v y) :
    let Q := foldKernel (X.per 1).lift (X.per 0).proj g.avg;
    -Real.log (X.locTransition (fun _ => g) (fun _ => b) 0 q V) =
      (∑ _ : X.Grp 1, (-Real.log (LocDerivative.noiseScale b e) - b)) +
        (b * τ ^ 2) * (∑ y, ‖v y - (∑ x, Q y x • u x)‖ ^ 2 / 2) +
        (b * τ ^ 4) * (∑ y, transitionBlockError X g e (τ ^ 2) u v y) := by
  intro Q
  let z := fun y k => (X.per 0).siteOf g (X.per 1) y k
  have hmean (y : X.Grp 1) : (∑ k : g.block, g.weight k • u (z y k)) =
      ∑ x, Q y x • u x := by
    rw [LiftFlatScore.weightedMean_eq hg.lawful (X.per 0) (X.per 1) y u]
    exact (Finset.sum_subtype g.block (fun _ => Iff.rfl) (fun k => g.weight k • u (z y k))).symm
  have hblock (y : X.Grp 1) :=
    block_cost hn hg e (V y) (fun k => q (z y k)) (fun k => u (z y k)) (v y)
      hb hτ ht (fun k => hu _) (hv y) (fun k => hu' _) (hv' y) (fun k => hq _) (hV y)
  have hpos (y : X.Grp 1) :
      0 < g.blockKernel b (fun k => (q (z y k) : Amb n)) (V y) :=
    LocDerivative.blockKernel_pos hn hg b _ _
  change -Real.log (∏ y, g.blockKernel b (fun k => (q (z y k) : Amb n)) (V y)) = _
  rw [Real.log_prod (fun y _ => (hpos y).ne'), ← Finset.sum_neg_distrib]
  simp_rw [hblock, hmean]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, transitionBlockError, z]

end

end SigmaModel.SpinAuxPotential
