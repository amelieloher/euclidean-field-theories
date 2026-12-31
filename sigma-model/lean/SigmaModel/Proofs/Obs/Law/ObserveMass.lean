module

public import SigmaModel.Statements.Obs.Law
import SigmaModel.Proofs.Obs.Law.BlockKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# ObserveMass

The observation preserves total mass as asserted at L2172. The continuity and
strict positivity follow from the one-block laws at L767–L773.
-/

public section

open MeasureTheory

namespace SigmaModel
namespace ObsLaw

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  [Fintype G] [Fintype G'] (g : StepGrid) (T : Periods G) (T' : Periods G') (b : ℝ)

private noncomputable def transition (q : Config G n) (V : Config G' n) : ℝ :=
  ∏ Y, g.blockKernel b (fun k => (q (T.siteOf g T' Y k) : Amb n)) (V Y)

private theorem blockKernel_congr (g : StepGrid) (b : ℝ) {s t : Lattice → Amb n}
    (h : ∀ k ∈ g.block, s k = t k) (v : Amb n) :
    g.blockKernel b s v = g.blockKernel b t v := by
  have hm : g.mean s = g.mean t :=
    Finset.sum_congr rfl fun k hk => by rw [h k hk]
  unfold StepGrid.blockKernel
  dsimp only
  rw [hm]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

variable {A : ℕ → ℝ} (h : BlockKernel.Stmt) (hn : 2 ≤ n)
  (hg : g.IsRegular A) (hb : 0 < b)

omit [Fintype G] in
include h hn hg hb in
private theorem transition_continuous :
    Continuous (fun p : Config G n × Config G' n => transition g T T' b p.1 p.2) := by
  classical
  unfold transition
  apply continuous_finsetProd _ fun Y _ => ?_
  let site := T.siteOf g T' Y
  let read : Config G n × Config G' n → (g.block → Amb n) × Amb n :=
    fun p => (fun k => (p.1 (site k) : Amb n), (p.2 Y : Amb n))
  have hr : Continuous read := by
    refine (continuous_pi fun k => ?_).prodMk ?_
    · exact continuous_subtype_val.comp ((continuous_apply (site k)).comp continuous_fst)
    · exact continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)
  refine ((h n g A b hn hg hb).1.continuous.comp hr).congr fun p => ?_
  apply blockKernel_congr
  intro k hk
  exact dite_eq_left hk

omit [Fintype G] in
include h hn hg hb in
private theorem transition_pos (q : Config G n) (V : Config G' n) :
    0 < transition g T T' b q V := by
  apply Finset.prod_pos
  intro Y _
  exact ((h n g A b hn hg hb).2 (fun k => q (T.siteOf g T' Y k))).1 (V Y)

omit [Fintype G] in
include h hn hg hb in
private theorem transition_mass (q : Config G n) :
    ∫ V, transition g T T' b q V ∂productUnif G' n = 1 := by
  let := isProbabilityMeasure_sphUnif (show 0 < n by omega)
  unfold transition productUnif
  rw [integral_fintype_prod_eq_prod (fun (Y : G') (v : Sph n) =>
    g.blockKernel b (fun k => (q (T.siteOf g T' Y k) : Amb n)) v)]
  have hm (Y : G') :
      ∫ v : Sph n, g.blockKernel b (fun k => (q (T.siteOf g T' Y k) : Amb n)) v
        ∂sphUnif n = 1 :=
    ((h n g A b hn hg hb).2 (fun k => q (T.siteOf g T' Y k))).2
  simp only [hm, Finset.prod_const_one]

omit [Fintype G] in
private theorem transition_bounded
    (hc : Continuous (fun p : Config G n × Config G' n => transition g T T' b p.1 p.2)) :
    ∃ C : ℝ, ∀ (q : Config G n) (V : Config G' n), ‖transition g T T' b q V‖ ≤ C := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun q V => hC (q, V) (Set.mem_univ _)⟩

private theorem observe_continuous {𝕜 : Type*} [RCLike 𝕜]
    (hc : Continuous (fun p : Config G n × Config G' n => transition g T T' b p.1 p.2))
    {C : ℝ} (hC : ∀ q V, ‖transition (n := n) g T T' b q V‖ ≤ C)
    {f : Config G n → 𝕜} (hf : Integrable f (productUnif G n)) :
    Continuous (g.observe T T' b f) := by
  let K := transition (n := n) g T T' b
  have hcast : Continuous (RCLike.ofReal : ℝ → 𝕜) := RCLike.ofRealLI.continuous
  have hp (V : Config G' n) : Continuous (fun q : Config G n => (q, V)) :=
    continuous_id.prodMk continuous_const
  have hq (q : Config G n) : Continuous (fun V : Config G' n => (q, V)) :=
    continuous_const.prodMk continuous_id
  change Continuous (fun V => ∫ q, f q * (K q V : 𝕜) ∂productUnif G n)
  refine continuous_of_dominated (F := fun V q => f q * (K q V : 𝕜))
    (bound := fun q => ‖f q‖ * C) ?_ ?_ (hf.norm.mul_const C) ?_
  · intro V
    exact hf.aestronglyMeasurable.mul ((hcast.comp hc).comp (hp V)).aestronglyMeasurable
  · intro V
    filter_upwards with q
    rw [norm_mul, RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_left (hC q V) (norm_nonneg _)
  · filter_upwards with q
    have hfc : Continuous (fun _ : Config G' n => f q) := continuous_const
    have hv := (hcast.comp hc).comp (hq q)
    exact hfc.mul hv

include h hn hg hb in
private theorem observe_mass
    (hc : Continuous (fun p : Config G n × Config G' n => transition g T T' b p.1 p.2))
    {C : ℝ} (hC : ∀ q V, ‖transition (n := n) g T T' b q V‖ ≤ C)
    {f : Config G n → ℂ} (hf : Integrable f (productUnif G n)) :
    ∫ V, g.observe T T' b f V ∂productUnif G' n = ∫ q, f q ∂productUnif G n := by
  let := isProbabilityMeasure_sphUnif (show 0 < n by omega)
  have : IsFiniteMeasure (productUnif G n) := by unfold productUnif; infer_instance
  have : IsFiniteMeasure (productUnif G' n) := by unfold productUnif; infer_instance
  let K := transition (n := n) g T T' b
  let F (q : Config G n) (V : Config G' n) := f q * (K q V : ℂ)
  have hi : Integrable (Function.uncurry F) ((productUnif G n).prod (productUnif G' n)) := by
    refine (hf.comp_fst _).mul_bdd (c := C)
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Complex.norm_real]
    exact hC p.1 p.2
  have hm (q : Config G n) : (∫ V, (K q V : ℂ) ∂productUnif G' n) = 1 := by
    rw [integral_complex_ofReal, transition_mass g T T' b h hn hg hb q, Complex.ofReal_one]
  change (∫ V, ∫ q, F q V ∂productUnif G n ∂productUnif G' n) = _
  rw [← integral_integral_swap hi]
  simp only [F, integral_const_mul, hm, mul_one]

include h hn hg hb in
private theorem observe_pos
    (hc : Continuous (fun p : Config G n × Config G' n => transition g T T' b p.1 p.2))
    {C : ℝ} (hC : ∀ q V, ‖transition (n := n) g T T' b q V‖ ≤ C)
    {f : Config G n → ℝ} (hf : Integrable f (productUnif G n)) (hf₀ : ∀ q, 0 ≤ f q)
    (hfpos : 0 < ∫ q, f q ∂productUnif G n) (V : Config G' n) :
    0 < g.observe T T' b f V := by
  let K := transition (n := n) g T T' b
  let H (q : Config G n) := f q * K q V
  have hp : Continuous (fun q : Config G n => (q, V)) := continuous_id.prodMk continuous_const
  have hi : Integrable H (productUnif G n) :=
    hf.mul_bdd (c := C) (hc.comp hp).aestronglyMeasurable (ae_of_all _ (fun q => hC q V))
  have hpos (q : Config G n) : 0 < K q V := transition_pos g T T' b h hn hg hb q V
  have hs : Function.support H = Function.support f := by
    ext q
    simp [Function.mem_support, H, (hpos q).ne']
  change 0 < ∫ q, H q ∂productUnif G n
  rw [integral_pos_iff_support_of_nonneg (fun q => mul_nonneg (hf₀ q) (hpos q).le) hi, hs]
  exact (integral_pos_iff_support_of_nonneg hf₀ hf).mp hfpos

end ObsLaw

theorem ObserveMass.proof : ObserveMass.Stmt := by
  intro n g A b hn hg hb G G' _ _ _ _ T T' _
  have hc := ObsLaw.transition_continuous g T T' b BlockKernel.proof hn hg hb
  obtain ⟨_, hC⟩ := ObsLaw.transition_bounded g T T' b hc
  refine ⟨fun f hf => ⟨?_, ?_⟩, fun f hf hnonneg hpos V => ?_⟩
  · exact ObsLaw.observe_continuous g T T' b hc hC hf
  · exact ObsLaw.observe_mass g T T' b BlockKernel.proof hn hg hb hc hC hf
  · exact ObsLaw.observe_pos g T T' b BlockKernel.proof hn hg hb hc hC hf hnonneg hpos V

end SigmaModel
