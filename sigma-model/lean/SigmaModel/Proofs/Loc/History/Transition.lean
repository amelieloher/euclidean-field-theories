module

public import SigmaModel.Statements.Loc.History
public import Mathlib.MeasureTheory.Integral.Pi

/-! Forward transition regularity and unit mass for the history laws (L767–L773, L2765). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocHistoryProof

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

private theorem blockKernel_congr (G : StepGrid) (c : ℝ) {s t : Lattice → Amb n}
    (h : ∀ k ∈ G.block, s k = t k) (v : Amb n) :
    G.blockKernel c s v = G.blockKernel c t v := by
  have hm : G.mean s = G.mean t :=
    Finset.sum_congr rfl fun k hk => by rw [h k hk]
  unfold StepGrid.blockKernel
  dsimp only
  rw [hm]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

theorem transition_continuous (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hg : (g i).IsRegular A) (hb : 0 < b i) :
    Continuous (fun p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n =>
      X.locTransition g b i p.1 p.2) := by
  classical
  unfold TorusChain.locTransition
  apply continuous_finsetProd _ fun Y _ => ?_
  let site := (X.per i).siteOf (g i) (X.per (i + 1)) Y
  have h := (hBlock n (g i) A (b i) hn hg hb).1.continuous
  let read : Config (X.Grp i) n × Config (X.Grp (i + 1)) n →
      ((g i).block → Amb n) × Amb n :=
    fun p => (fun k => (p.1 (site k) : Amb n), (p.2 Y : Amb n))
  have hr : Continuous read := by
    refine (continuous_pi fun k => ?_).prodMk ?_
    · exact continuous_subtype_val.comp ((continuous_apply (site k)).comp continuous_fst)
    · exact continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)
  refine (h.comp hr).congr fun p => ?_
  apply blockKernel_congr
  intro k hk
  exact dite_eq_left hk

theorem transition_pos (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hg : (g i).IsRegular A) (hb : 0 < b i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) :
    0 < X.locTransition g b i q V := by
  apply Finset.prod_pos
  intro Y _
  exact ((hBlock n (g i) A (b i) hn hg hb).2
    (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))).1 (V Y)

theorem transition_lintegral (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hg : (g i).IsRegular A) (hb : 0 < b i) (q : Config (X.Grp i) n) :
    ∫⁻ V, ENNReal.ofReal (X.locTransition g b i q V) ∂productUnif (X.Grp (i + 1)) n = 1 := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure (productUnif (X.Grp (i + 1)) n) := by
    unfold productUnif
    infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have ht := transition_continuous (n := n) X g b hBlock A hn i hg hb
  have hpair : Continuous (fun V : Config (X.Grp (i + 1)) n => (q, V)) :=
    continuous_const.prodMk continuous_id
  have hc := ht.comp hpair
  change Continuous (fun V => X.locTransition g b i q V) at hc
  have hint : Integrable (X.locTransition g b i q) (productUnif (X.Grp (i + 1)) n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun V => (transition_pos X g b hBlock A hn i hg hb q V).le)]
  have hm : ∫ V, X.locTransition g b i q V ∂productUnif (X.Grp (i + 1)) n = 1 := by
    unfold TorusChain.locTransition productUnif
    let f (Y : X.Grp (i + 1)) (v : Sph n) :=
      (g i).blockKernel (b i)
        (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) v
    change (∫ V, ∏ Y, f Y (V Y) ∂Measure.pi (fun _ => sphUnif n)) = 1
    rw [integral_fintype_prod_eq_prod f]
    have hmass (Y : X.Grp (i + 1)) : ∫ v, f Y v ∂sphUnif n = 1 :=
      ((hBlock n (g i) A (b i) hn hg hb).2
        (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))).2
    simp only [hmass, Finset.prod_const_one]
  rw [hm, ENNReal.ofReal_one]

end SigmaModel.LocHistoryProof
