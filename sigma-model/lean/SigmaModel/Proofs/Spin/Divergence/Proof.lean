module

public import SigmaModel.Proofs.Spin.Divergence.InstantiateLevel
public import SigmaModel.Proofs.Spin.Divergence.LevelGeometry
public import SigmaModel.Proofs.Spin.Divergence.ExceptionalTail
public import SigmaModel.Proofs.Spin.Divergence.UniformScales

/-!
# SpinDivergenceTransfer

L3308–L3317 and L3358–L3371. The finite weighted inverse on a prescribed
auxiliary torus returns the fixed field, with spatial decay and an error
small in every specified joint-history moment.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace Matrix ENNReal NNReal

namespace SigmaModel

open Bg SpinDivergence SpinPredictionBounds SpinOutput SpinSmoothing
noncomputable section

theorem SpinDivergenceTransfer.proof : SpinDivergenceTransfer.Stmt := by
  classical
  intro n hn φ hφ Ag Fc c₀ c C hc hC
  obtain ⟨L₁,hL₁,haux⟩ := uniform_auxiliary_budget n hn φ hφ Ag Fc c₀ c C hc hC
  obtain ⟨L₂,hL₂,hgeo⟩ := SpinAuxWindows.proof φ hφ
  obtain ⟨L₃,hL₃,htails⟩ := true_joint_chord_tails n hn φ Ag Fc
  let L₀ := max L₁ (max L₂ L₃)
  refine ⟨L₀,hL₁.trans (le_max_left _ _),?_⟩
  intro L _ hL hdy K A σpoly hA hreg P Dlog H M₀ hP hH hM₀ M a D₀ d hM ha hD₀
  have hL₁' : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL₂' : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL₃' : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL₃₀ : 3 ≤ L := hL₁.trans hL₁'
  by_cases hfree : ∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
      (∀ k, IsForm Fc (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf
  · obtain ⟨ct,Ct,Pt,hct,hCt,hPt,ht⟩ :=
      htails L hL₃' hdy K A σpoly hreg P Dlog H M₀ hP hH hM₀ hfree
    let Kdiff := 2*stiffGamma n L+2*M₀
    have hdiff : 0 < Kdiff := by dsimp only [Kdiff]; linarith [gamma_pos hn (by omega : 2 ≤ L)]
    obtain ⟨Bgeo,hBgeo,hgeo'⟩ := hgeo L hL₂' a Kdiff ha hdiff
    obtain ⟨Jo,Bo,hJo,hBo,ho⟩ := output_scale_bound a Kdiff
    let K₁ := 400*Jo
    have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
    obtain ⟨α,Pcov,Bcov,hα,hPcov,hBcov,hcov⟩ :=
      haux L hL₁' hreg.1 σpoly A a K₁ D₀ d hA ha hK₁ hD₀
    obtain ⟨Cs,hCsα,hCsP⟩ := TransferConstants.exists_constants n α Pcov hα hPcov
    obtain ⟨Cp,hCp,hpatch⟩ := local_patch_score_budget n Fc A D₀ hA hD₀
    obtain ⟨Bsc,J,hBsc,hsc⟩ := uniform_slice_scales n L hn Cs a M Cp d ha hM hCp
    let C' := max 3 (Cs.Cspatial*(max 1 (14/Cs.α))^10)
    refine ⟨Cs.α/14,Pt,by positivity [Cs.α_pos],hPt,fun p hp => ⟨C',by
      exact (by norm_num : (0:ℝ) < 3).trans_le (le_max_left _ _),?_⟩⟩
    intro Pper hPper
    obtain ⟨Bhist,hBhist,hhist⟩ := ht Pper hPper
    obtain ⟨Bt,hBt,htail⟩ := uniform_exceptional_tail a Kdiff ct Ct M p ha hct hCt hM hp
    let Bmin := max Bgeo (max Bo (max Bcov (max Bsc Bt)))
    let b₀ := max Bhist (max (2*Bmin) (max (2*M₀+4)
      (2*stiffGamma n L*Pper/Real.log L)))
    have hb₀ : 1 < b₀ := hBhist.trans_le (le_max_left _ _)
    refine ⟨b₀,J,hb₀,?_⟩
    intro N β b B Y κ G s hin hform hfree' hscale i hi hB t w _ _ X had hmargin
    have hremaining (k : ℕ) (hk : k ≤ N) : IsRemaining n β ((L:ℝ)^k) (B k) ∧
        |b k-B k| ≤ M₀ := hscale.2.2.2 k hk |>.2
    have hB' : 2*M₀+4 ≤ B (i+1) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
    have hgap : 2*stiffGamma n L*Pper ≤ B (i+1)*Real.log L :=
      (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < L)))).mp
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB)))
    obtain ⟨hlevels,hdiffs,_⟩ := period_scales hn (by omega : 2 ≤ L) hM₀.le
      (hPt.le.trans hPper) b B hremaining hi hB' hgap
    have hBmono (k : ℕ) (hk : k ≤ i+1) : B (i+1) ≤ B k := by
      have hh := (hlevels k hk).1
      exact (le_add_of_nonneg_right
        (mul_nonneg (gamma_pos hn (by omega)).le (by positivity))).trans hh
    have hbmin (k : ℕ) (hk : k ≤ i+1) : Bmin ≤ b k := by
      have h := (le_max_left (2*Bmin) _).trans ((le_max_right _ _).trans hB)
      linarith [hBmono k hk,(hlevels k hk).2.2.2.1]
    have hb : Bmin ≤ b i := hbmin i (by omega)
    have hb' : Bmin ≤ b (i+1) := hbmin (i+1) le_rfl
    have hsteps (k : ℕ) (hk : k < i+1) : (K.grid k).IsRegular Ag ∧ 0 < b k :=
      ⟨by rw [hreg.2.1]; exact hreg.1,zero_lt_one.trans (hlevels k (by omega)).2.1⟩
    have hbi := (hsteps i (by omega)).2
    have hbi' : 0 < b (i+1) := zero_lt_one.trans (hlevels (i+1) le_rfl).2.1
    have hlog := log_comparison hM₀.le (hB'.trans (hBmono i (by omega))) (hremaining i (by omega)).2
    intro g r X₀ σ o O₀ S S' O ε ε' hO R hR hjet U₀ hscore D f Mf m hMf hf hMtest hsite
    have hσlo : 1+Real.log (b i)/2 ≤ σ := hlog.2.2.2.2.1
    have hσhi : σ ≤ 2*(1+Real.log (b i)) := hlog.2.2.2.2.2.1
    have hgeq : g = ordinaryGrid φ L := by change K.grid i = _; rw [hreg.2.1]
    have hhBgeo : Bgeo ≤ Bmin := le_max_left _ _
    have hhBo : Bo ≤ Bmin := (le_max_left _ _).trans (le_max_right _ _)
    have hhBcov : Bcov ≤ Bmin := (le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have hhBsc : Bsc ≤ Bmin := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hhBt : Bt ≤ Bmin := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hdiff' : |b (i+1)-b i| ≤ Kdiff := hdiffs i (by omega)
    obtain ⟨hout,hsource,hwin,hmar,hinj⟩ :=
      hgeo' (b i) (b (i+1)) (hhBgeo.trans hb) (hhBgeo.trans hb') hdiff' o
    obtain ⟨hσ₃,hl,hlong,hcard,hsc'⟩ := hsc (b i) σ (hhBsc.trans hb) hσlo hσhi
    have hscD := hsc' o D rfl rfl
    obtain ⟨hσ₁,hγ,hγ₁,hl',hγ',hRout,hsmall,hout'⟩ :=
      ho (b i) (b (i+1)) σ (hhBo.trans hb) (hhBo.trans hb') hdiff' hσlo hσhi
    have hauxcoarse : (X₀.per 0).IsCoarse g (X₀.per 1) := by
      rw [hgeq]; exact SpinContraction.auxiliary_coarse φ L r
    have hcompatible : X.IsCompatible K.grid (i+1) := had.compatible
    have hTU : (X.per i).IsCoarse g (X.per (i+1)) := had.compatible i (by omega)
    obtain ⟨ht₁,ht₂,ht₃,hsize⟩ := hhist s β b B Y κ hin hscale i t w had hmargin
      ((le_max_left _ _).trans hB)
    have hLong : (X.per i).Long (24*(r:ℝ)) :=
      SpinErrorFieldsBounds.rectangle_long (t i) (w i) _ (hlong.trans (hsize i (by omega)).1)
        (hlong.trans (hsize i (by omega)).2)
    let Z : TransferGeometry (L := L) (r := r) g (X.per i) (X.per (i+1)) o :=
      ⟨hauxcoarse,hTU,by simpa only [hgeq] using hsource,by simpa only [hgeq] using hwin,
        by simpa only [hgeq] using hmar,hinj (X.per i) hLong⟩
    have hcoef := hreg.2.2.2.2.2 i
    let Fpatch := ambientMainPatch (n := n) K i σ (b i) (κ i) + R
    obtain ⟨hFpatch,hFp⟩ := hpatch K i σ (b i) (κ i) σpoly (by linarith)
      (by linarith [(hlevels i (by omega)).2.1]) (hform i) hcoef R hR d hjet
    have hbudget (V : Config (X.Grp (i+1)) n)
        (hV : spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V)) :
        ∃ W : WeightedAuxiliary (G := X.Grp i) D g
          (SpinAuxiliary.pullOutput (X.per (i+1)) O₀ V) Cs.α Cs.P₀ (1/2) (spinNoise D.b),
          W.chart.label = Z.label := by
      have hO' : O.IsRegularStep (ordinaryGrid φ L) Ag Fc c₀ c C (κ i) (G i) ε ε' := by
        simpa only [← hgeq] using hO
      have hwin' (y : X₀.Grp 1) : O₀+(X₀.per 1).lift y ∈ S' := by
        change g.index o+(X₀.per 1).lift y ∈ spinWindow (g.index o) (spinOutputRadius a (b (i+1)))
        rw [hgeq]
        exact hout y
      have hregion := (hout' O₀ n ⟨O₀,spinWindow_centre O₀ _⟩ rfl).1 _ hV
      have he : spinNoise (b i)*(400*Jo*σ^12)/2 = spinNoise (b i)*K₁*σ^12/2 := by
        dsimp only [K₁]; ring
      rw [he] at hregion
      have hchord := lifted_output_chord (L := L) (r := r) (X.per (i+1)) O₀ S'
        (spinWindow_centre O₀ (spinOutputRadius a (b (i+1)))) V hwin'
        (spinNoise (b i)*K₁*σ^12) (by positivity)
        hregion
      let label : X₀.Grp 0 ↪ X.Grp i := Z.label
      change ∃ W : WeightedAuxiliary (G := X.Grp i) D g
        (SpinAuxiliary.pullOutput (X.per (i+1)) O₀ V) Cs.α Cs.P₀ (1/2) (spinNoise D.b),
        W.chart.label = label
      rw [hCsα,hCsP,hgeq]
      exact hcov (b i) σ (hhBcov.trans hb) hσlo hσhi K i O (κ i) (G i) ε ε' hO'
        hcoef R hR hjet _ hchord label
    have hparent := ht₃ ((X.per i).proj o)
    rw [DriftHighPrediction.blockOf_project (hsteps i (by omega)).1.lawful hTU] at hparent
    have htail' := htail (b i) (b (i+1)) σ (hhBt.trans hb) (hhBt.trans hb') hdiff'
      hσlo hσhi (X.per i) (X.per (i+1)) o O₀ (X.spinJoint K.grid b β i) ht₁ ht₂ hparent
    have hfin := instantiate_level Cs X K b β Ag hn hcompatible hsteps σ a M Cp d J p hp C' hCp
      (le_max_left _ _) (le_max_right _ _) hσ₃ hsmall (κ i) (hform i) O c₀ R hFpatch hFp
      hscore o Z hLong hscD hcard hbudget htail' f Mf m hMf hf hMtest hsite
    dsimp only at hfin ⊢
    rw [show (fun x y : X.Grp i => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (X.Grp i)) from Subsingleton.elim _ _] at hfin
    exact hfin
  · refine ⟨1,1,by norm_num,by norm_num,fun p hp => ⟨1,by norm_num,fun Pper hPper =>
      ⟨2,0,by norm_num,?_⟩⟩⟩
    intro N β b B Y κ G s hin hform hfree'
    exact (hfree ⟨κ,G,hform,hin.2.1,hfree'⟩).elim

end

end SigmaModel


