module

public import SigmaModel.Proofs.Lift.InverseSource.Analytic
public import SigmaModel.Proofs.Lift.InverseSource.GlobalSource
public import SigmaModel.Proofs.Lift.InverseSource.TransportError
public import SigmaModel.Proofs.Lift.FlatScore.Proof
public import SigmaModel.Proofs.Lift.SourceExpansion.Proof

/-!
# LiftInverseSourceExpansion

L4036–L4042. The source polynomials are sent through the frozen Gaussian
angle operator. Their weighted coefficients are uniform, while the
source remainder, positive contraction terms and varying Gaussian data
all carry one inverse strength.
-/

public section

namespace SigmaModel

open Bg LiftInverseSource
open scoped Matrix

noncomputable section

private theorem inverse_source_main (hSource : LiftSourceExpansion.Stmt) :
    LiftInverseSourceExpansion.Stmt := by
  intro n hn φ Ag F L _ hL σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨a₀, B₀, ha₀, hB₀, esrc, hsrc⟩ :=
    hSource n hn φ Ag F L hL σpoly Bpoly d hσ hBpoly
  obtain ⟨a, B, bpoly, ha, hB, hbpoly, hpoly⟩ :=
    flat_polynomial_data n hn φ Ag F L hL a₀ B₀ c C ha₀ hB₀ hc hcC
  obtain ⟨A, bg, dg, hA, hbg, hgauss⟩ :=
    common_gaussian_bounds n hn φ Ag F L hL c C hc hcC
  obtain ⟨escore, hscore⟩ := LiftFlatScore.proof n hn φ Ag F L hL σpoly Bpoly d hσ hBpoly
  obtain ⟨Eglob, hglob⟩ := global_source_bounds n L hn φ Ag F σpoly Bpoly d
  obtain ⟨e₀, hanalytic⟩ := common_inverse_approximation (n := n) (L := L)
    c C A B₀ dg escore esrc Eglob hc hcC hA hB₀
  obtain ⟨bslice, hbslice, hsl⟩ := slice_threshold n
  refine ⟨a, B, ha, hB, e₀, fun J Cjet => ?_⟩
  obtain ⟨Ksrc, bsrc, hKsrc, hbsrc, hsource⟩ := hsrc Cjet
  obtain ⟨Kscore, bscore, hKscore, hbscore, hsc⟩ := hscore Cjet
  obtain ⟨Kglob, bglob, hKglob, hbglob, hgl⟩ := hglob Cjet
  obtain ⟨K, ba, hK, hba, hana⟩ := hanalytic J Kscore Ksrc Kglob hKscore hKsrc hKglob
  let b₀ := max bpoly (max bg (max bslice (max bsrc (max bscore (max bglob ba)))))
  refine ⟨K, b₀, hK, hbpoly.trans_le (le_max_left _ _), ?_⟩
  intro D hb hl _ _ hprec e α X s g
  have hbpoly' : bpoly ≤ D.strength := (le_max_left _ _).trans hb
  have hbrest := (le_max_right _ _).trans hb
  have hbg' : bg ≤ D.strength := (le_max_left _ _).trans hbrest
  have hbrest' := (le_max_right _ _).trans hbrest
  have hbslice' : bslice ≤ D.strength := (le_max_left _ _).trans hbrest'
  have hbrest'' := (le_max_right _ _).trans hbrest'
  have hbsrc' : bsrc ≤ D.strength := (le_max_left _ _).trans hbrest''
  have hbrest''' := (le_max_right _ _).trans hbrest''
  have hbscore' : bscore ≤ D.strength := (le_max_left _ _).trans hbrest'''
  have hbrest₄ := (le_max_right _ _).trans hbrest'''
  have hbglob' : bglob ≤ D.strength := (le_max_left _ _).trans hbrest₄
  have hba' : ba ≤ D.strength := (le_max_right _ _).trans hbrest₄
  obtain ⟨hb₁, hs, hg, hsmall⟩ := hsl D.strength hbslice'
  have hslice (V : Config ((liftAux L D.strength).Grp 1) n) :=
    parent_slice_jets D hn hl hb₁ hs hg hsmall V α
  obtain ⟨f₀, f₁, hd₀, hd₁, hnorm, hrem⟩ := hsource D hbsrc' hl e α
  obtain ⟨q₀, q₁, hdegree, hcoeff, he₀, he₁⟩ := hpoly D hbpoly'
    hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hprec e α.1 f₀ f₁ hd₀ hd₁ hnorm
  obtain ⟨hcard, hsmall', hjets⟩ := hgauss D hbg'
    hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hprec e
  have hdata : CommonGaussianBudget D e c C A dg :=
    ⟨hcard, hsmall', hprec, fun w hw => hjets w ((outputBox_mem D w).mp hw)⟩
  have hweight (i : D.InputCoord ⊕ D.OutputCoord) : 1 ≤ D.polyWeight a₀ α.1 i :=
    polyWeight_one_le D ha₀.le α.1 i
  have hn₀ := LiftFlat.polyNorm_mono (fun _ => zero_le_one) hweight f₀
  have hn₁ := LiftFlat.polyNorm_mono (fun _ => zero_le_one) hweight f₁
  have hn₀' := LiftFlat.polyNorm_nonneg (D.polyWeight a₀ α.1)
    (fun i => zero_le_one.trans (hweight i)) f₀
  have hn₁' := LiftFlat.polyNorm_nonneg (D.polyWeight a₀ α.1)
    (fun i => zero_le_one.trans (hweight i)) f₁
  have happrox : SourceApproximation D e α C B₀ Ksrc Kglob esrc Eglob f₀ f₁ q₀ q₁ :=
    ⟨hd₀, hd₁, hn₀.trans (by linarith), hn₁.trans (by linarith),
      (fun p hp => hgl D hbglob' hl e α p ((outputBox_mem D p.1).mp hp)),
      hrem, (fun w _ => common_slice_jets D e α w (hslice _).2), he₀, he₁⟩
  have hscore' (i : D.InputCoord) :
      LiftJetLe 2 (outputBox D ×ˢ Set.univ) (Kscore * D.strength⁻¹ * s ^ escore)
      (fun p => coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2) := by
    have h := hsc D hbscore' hl e i
    refine ⟨?_, fun j hj p hp => h.2 j (hj.trans (by decide))
      p ((outputBox_mem D p.1).mp hp.1)⟩
    apply (h.1.of_le (by norm_num)).mono
    intro p hp
    exact (outputBox_mem D p.1).mp hp.1
  refine ⟨q₀, q₁, hdegree, hcoeff, fun i => ?_⟩
  have h := hana D hba' e α f₀ f₁ q₀ q₁ hdata happrox hscore' i
  have hfinal := transport_error D e α hc hcC hdata hslice J q₀ q₁
    (K * D.strength⁻¹ * s ^ e₀) i h
  have hnoise : g ^ 2 = D.strength⁻¹ := by
    dsimp [g, spinNoise]
    rw [inv_pow, Real.sq_sqrt (zero_le_one.trans hb₁)]
  rw [hnoise]
  exact hfinal

theorem LiftInverseSourceExpansion.proof : LiftInverseSourceExpansion.Stmt :=
  inverse_source_main LiftSourceExpansion.proof

end

end SigmaModel
