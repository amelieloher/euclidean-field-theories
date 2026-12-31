module

public import SigmaModel.Proofs.Lift.Preliminary.Growth
public import SigmaModel.Proofs.Lift.Preliminary.Scales
public import SigmaModel.Proofs.Lift.Bands.Closed.LiftSquarePred
public import SigmaModel.Proofs.Lift.SquareSum.Closed.LiftSquareSum
public import SigmaModel.Proofs.Loc.History.Marginals

/-! LiftProductPreliminary, L4252–L4264. The one-step edge bound, Duhamel expansion,
square-function estimate and logarithmically weighted scale budget give the
preliminary product growth at any real moment at least two. -/

public section

namespace SigmaModel

open MeasureTheory
open scoped Matrix ENNReal
open Bg.MixedNorm (squareNorm)
open LiftPreliminary

private theorem local_mono {n L : ℕ} {D : LiftStepData n L}
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σ : ℕ → ℕ → ℝ}
    {B B' : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ}
    (h : D.IsLocal φ A F σ B d Cjet) (hB : B ≤ B') :
    D.IsLocal φ A F σ B' d Cjet := by
  obtain ⟨hg, hr, hf, hc, hpoly, hrest⟩ := h
  refine ⟨hg, hr, hf, hc, ?_, hrest⟩
  intro p hp
  exact ⟨(hpoly p hp).1, fun s => ((hpoly p hp).2 s).trans hB⟩

/-- Preliminary lift-product estimate, conditional on the open one-step inputs. -/
theorem LiftProductPreliminary.proof_of (hOneEdge : LiftOneEdge.Stmt)
    (hOneSmooth : LiftOneSmooth.Stmt) : LiftProductPreliminary.Stmt := by
  intro n hn φ A F hφ
  obtain ⟨Cp, Lp, hCp, hpred⟩ := LiftSquarePred.proof A F
  obtain ⟨Ls, hLs, hsum⟩ := LiftSquareSum.proof A F
  obtain ⟨R, hR, hmass⟩ := polynomial_mass
  refine ⟨max 3 (max Lp Ls), ?_⟩
  intro L _ hL hL₀ hdy K C_L σ d c C hreg hσ hc hcC P Dlog H M₀ hP hH hM p hp _
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL₀
  have hLp : Lp ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL₀)
  have hLs' : Ls ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL₀)
  have hgrid := hreg.2.1
  have hg (i : ℕ) : (K.grid i).IsRegular A := by rw [hgrid]; exact hreg.1
  let Bpoly := max C_L 1
  have hBp : 0 < Bpoly := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨Ke, rate, hKe, hrate, hedge⟩ :=
    hOneEdge n hn L hL φ A F σ Bpoly d c C hσ hBp hc hcC
  obtain ⟨_, hsmooth⟩ := hOneSmooth n hn L hL φ A F σ Bpoly d c C 2 hc hcC (by norm_num) 0
  obtain ⟨Cs, hCs, hs⟩ := hsum p hp
  obtain ⟨Dsum, Tsum, hDsum, hTsum, hbudget⟩ := log_weight_budget hn hL M₀ hM.le
  let Kerror := 2*Ke * ((2+(L : ℝ)^2)*R)
  have hKerror : 0 < Kerror := by dsimp [Kerror]; positivity
  let Crec := max 1 (max (2*Cp^2) (2*Cs*Kerror^2))
  have hCrec : 0 < Crec := zero_lt_one.trans_le (le_max_left _ _)
  let Cgrowth := 1+Crec+Crec*Dsum
  have hCg : 0 < Cgrowth := by dsimp [Cgrowth]; positivity
  refine ⟨Cgrowth, hCg, ?_⟩
  intro Jorder Cjet
  obtain ⟨be, hbe, hE⟩ := hedge Jorder Cjet
  obtain ⟨Ks, bs, hKs, hbs, hS⟩ := hsmooth Jorder Cjet
  refine ⟨2, by norm_num, ?_⟩
  intro Pper hPper
  let T := max (max be bs) Tsum
  obtain ⟨B₀, hB₀, hscales⟩ := scale_data hn hL3 (φ := φ) hM hPper T
  refine ⟨B₀, hB₀, ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hκ hκ0 hfree hhist hbig D hfamily
  let X := rectChain t w
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  have hm : m₀ < J := hhist.2.2.2.2.1
  have hJ : J ≤ s.N := hhist.2.1.le
  have hcomp : X.IsCompatible K.grid J := hhist.2.1.compatible
  have hcomp' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hgrid]; exact hcomp
  obtain ⟨j, hj, hmargin⟩ := hhist.2.2.2.2.2.1
  have hsc := hscales hH hJ hm hhist.1 hcomp' hmargin hbig
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid A b β J X hcomp
      (fun i hi => ⟨hg i, hsc.pos i hi.le⟩)).1
  have hloc (i : ℕ) (hi : i < m₀) : (D i).IsLocal φ A F σ Bpoly d Cjet :=
    local_mono (hfamily i hi).2.2.2.1 (le_max_left _ _)
  have hstr (i : ℕ) (hi : i < m₀) : max be bs ≤ (D i).strength := by
    rw [(hfamily i hi).1.2.2.1]
    exact (le_max_left _ _).trans (hsc.large i hi.le)
  have hpatch (i : ℕ) (hi : i < m₀) : LiftPatchPeriod (D i) X i := by
    refine ⟨?_, ?_⟩
    · rw [(hloc i hi).1]
      exact hcomp' i (hi.trans hm)
    · rw [(hfamily i hi).1.2.2.1]
      exact hsc.long i hi.le
  have hSmooth (i : ℕ) (hi : i < m₀) : LiftSmoothKernel ((D i).kernel X i) := by
    obtain ⟨_, ho, hu, _, hspec⟩ := hfamily i hi
    exact (hS (D i) ((le_max_right _ _).trans (hstr i hi)) ho
      (hloc i hi) hu hspec
      (by rw [(hfamily i hi).1.2.2.1, (hfamily i hi).1.2.2.2.1]; linarith [(hsc.ratio i hi).1])
      (by rw [(hfamily i hi).1.2.2.1, (hfamily i hi).1.2.2.2.1]; exact (hsc.ratio i hi).2) X i (hpatch i hi)).1
  intro X' μ' k hk a
  let f := array (X := X) (J := J) D k a
  let G := fun i => squareNorm μ p (liftSpatialGrad (X.per i).step (f i))
  let ini := Real.sqrt (∑ e, ‖liftSpatialGrad (X.per k).step
    (fun x (_ : Unit) => liftAtSite a x) e ()‖^2)
  let δ := fun j => squareNorm μ p (errorArray K.grid Cfree f j)
  let wt := fun j => |(b j)⁻¹| * (1+Real.log (B j))^2
  have hw (j : ℕ) : 0 ≤ wt j := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hf (i : ℕ) (hi : i ≤ k) (x : X.Grp i) : MemLp (f i x) (ENNReal.ofReal p) μ :=
    array_memLp D a (hk.trans hm.le) (fun i hi => hSmooth i (hi.trans_le hk)) μ _ hi x
  have hgrad (i : ℕ) (hi : i ≤ k) (e : EdgeOf (X.Grp i)) :
      MemLp (liftSpatialGrad (X.per i).step (f i) e) (ENNReal.ofReal p) μ :=
    grad_memLp μ _ _ _ (hf i hi) e
  have hG (i : ℕ) (hi : i ≤ k) : liftProductGradNorm X μ p D i k a = G i :=
    gradNorm_eq D μ p k a hi
  have hIni : G k = ini := terminal_gradNorm D k a μ (by linarith)
  have hErr (i : ℕ) (hi : i < k) : δ i^2 ≤ Kerror^2*wt i*G (i+1)^2 := by
    have him : i < m₀ := hi.trans_le hk
    obtain ⟨hmatch, ho, hu, _, hspec⟩ := hfamily i him
    obtain ⟨hrules, hlevel, hstrength, hnext, hform, hcov⟩ := hmatch
    have hratio := hsc.ratio i him
    have hb : 1 ≤ b i := by
      exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans
        (hbe.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans
          (hsc.large i him.le)))).le
    have hdgrid : (D i).grid = K.grid i := by
      unfold LiftStepData.grid
      rw [hrules, hlevel]
    have he := hE (D i) ((le_max_left _ _).trans (hstr i him)) ho hu
      (hloc i him) hspec (by rw [hstrength, hnext]; exact hratio.1)
      (by rw [hstrength, hnext]; exact hratio.2) X i (hpatch i him)
    have hstep := history_step_norm D a hi (by omega : i < J) K.grid Cfree
      (hg i).lawful (hcomp i (him.trans hm)) μ (by linarith : 1 ≤ p)
      hR hKe hb (hmass (X.per (i+1))) hf
      (rate := rate) (b' := b (i+1)) (by
        intro q V A x
        have h := he q V A x
        dsimp only at h
        rw [hdgrid, hstrength, hnext, hcov] at h
        exact h)
    have hcard : ((K.grid i).block.card : ℝ) = (L : ℝ)^2 := by
      rw [hgrid]
      exact_mod_cast DriftSchur.ordinaryBlock_card hreg.1.lawful
    rw [hcard] at hstep
    exact squared_step_bound (show 0 ≤ δ i from Real.sqrt_nonneg _)
      (show 0 ≤ G (i+1) from Real.sqrt_nonneg _) hKe.le (by positivity)
      (hsc.pos i (by omega)) (hsc.log_le i him.le) hstep
  have hSquare : SquareBounds X K.grid Cfree μ p k Cp Cs
      (EuclideanSpace ℝ (Bg.RotPlane n)) := by
    rw [hgrid]
    have hfree' : IsFreeTower (fun _ => ordinaryGrid φ L) κ Cfree := by
      rwa [← hgrid]
    constructor
    · intro i m him v hv
      have hp' := hpred φ L hφ (by omega) hLp hreg.1 κ Cfree hκ hfree' i m X
        (fun l hl => hcomp' l (by omega)) μ p v hp hv
      exact ⟨hp'.2.1, hp'.2.2.2⟩
    · intro i m him v hv
      exact hs φ L hφ hLs' hreg.1 κ Cfree hκ hfree' i m X
        (fun l hl => hcomp' l (by omega)) μ v hv
  have hRec (i : ℕ) (hi : i ≤ k) :
      G i^2 ≤ 2*Cp^2*ini^2 + 2*Cs*∑ j ∈ Finset.Ico i k, δ j^2 := by
    have hh := square_recurrence hg hκ hfree (fun j hj => hcomp j (by omega))
      μ hp hSquare f hf i hi
    change G i^2 ≤ 2*Cp^2*G k^2 + 2*Cs*∑ j ∈ Finset.Ico i k, δ j^2 at hh
    rwa [hIni] at hh
  have hBud (i : ℕ) (hi : i ≤ k) :
      (∑ j ∈ Finset.Ico i k, wt j) ≤ Dsum*(1+Real.log (B i))^3 :=
    hbudget (le_max_right _ _) hm.le hsc k hk i hi
  have hbound := growth_of_recurrence G δ wt (fun i => (1+Real.log (B i))^3)
    ini Cp Cs Kerror Dsum hCs.le hDsum (Real.sqrt_nonneg _) k
    (fun _ _ => Real.sqrt_nonneg _) hw
    (fun i hi => by have := Real.log_nonneg (hsc.Bpos i (hi.trans hk)).le; positivity)
    hRec hErr hBud
  constructor
  · intro i hi e
    have he := hgrad i hi e
    unfold f array field liftSpatialGrad at he
    simp only [dite_eq_left hi] at he
    exact he
  · intro i hi
    change liftProductGradNorm X μ p D i k a ≤ Cgrowth * _ * ini
    rw [hG i hi]
    exact hbound i hi

end SigmaModel


